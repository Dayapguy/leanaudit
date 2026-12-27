#!/usr/bin/env python3
"""leanaudit: audit what a "verified in Lean" claim actually proves.

Usage:
    python leanaudit.py PROJECT_DIR [THEOREM ...] [options]

With no THEOREM, every user-written theorem in the project is audited.

The tool runs four layers and writes a Markdown report (and optionally JSON):

  1. Proof integrity  - axioms (sorry, custom axioms, native_decide), unsafe
                        declarations, kernel replay with `leanchecker`.
  2. Source scan      - risky constructs anywhere in the project
                        (debug.skipKernelTC, implemented_by, local instances,
                        notation/macro overrides, environment hacking).
  3. Statement checks - vacuous hypotheses, hypotheses that restate the
                        conclusion, trivially true statements, small-instance
                        witness search, truncating-arithmetic and junk-value
                        hazards, user definitions the statement depends on.
  4. Review packet    - the fully elaborated statement plus every user
                        definition it relies on: what a human (or an
                        independent model, via --llm-cmd) must still compare
                        with the informal claim.

Layers 1-3 are mechanical. Layer 4 is the part no tool can certify.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from dataclasses import dataclass, field
from functools import cached_property, lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = HERE / "LeanAudit.lean"
DEFAULT_TRUSTED = ["Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq",
                   "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient"]

# ---------------------------------------------------------------- source scan

SOURCE_RULES: list[tuple[str, str, str, str]] = [
    # (id, severity, regex, explanation)
    ("skip_kernel", "fail", r"debug\.skipKernelTC",
     "disables kernel type checking for a declaration"),
    ("sorry", "fail", r"\bsorry\b|\badmit\b", "unfinished proof"),
    ("native_decide", "warn", r"\bnative_decide\b|decide\s*\+native",
     "trusts compiled code instead of the kernel"),
    ("implemented_by", "warn", r"implemented_by|@\[extern",
     "compiled code may differ from the logical definition"),
    ("axiom_decl", "warn", r"^\s*(private\s+|protected\s+)?axiom\s", "declares an axiom"),
    ("opaque_decl", "info", r"^\s*(private\s+)?opaque\s", "opaque constant (body hidden from proofs)"),
    ("unsafe", "warn", r"\bunsafe\b", "unsafe code bypasses the logic"),
    ("local_instance", "warn", r"\b(local|scoped)\s+instance\b|instance\s*\(\s*priority",
     "instance that can silently change what notation means"),
    ("notation", "warn", r"^\s*(local\s+|scoped\s+)?(notation|infixl?|infixr|prefix|postfix|macro_rules|macro|syntax|elab)\b",
     "custom syntax: what you read may not be what was elaborated"),
    ("env_hacking", "fail", r"modifyEnv|addDecl|Environment\.|replaceConst|unsafeCast|ofReduceBool",
     "metaprogramming that can tamper with the environment"),
    ("run_cmd", "warn", r"^\s*(run_cmd|run_elab|run_meta|#eval)\b", "runs code during elaboration"),
]


@dataclass
class SourceHit:
    rule: str
    severity: str
    file: str
    line: int
    text: str
    why: str


def strip_comments(src: str) -> str:
    """Blank out Lean comments and strings, keeping line structure."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j == -1 else j
            out.append(" " * (j - i)); i = j
        elif src.startswith("/-", i):
            depth += 1; out.append("  "); i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1; out.append("  "); i += 2
        elif depth:
            out.append("\n" if src[i] == "\n" else " "); i += 1
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('"' + " " * max(0, j - i - 1) + '"'); i = j + 1
        else:
            out.append(src[i]); i += 1
    return "".join(out)


NOTATION_RULES = ("notation",)


def notation_tokens(hits: list[SourceHit]) -> dict[str, SourceHit]:
    """Quoted atoms introduced by project notation/macros/syntax, e.g. `divides_exactly`."""
    toks: dict[str, SourceHit] = {}
    for h in hits:
        if h.rule in NOTATION_RULES:
            # one distinctive atom per notation: the first that is not core punctuation.
            # `"]"` in `"I[" X " : " Y "]"` is in nearly every statement; `"I["` is not
            atoms = [a.strip() for a in re.findall(r'"([^"]+)"', h.text)]
            atom = next((a for a in atoms if a and a not in CORE_PUNCT), None)
            if atom and (len(atom) >= 2 or not atom.isalnum()):
                toks.setdefault(atom, h)
    return toks


# tokens of core Lean syntax: finding one in a statement says nothing about project notation
CORE_PUNCT = {"(", ")", "[", "]", "{", "}", ",", ":", ";", ".", "|", "!", "?", "@", "#", "$", "_",
              "=>", ":=", "←", "→", "↦", "⟨", "⟩", "·"}


def source_scan(project: Path) -> list[SourceHit]:
    hits: list[SourceHit] = []
    for f in sorted(project.rglob("*.lean")):
        rel = f.relative_to(project)
        if rel.parts[0] in (".lake", ".leanaudit", "lake-packages") or f.name == "lakefile.lean":
            continue
        raw = f.read_text(encoding="utf-8", errors="replace")
        code = strip_comments(raw).splitlines()
        lines = raw.splitlines()
        imports_meta = bool(re.search(r"^\s*(public\s+)?import\s+Lean\b", raw, re.M))
        for lineno, line in enumerate(code, 1):
            for rid, sev, rx, why in SOURCE_RULES:
                if rid == "env_hacking" and not imports_meta:
                    continue   # without `import Lean`, names like `modifyEnv` are just local names
                if re.search(rx, line):
                    hits.append(SourceHit(rid, sev, str(rel).replace("\\", "/"), lineno,
                                          lines[lineno - 1].strip()[:160], why))
    return hits

# ---------------------------------------------------------------- lean side


def lake() -> str:
    for cand in [shutil.which("lake"), str(Path.home() / ".elan" / "bin" / "lake.exe"),
                 str(Path.home() / ".elan" / "bin" / "lake")]:
        if cand and Path(cand).exists():
            return cand
    sys.exit("error: `lake` not found; install Lean with elan first")


def run(cmd: list[str], cwd: Path, timeout: int, env: dict | None = None) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, encoding="utf-8",
                          errors="replace", timeout=timeout, env=env)


# ---------------------------------------------------------------- sandbox (--sandbox)
#
# Auditing a project runs its code: its lakefile, and its macros, elaborators, tactic extensions
# and initializers whenever Lean loads its modules. That code could read the auditor's files,
# use the network, or change the audit's own results from inside the Lean process. --sandbox:
#
# - Every process that may run project code (the build, random testing) runs in bubblewrap:
#   no network, an empty home directory, the system read-only, only the project writable.
# - Dependencies come only from official repositories (github.com/leanprover,
#   github.com/leanprover-community, or --trust-dep), at a commit on one of the repository's
#   branches or tags. They are fetched and built outside the project, in
#   ~/.cache/leanaudit/deps, and mounted read-only. The toolchain must be an official release.
# - The auditor itself (statement checks, kernel replay, probes) imports sanitized copies of
#   the project's modules (LeanAuditSanitize.lean): every declaration, but no compiled code,
#   syntax, macros, elaborators, initializers or tactic extensions. No project code runs in it.

OFFICIAL_DEPS = re.compile(r"^https://github\.com/(leanprover|leanprover-community)/[\w.-]+$")
OFFICIAL_TOOLCHAIN = re.compile(r"^leanprover/lean4(-nightly)?:[\w.+-]+$")
DEPS_CACHE = Path(os.environ.get("LEANAUDIT_DEPS_CACHE", Path.home() / ".cache" / "leanaudit" / "deps"))
APPARMOR_HINT = ("On Ubuntu 23.10 and later, AppArmor blocks unprivileged user namespaces by default; "
                 "allow them for bubblewrap with the profile shown in docs/sandbox.md.")


def lean_bin() -> str:
    """elan's `lean` next to `lake`; it picks the toolchain from the working directory."""
    p = Path(lake())
    return str(p.with_name("lean" + p.suffix))


@dataclass
class Sandbox:
    project: Path
    prefix: Path                       # the toolchain: bin/lean, bin/lake, bin/leanchecker
    bwrap: str = "bwrap"
    packages: Path | None = None       # verified dependencies, mounted read-only at .lake/packages
    sanitized: Path | None = None      # sanitized copies of the project's modules
    deps: list = field(default_factory=list)       # (name, url, rev)
    dropped: dict = field(default_factory=dict)    # extension -> entries the sanitizer removed

    def dep_libs(self) -> list[str]:
        if not self.packages:
            return []
        return [str(self.project / ".lake" / "packages" / d.name / ".lake" / "build" / "lib" / "lean")
                for d in sorted(self.packages.iterdir()) if d.is_dir()]

    def wrap(self, argv: list[str], env: dict | None = None, lean_path: list[str] | None = None,
             rw: tuple = ()) -> list[str]:
        """`argv` inside bubblewrap: no network, the system read-only, home and other users'
        files hidden, only the project (and `rw`) writable, a clean environment."""
        home = Path.home()
        a = [self.bwrap, "--die-with-parent", "--new-session", "--unshare-all",
             "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--tmpfs", "/run"]
        for d in ("/home", "/root", "/mnt", "/media", "/srv"):
            if os.path.isdir(d):
                a += ["--tmpfs", d]
        if not str(home).startswith(("/home/", "/root")):
            a += ["--tmpfs", str(home)]
        elan = Path(os.environ.get("ELAN_HOME", home / ".elan"))
        for d in (elan, HERE, CORE_CACHE):
            if d.exists():
                a += ["--ro-bind", str(d), str(d)]
        a += ["--bind", str(self.project), str(self.project)]
        if self.packages:
            a += ["--ro-bind", str(self.packages), str(self.project / ".lake" / "packages")]
        if self.sanitized:
            a += ["--ro-bind", str(self.sanitized), str(self.sanitized)]
        for d in rw:
            a += ["--bind", str(d), str(d)]
        path = f"{self.prefix / 'bin'}:{elan / 'bin'}:/usr/local/bin:/usr/bin:/bin"
        a += ["--clearenv", "--setenv", "HOME", str(home), "--setenv", "PATH", path, "--setenv", "LANG", "C.UTF-8"]
        if lean_path is not None:
            a += ["--setenv", "LEAN_PATH", os.pathsep.join(lean_path)]
        for k, v in (env or {}).items():
            if k.startswith("LEANAUDIT_"):
                a += ["--setenv", k, v]
        return a + ["--chdir", str(self.project), "--", *argv]

    def lean(self, args: list[str], env: dict | None, code: bool = False) -> list[str]:
        """The toolchain's `lean` in the sandbox, on the sanitized modules, or with `code` on the
        project's own build (random testing, which runs the project's compiled code by design)."""
        base = str(self.project / ".lake" / "build" / "lib" / "lean") if code else str(self.sanitized)
        extra = [d for d in (env or {}).get("LEAN_PATH", "").split(os.pathsep) if d]
        return self.wrap([str(self.prefix / "bin" / "lean"), *args], env, [base, *self.dep_libs(), *extra])

    def sanitize(self, timeout: int) -> None:
        build = self.project / ".lake" / "build" / "lib" / "lean"
        mods = sorted(".".join(f.relative_to(build).with_suffix("").parts) for f in build.rglob("*.olean"))
        out = Path(tempfile.mkdtemp(prefix="leanaudit-sanitized-"))
        argv = [str(self.prefix / "bin" / "lean"), "--run", str(HERE / "LeanAuditSanitize.lean"),
                str(build), str(out), *mods]
        p = run(self.wrap(argv, lean_path=[], rw=(out,)), self.project, timeout)
        done = set()
        for line in p.stdout.splitlines():
            if line.startswith("{"):
                d = json.loads(line)
                done.add(d["module"])
                for k, n in d["dropped"].items():
                    self.dropped[k] = self.dropped.get(k, 0) + n
        if p.returncode != 0 or done != set(mods):
            shutil.rmtree(out, ignore_errors=True)
            sys.exit("error: --sandbox: sanitizing the project's modules failed:\n" + (p.stdout + p.stderr)[-2000:])
        self.sanitized = out


def norm_url(u: str) -> str:
    return re.sub(r"\.git$", "", u.strip().rstrip("/"))


def verify_rev(url: str, rev: str, timeout: int) -> str | None:
    """None if `rev` is on a branch or tag of the repository at `url`, else the reason.
    GitHub serves any commit of a repository's fork network by hash, so a manifest can name a
    commit from somebody's fork under the official URL; this check rules that out."""
    ok = DEPS_CACHE / "verified.txt"
    if ok.exists() and f"{url} {rev}" in ok.read_text(encoding="utf-8").splitlines():
        return None
    git = shutil.which("git")
    if not git:
        return "git not found"
    DEPS_CACHE.mkdir(parents=True, exist_ok=True)
    d = DEPS_CACHE / "git" / hashlib.sha256(url.encode("utf-8")).hexdigest()[:16]
    if not d.exists():
        tmp = d.with_name(d.name + ".tmp")
        shutil.rmtree(tmp, ignore_errors=True)
        c = run([git, "clone", "--bare", "--filter=tree:0", "--quiet", url, str(tmp)], DEPS_CACHE, timeout)
        if c.returncode:
            return "git clone failed: " + c.stderr.strip()[-300:]
        os.replace(tmp, d)
    else:
        run([git, "-C", str(d), "fetch", "--quiet", "--filter=tree:0", url,
             "+refs/heads/*:refs/heads/*", "+refs/tags/*:refs/tags/*"], DEPS_CACHE, timeout)
    # only commits reachable from the repository's own refs (commit objects are all local)
    reach = run([git, "-C", str(d), "rev-list", "--branches", "--tags"], DEPS_CACHE, timeout)
    if rev not in reach.stdout.split():
        return "not reachable from any branch or tag"
    with open(ok, "a", encoding="utf-8") as fh:
        fh.write(f"{url} {rev}\n")
    return None


def header_imports(text: str) -> list[str]:
    """Modules imported by a Lean file's header."""
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    out = []
    for line in text.splitlines():
        line = line.split("--")[0].strip()
        if not line or line == "module" or line.startswith("prelude"):
            continue
        m = re.match(r"^(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$", line)
        if not m:
            break
        out += [t.replace("«", "").replace("»", "") for t in m.group(1).split()]
    return out


def dep_imports(project: Path) -> list[str]:
    """Modules the project imports from its dependencies."""
    own, imported = set(), set()
    for f in project.rglob("*.lean"):
        rel = f.relative_to(project)
        if rel.parts[0] in (".lake", ".leanaudit", "lake-packages") or f.name == "lakefile.lean":
            continue
        own.add(".".join(rel.with_suffix("").parts))
        imported.update(header_imports(f.read_text(encoding="utf-8", errors="replace")))
    return sorted(m for m in imported - own if m.split(".")[0] not in ("Init", "Std", "Lean", "Lake"))


def trusted_deps(project: Path, trust: list[str], timeout: int) -> tuple[Path | None, list]:
    """Verify the manifest's dependencies and build them outside the project, once per toolchain
    and dependency set. Returns the packages directory to mount and the (name, url, rev) list."""
    mf = project / "lake-manifest.json"
    if not mf.exists():
        return None, []
    m = json.loads(mf.read_text(encoding="utf-8"))
    pkgs = m.get("packages", [])
    if not pkgs:
        return None, []
    if m.get("packagesDir", ".lake/packages") != ".lake/packages":
        sys.exit("error: --sandbox: a custom packagesDir is not supported")
    trusted = {norm_url(u) for u in trust}
    deps = []
    for pk in pkgs:
        name, url, rev = pk.get("name", "?"), norm_url(pk.get("url", "")), pk.get("rev", "")
        if pk.get("type") != "git":
            sys.exit(f"error: --sandbox: dependency {name} is a {pk.get('type')} dependency; only git "
                     "dependencies can be verified")
        if not (OFFICIAL_DEPS.match(url) or url in trusted):
            sys.exit(f"error: --sandbox: dependency {name} comes from {url}, which is not an official Lean "
                     f"repository. Its code would run unsandboxed while it is built. Pass --trust-dep {url} "
                     "to trust it.")
        if not re.fullmatch(r"[0-9a-f]{40}", rev):
            sys.exit(f"error: --sandbox: dependency {name} has no commit hash in lake-manifest.json")
        why = verify_rev(url, rev, timeout)
        if why:
            sys.exit(f"error: --sandbox: dependency {name} at {rev[:12]} is not a commit of {url}: {why}")
        deps.append((name, url, rev))
    tc = (project / "lean-toolchain").read_text(encoding="utf-8").strip()
    shadow = DEPS_CACHE / hashlib.sha256(json.dumps([tc, sorted(deps)]).encode("utf-8")).hexdigest()[:16]
    if not (shadow / ".resolved").exists():
        shadow.mkdir(parents=True, exist_ok=True)
        (shadow / "lean-toolchain").write_text(tc + "\n", encoding="utf-8")
        (shadow / "lakefile.toml").write_text('name = "leanaudit_deps"\n' + "".join(
            f'\n[[require]]\nname = "{n}"\ngit = "{u}"\nrev = "{r}"\n' for n, u, r in deps), encoding="utf-8")
        (shadow / "lake-manifest.json").write_text(json.dumps(
            {**m, "name": "leanaudit_deps", "packages": [{**pk, "inherited": False} for pk in pkgs]}, indent=1),
            encoding="utf-8")
        mathlib = any(n.lower() == "mathlib" for n, _, _ in deps)
        p = run([lake(), "exe", "cache", "get"] if mathlib else [lake(), "build"], shadow, timeout)
        if p.returncode:
            sys.exit("error: --sandbox: fetching the dependencies failed:\n" + (p.stdout + p.stderr)[-3000:])
        (shadow / ".resolved").touch()
    for n, _, rev in deps:
        h = run(["git", "-C", str(shadow / ".lake" / "packages" / n), "rev-parse", "HEAD"], shadow, 60)
        if h.stdout.strip() != rev:
            sys.exit(f"error: --sandbox: dependency {n} is at {h.stdout.strip()[:12]} in {shadow}, "
                     f"expected {rev[:12]}")
    mods = dep_imports(project)
    if mods:
        p = run([lake(), "build", *mods], shadow, timeout)
        if p.returncode:
            sys.exit("error: --sandbox: building the dependency modules the project imports failed:\n"
                     + (p.stdout + p.stderr)[-3000:])
    return shadow / ".lake" / "packages", deps


def setup_sandbox(project: Path, trust: list[str], timeout: int) -> Sandbox:
    if not sys.platform.startswith("linux"):
        sys.exit("error: --sandbox needs Linux with bubblewrap; on Windows use WSL2, on macOS a Linux VM")
    bw = shutil.which("bwrap")
    if not bw:
        sys.exit("error: --sandbox needs bubblewrap (e.g. `sudo apt install bubblewrap`)")
    t = run([bw, "--unshare-all", "--die-with-parent", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
             "true"], project, 60)
    if t.returncode:
        sys.exit(f"error: bubblewrap can't create a sandbox here: {t.stderr.strip()}\n{APPARMOR_HINT}")
    tcf = project / "lean-toolchain"
    tc = tcf.read_text(encoding="utf-8").strip() if tcf.exists() else ""
    if not OFFICIAL_TOOLCHAIN.match(tc):
        sys.exit(f"error: --sandbox runs only official Lean releases (leanprover/lean4:…), not {tc!r}")
    elan = shutil.which("elan") or str(Path(lake()).with_name("elan"))
    run([elan, "toolchain", "install", tc], project, timeout)
    pre = run([lean_bin(), "--print-prefix"], project, 300)
    prefix = Path(pre.stdout.strip())
    if pre.returncode or not (prefix / "bin" / "lean").exists():
        sys.exit(f"error: --sandbox: toolchain {tc} not found: {pre.stderr.strip()}")
    sb = Sandbox(project, prefix, bwrap=bw)
    sb.packages, sb.deps = trusted_deps(project, trust, timeout)
    return sb


SANDBOX: Sandbox | None = None


def lean_argv(project: Path, args: list[str], env: dict | None, code: bool = False) -> list[str]:
    """`lake env lean ARGS`, or with --sandbox the sandboxed toolchain `lean` (see `Sandbox.lean`).
    When `env` points at a natively compiled auditor (see `precompiled_core`), it is loaded."""
    for d in (env or {}).get("LEAN_PATH", "").split(os.pathsep):
        if d and (Path(d) / CORE_LIB).exists():
            args = [f"--plugin={Path(d) / CORE_LIB}", *args]
    if SANDBOX is None:
        return [lake(), "env", "lean", *args]
    return SANDBOX.lean(args, env, code)


def lib_roots(project: Path) -> list[str]:
    roots: list[str] = []
    toml = project / "lakefile.toml"
    if toml.exists():
        txt = toml.read_text(encoding="utf-8")
        for block in re.split(r"\n\s*\[\[", txt):
            if block.startswith("lean_lib]]") or "lean_lib]]" in block.split("\n")[0]:
                # a library's modules are its `roots`, which default to its name
                r = re.search(r"^\s*roots\s*=\s*\[([^\]]*)\]", block, re.M)
                m = re.search(r'^\s*name\s*=\s*"([^"]+)"', block, re.M)
                if r:
                    roots += re.findall(r'"([^"]+)"', r.group(1))
                elif m:
                    roots.append(m.group(1))
    lean = project / "lakefile.lean"
    if lean.exists():
        txt = lean.read_text(encoding="utf-8")
        for m in re.finditer(r"^\s*lean_lib\s+«?([\w.]+)»?(.*?)(?=^\S|\Z)", txt, re.M | re.S):
            r = re.search(r"roots\s*:=\s*#\[([^\]]*)\]", m.group(2))
            roots += re.findall(r"`«?([\w.]+)»?", r.group(1)) if r else [m.group(1)]
    # a root below another root (`A.B` with `A`) would be audited twice
    roots = list(dict.fromkeys(roots))
    return [r for r in roots if not any(r.startswith(o + ".") for o in roots)]


def core_source(trusted: list[str], tactic_heartbeats: int | None = None) -> str:
    src = CORE.read_text(encoding="utf-8").replace("/-TRUSTED_ROOTS-/", ", ".join(f"`{t}" for t in trusted))
    if tactic_heartbeats:
        src = re.sub(r"/-TACTIC_HEARTBEATS-/\d+", str(tactic_heartbeats), src)
    if os.environ.get("LEANAUDIT_TRACE"):
        # one LEANAUDIT_TAC line per automation attempt, for profiling
        src = src.replace("/-TRACE_TACTICS-/false", "true")
    return src


CORE_CACHE = Path(os.environ.get("LEANAUDIT_CORE_CACHE", Path.home() / ".cache" / "leanaudit" / "core"))


def precompiled_core(project: Path, core: str) -> Path | None:
    """Directory holding `LeanAuditCore.olean`, the auditor compiled once per auditor version and
    toolchain, or None if it can't be built (then the source is included inline). Compiling the
    auditor's source takes about 4 s in every Lean process; importing the compiled module is
    nearly free. Set LEANAUDIT_NO_PRECOMPILE=1 to always compile inline.

    The module is also compiled to a native library where possible. Lean runs imported code in
    its IR interpreter otherwise, which on large projects took three quarters of the audit's CPU
    (mostly the statement cache key)."""
    if os.environ.get("LEANAUDIT_NO_PRECOMPILE"):
        return None
    tc = project / "lean-toolchain"
    salt = tc.read_text(encoding="utf-8").strip() if tc.exists() else ""
    d = CORE_CACHE / hashlib.sha256(f"native\0{salt}\0{core}".encode("utf-8")).hexdigest()[:16]
    if (d / "LeanAuditCore.olean").exists():
        return d
    CORE_CACHE.mkdir(parents=True, exist_ok=True)
    tmp = Path(tempfile.mkdtemp(dir=CORE_CACHE, prefix="build-"))
    try:
        (tmp / "LeanAuditCore.lean").write_text("import Lean\n" + core, encoding="utf-8")
        # the auditor imports only Lean: the bare toolchain compiles it, no project code runs
        lean = lean_bin()
        p = run([lean, f"--root={tmp}", "-o", str(tmp / "LeanAuditCore.olean"), "-c", str(tmp / "LeanAuditCore.c"),
                 str(tmp / "LeanAuditCore.lean")], project, 900)
        if p.returncode == 0 and (tmp / "LeanAuditCore.olean").exists():
            native_core(project, lean, tmp)
            try:
                os.replace(tmp, d)          # atomic; another process may have won the race
            except OSError:
                pass
    except (OSError, subprocess.TimeoutExpired):
        pass
    shutil.rmtree(tmp, ignore_errors=True)
    return d if (d / "LeanAuditCore.olean").exists() else None


CORE_LIB = "LeanAuditCore" + {"win32": ".dll", "darwin": ".dylib"}.get(sys.platform, ".so")


def native_core(project: Path, lean: str, d: Path) -> None:
    """Compile `d`'s LeanAuditCore.c into the plugin CORE_LIB. On any failure there is no
    library and the auditor runs interpreted, with the same results."""
    leanc = str(Path(lean).with_name("leanc.exe" if os.name == "nt" else "leanc"))
    obj, lib = d / "LeanAuditCore.o", d / CORE_LIB
    try:
        # LEAN_EXPORTING: without it the linker keeps none of the code
        flags = ["-O3", "-DNDEBUG", "-DLEAN_EXPORTING"] + ([] if os.name == "nt" else ["-fPIC"])
        if run([leanc, "-c", *flags, "-o", str(obj), str(d / "LeanAuditCore.c")], project, 900).returncode:
            return
        if run([leanc, "-shared", "-o", str(lib), str(obj)], project, 900).returncode:
            return
        check = d / "Check.lean"
        check.write_text("import LeanAuditCore\n", encoding="utf-8")
        p = run([lean, f"--plugin={lib}", str(check)], project, 300,
                env={**os.environ, "LEAN_PATH": str(d)})
        if p.returncode:
            lib.unlink(missing_ok=True)
    except (OSError, subprocess.TimeoutExpired):
        lib.unlink(missing_ok=True)
    finally:
        obj.unlink(missing_ok=True)


def core_header(project: Path, imports: list[str], core: str, env: dict) -> str:
    """Start of a Lean file that loads the project and the auditor: `import LeanAuditCore` when the
    precompiled module is available (its directory is added to `env`'s LEAN_PATH, which
    `lake env` keeps after the project's own paths), otherwise the auditor's source inline."""
    head = "import Lean\n" + "".join(f"import {m}\n" for m in imports)
    d = precompiled_core(project, core)
    if d is None:
        return head + core + "\n"
    env["LEAN_PATH"] = os.pathsep.join(x for x in (env.get("LEAN_PATH"), str(d)) if x)
    return head + "import LeanAuditCore\n"


def save_trace(stdout: str) -> None:
    """With `LEANAUDIT_TRACE=<file>`, append the `LEANAUDIT_TAC` profiling lines to it."""
    path = os.environ.get("LEANAUDIT_TRACE")
    lines = [l for l in stdout.splitlines() if l.startswith("LEANAUDIT_TAC ")]
    if path and lines and path not in ("1", "true"):
        with open(path, "a", encoding="utf-8") as fh:
            fh.writelines(l + "\n" for l in lines)


CRASHED = "(crashed)"


def random_pass(project: Path, prefix: str, names: list[str], timeout: int, tag: str = "Random",
                per_theorem: float = 15.0, env: dict | None = None) -> dict[str, str | None]:
    """Random testing (`#leanaudit_random`) in separate Lean processes.

    `prefix` is a complete Lean file up to and including the auditor core. Plausible
    evaluates compiled code, and some values abort Lean outright (`INTERNAL PANIC: Nat.pow
    exponent is too big`), so each theorem's start is printed before its test: after a crash
    the theorem that was running is recorded as CRASHED and the rest are retried.
    Returns name -> counterexample text, None (nothing found) or CRASHED."""
    results: dict[str, str | None] = {}
    todo = list(names)
    work = project / ".leanaudit"
    work.mkdir(exist_ok=True)
    while todo:
        f = work / f"{tag}.lean"
        log = work / f"{tag}.log"
        log.unlink(missing_ok=True)
        f.write_text(prefix + f"\n#leanaudit_random {lean_str(str(log.resolve()))} " + " ".join(todo) + "\n",
                     encoding="utf-8")
        def scan() -> tuple[str | None, int]:
            running, done = None, 0
            text = log.read_text(encoding="utf-8", errors="replace") if log.exists() else ""
            for line in text.splitlines():
                if line.startswith("LEANAUDIT_RANDOM_START "):
                    running = line.split(" ", 1)[1].strip()
                elif line.startswith("LEANAUDIT_RANDOM "):
                    j = json.loads(line[len("LEANAUDIT_RANDOM "):])
                    results[j["theorem"]] = j.get("counterexample")
                    running, done = None, done + 1
            return running, done

        # Plausible's compiled evaluation ignores heartbeats, so a slow test is stopped from
        # outside: kill Lean when one theorem has run for `per_theorem` seconds
        proc = subprocess.Popen(lean_argv(project, [str(f.relative_to(project))], env or dict(os.environ),
                                          code=True), cwd=project,
                                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                start_new_session=os.name != "nt", env=env)
        t_start, last, last_change = time.monotonic(), (None, 0), time.monotonic()
        while proc.poll() is None:
            time.sleep(1)
            state = scan()
            if state != last:
                last, last_change = state, time.monotonic()
            if (state[0] is not None and time.monotonic() - last_change > per_theorem) \
                    or time.monotonic() - t_start > timeout:
                if os.name != "nt":
                    os.killpg(proc.pid, signal.SIGKILL)   # lake and the lean it started
                else:
                    proc.kill()
                proc.wait()
                break
        running, _ = scan()
        if running is None:
            # finished, or died before testing anything: what is left can't be tested here
            for n in todo:
                results.setdefault(n, None)
            break
        results[running] = CRASHED
        # resolved names come back fully qualified; match the requested ones by suffix
        todo = [n for n in todo if not any(k == n or k.endswith("." + n) for k in results)]
    return results


# ---------------------------------------------------------------- incremental audits
#
# A re-run only re-checks what changed. Lean hashes each statement together with every
# untrusted declaration it reaches (`statementKey`); results are kept under
# ~/.cache/leanaudit/results/<project path hash>/ (never in the project), salted with the auditor's Lean source, the toolchain and the
# dependency versions. Proof facts (axioms, `sorry`) are always recomputed.

# fields Lean recomputes on a cache hit; everything else comes from the cached report
FRESH_FIELDS = ("theoremName", "found", "module", "line", "endLine", "kind", "axioms",
                "nonstandardAxioms", "usesSorry", "usesNativeDecide", "isUnsafe", "doc", "cacheKey",
                "usedInProject")


RESULT_CACHE = Path(os.environ.get("LEANAUDIT_RESULT_CACHE", Path.home() / ".cache" / "leanaudit" / "results"))


def cache_root(project: Path) -> Path:
    """The project's result cache. It lives in the user's own cache directory, never inside
    the project: an audited project could otherwise ship a forged cache next to its source."""
    d = hashlib.sha256(str(project.resolve()).encode("utf-8")).hexdigest()[:16]
    # a run outside the sandbox may have executed project code that wrote its results
    return RESULT_CACHE / (d + "-sandbox" if SANDBOX else d)


def cache_salt(project: Path, core: str) -> str:
    h = hashlib.sha256(core.encode("utf-8"))
    for f in ("lean-toolchain", "lake-manifest.json"):
        if (project / f).exists():
            h.update((project / f).read_bytes())
    return h.hexdigest()[:16]


def load_cached(cache_dir: Path | None, stub: dict) -> dict:
    """A cache-hit stub from Lean, completed with the stored statement checks."""
    if not stub.get("cached"):
        return stub
    try:
        full = json.loads((cache_dir / f"{stub['cacheKey']}.json").read_text(encoding="utf-8"))
    except (OSError, TypeError, json.JSONDecodeError):
        return {**stub, "found": False, "error": "cache entry missing; rerun with --no-cache"}
    return {**full, **{k: stub[k] for k in FRESH_FIELDS if k in stub}, "cached": True}


def lean_audit(project: Path, imports: list[str], theorems: list[str], roots: list[str],
               trusted: list[str], timeout: int, tactic_heartbeats: int | None = None,
               cache: bool = False, on_report=None, main_only: bool = False) -> tuple[list[dict], str]:
    """Audit the statements in one Lean process. With `cache`, theorems whose statement key
    has a stored result are not re-checked. `on_report` is called with each report as soon as
    Lean finishes it (Lean writes them to a stream directory), so slow follow-up work such as
    model calls can start while the other theorems are still being audited."""
    core = core_source(trusted, tactic_heartbeats)
    # one command for all theorems: Lean audits them in parallel on its task pool
    cmds = ([f"#leanaudit_many {' '.join(theorems)}"] if theorems else
            ([f"#leanaudit_shadowed {' '.join(roots)}"] if len(roots) > 1 else [])
            + [f"#leanaudit_root {r}" + (" main" if main_only else "") for r in roots])
    env = dict(os.environ)
    header = core_header(project, imports, core, env)
    src = header + "\n".join(cmds) + "\n"
    workdir = project / ".leanaudit"
    workdir.mkdir(exist_ok=True)
    audit_file = workdir / "Audit.lean"
    audit_file.write_text(src, encoding="utf-8")
    cache_dir = None
    if cache:
        cache_dir = cache_root(project) / f"audit-{cache_salt(project, core)}"
        cache_dir.mkdir(parents=True, exist_ok=True)
        keys = workdir / "cached-keys.txt"
        with open(keys, "w", encoding="utf-8", newline="\n") as fh:
            fh.writelines(f.stem + "\n" for f in cache_dir.glob("*.json"))
        env["LEANAUDIT_CACHED"] = str(keys.resolve())
    stream = workdir / "stream"
    if on_report:
        shutil.rmtree(stream, ignore_errors=True)
        stream.mkdir()
        env["LEANAUDIT_STREAM"] = str(stream.resolve())
    seen: set[str] = set()

    def poll() -> None:
        for f in sorted(stream.glob("*.json")):
            if f.name in seen:
                continue
            try:
                r = json.loads(f.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            seen.add(f.name)
            on_report(load_cached(cache_dir, r))

    proc = subprocess.Popen(lean_argv(project, [str(audit_file.relative_to(project))], env), cwd=project,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, encoding="utf-8",
                            errors="replace", env=env)
    deadline = time.monotonic() + timeout
    while True:
        try:
            stdout, stderr = proc.communicate(timeout=0.5)   # keeps partial output across retries
            break
        except subprocess.TimeoutExpired:
            if on_report:
                poll()
            if time.monotonic() > deadline:
                proc.kill()
                proc.communicate()
                raise
    save_trace(stdout)
    reports, other, seen, shadowed = [], [], set(), []
    for line in stdout.splitlines():
        if line.startswith("LEANAUDIT_SHADOWED "):
            shadowed.append(line.split()[1:])
        elif line.startswith("LEANAUDIT_JSON "):
            r = json.loads(line[len("LEANAUDIT_JSON "):])
            # a repeat is the same theorem reported twice
            if r.get("theoremName") in seen:
                continue
            seen.add(r.get("theoremName"))
            reports.append(load_cached(cache_dir, r))
        elif line.strip():
            other.append(line)
    proc = subprocess.CompletedProcess(proc.args, proc.returncode, stdout, stderr)
    log = "\n".join(other + [proc.stderr.strip()]).strip()
    clash = proc.returncode != 0 and not reports and "already contains" in log
    if (clash or shadowed) and not theorems and len(roots) > 1 and imports == roots:
        # libraries that declare the same names (comparator-style `Challenge` and `Solution`)
        # can't share one environment: Lean either refuses the import (Carleson, 4.36) or keeps
        # one module's version silently (PFR, 4.37), so the other's theorems would go unaudited.
        # One Lean process per library.
        print("note: libraries declare the same names"
              + (f" (e.g. `{shadowed[0][0]}` in `{shadowed[0][1]}`)" if shadowed else "")
              + "; auditing each library separately", file=sys.stderr)
        out, logs, seen = [], [], set()
        for r in roots:
            rs, lg = lean_audit(project, [r], [], [r], trusted, timeout, tactic_heartbeats, cache, on_report,
                                main_only)
            # a library that imports another one sees its theorems again
            for x in rs:
                if (x["theoremName"], x.get("module")) not in seen:
                    seen.add((x["theoremName"], x.get("module")))
                    out.append(x)
            logs.append(lg)
        return out, "\n".join(logs)
    if proc.returncode != 0 and not reports:
        sys.exit(f"error: audit file failed to compile:\n{log}")
    got = {r["theoremName"] for r in reports}
    for t in theorems:
        if t not in got and not any(g.endswith("." + t) for g in got):
            reports.append({"theoremName": t, "found": False, "error": "theorem not found or audit failed"})
    if proc.returncode != 0:
        print("warning: Lean reported errors while auditing; affected theorems are marked FAIL:\n"
              + log[-2000:], file=sys.stderr)
    # random testing needs Plausible (a Mathlib dependency), in its own Lean processes
    manifest = project / "lake-manifest.json"
    if manifest.exists() and "plausible" in manifest.read_text(encoding="utf-8", errors="replace").lower():
        test = [r["theoremName"] for r in reports if r.get("found") and not r.get("cached") and not (
            r.get("vacuousBy") or r.get("refutedBy") or (r.get("witness") or {}).get("conclusionFailsAtWitness"))]
        rnd = random_pass(project, header, test, timeout, env={k: v for k, v in env.items()
                                                               if not k.startswith("LEANAUDIT_")}) if test else {}
        for r in reports:
            v = rnd.get(r["theoremName"])
            if v == CRASHED:
                r["randomCrashed"] = True
            elif v:
                r["randomCounterexample"] = v
    if cache_dir:
        for r in reports:
            if r.get("cacheKey") and r.get("found") and not r.get("cached") and not r.get("error"):
                (cache_dir / f"{r['cacheKey']}.json").write_text(json.dumps(r, ensure_ascii=False),
                                                                 encoding="utf-8")
    return reports, log


def lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n").replace("\t", "\\t") + '"'


def probe_cmd(theorem: str, probes: list[dict]) -> str:
    """`#leanaudit_probe` line: Lean only needs the values, as [name, term] pairs."""
    payload = [{"values": [[k, str(v)] for k, v in (p.get("values") or {}).items()]} for p in probes]
    return f"#leanaudit_probe {theorem} {lean_str(json.dumps(payload, ensure_ascii=False))}"


def probes_cmd(items: list[tuple[str, list[dict]]]) -> str:
    """One `#leanaudit_probes` line for several theorems (evaluated in parallel)."""
    payload = [[t, [{"values": [[k, str(v)] for k, v in (p.get("values") or {}).items()]} for p in ps]]
               for t, ps in items if ps]
    return f"#leanaudit_probes {lean_str(json.dumps(payload, ensure_ascii=False))}"


def parse_probe_output(stdout: str) -> dict[str, list[dict]]:
    out = {}
    for line in stdout.splitlines():
        if line.startswith("LEANAUDIT_PROBE "):
            d = json.loads(line[len("LEANAUDIT_PROBE "):])
            out[d["theorem"]] = d["probes"]
    return out


def run_probes(project: Path, imports: list[str], trusted: list[str], timeout: int,
               tactic_heartbeats: int | None, items: list[tuple[str, list[dict]]],
               keys: dict[str, str] | None = None) -> dict[str, list[dict]]:
    """Evaluate the proposed probes in Lean. With `keys` (theorem -> statement key), results
    are cached by key and probes, and Lean only runs for the new ones."""
    core = core_source(trusted, tactic_heartbeats)
    out: dict[str, list[dict]] = {}
    cdir = cache_root(project) / f"probes-{cache_salt(project, core)}"

    def path(t: str, ps: list[dict]) -> Path | None:
        if not keys or not keys.get(t):
            return None
        vals = json.dumps([p.get("values") for p in ps], sort_keys=True, ensure_ascii=False)
        return cdir / (hashlib.sha256(f"{keys[t]}|{vals}".encode()).hexdigest()[:32] + ".json")
    todo = []
    for t, ps in items:
        f = path(t, ps)
        if f and f.exists():
            out[t] = json.loads(f.read_text(encoding="utf-8"))
        elif ps:
            todo.append((t, ps))
    if not todo:
        return out
    out.update(_run_probes(project, imports, core, timeout, todo))
    for t, ps in todo:
        f = path(t, ps)
        if f and t in out:
            cdir.mkdir(parents=True, exist_ok=True)
            f.write_text(json.dumps(out[t], ensure_ascii=False), encoding="utf-8")
    return out


def _run_probes(project: Path, imports: list[str], core: str, timeout: int,
                items: list[tuple[str, list[dict]]]) -> dict[str, list[dict]]:
    env = dict(os.environ)
    src = core_header(project, imports, core, env) + probes_cmd(items) + "\n"
    workdir = project / ".leanaudit"
    workdir.mkdir(exist_ok=True)
    f = workdir / "Probe.lean"
    f.write_text(src, encoding="utf-8")
    proc = run(lean_argv(project, [str(f.relative_to(project))], env), project, timeout, env)
    return parse_probe_output(proc.stdout)


def probe_findings(probes: list[dict], results: list[dict]) -> dict:
    """Compare what the English says at each probe with what Lean proved there.

    counterexamples: Lean proved every hypothesis and refuted the conclusion, so the
    formal statement is false (whatever the English says). discrepancies: Lean
    settled a part differently from the English, as read by the model."""
    out = {"counterexamples": [], "discrepancies": [], "agreements": 0, "settled": 0, "errors": 0}
    for p, r in zip(probes, results):
        if r.get("error") or not r.get("conclusion"):
            out["errors"] += 1
            continue
        vals = ", ".join(f"{k} = {v}" for k, v in (p.get("values") or {}).items())
        hs = [h["lean"] for h in r["hypotheses"]]
        c = r["conclusion"]["lean"]
        all_true, any_false = all(h == "true" for h in hs), any(h == "false" for h in hs)
        exp_h, exp_c = p.get("hypotheses_hold"), p.get("conclusion_holds")
        if any_false or (all_true and c != "unknown"):
            out["settled"] += 1
        if all_true and c == "false":
            out["counterexamples"].append(f"at {vals} Lean proves every hypothesis and refutes the conclusion "
                                          f"`{r['conclusion']['prop']}`")
            continue
        if exp_h is True and any_false:
            bad = next(h["prop"] for h in r["hypotheses"] if h["lean"] == "false")
            out["discrepancies"].append(f"at {vals} the claim applies ({p.get('why', '')}), but Lean refutes the "
                                        f"hypothesis `{bad}`, so the formal statement excludes this case")
        elif exp_h is True and all_true and exp_c is False and c == "true":
            out["discrepancies"].append(f"at {vals} the claim says the conclusion fails ({p.get('why', '')}), "
                                        f"but Lean proves `{r['conclusion']['prop']}`")
        elif (exp_h is False and any_false) or (exp_h is True and all_true and exp_c is True and c == "true"):
            out["agreements"] += 1
    return out


PROBE_PROMPT = """You check whether a formal Lean statement says what an English claim says,
by choosing concrete test points.

English claim:
{claim}

Formal statement (Lean 4 with Mathlib):
{statement}

Choose up to 5 test points. A test point gives a concrete value to EVERY universally
quantified variable of the formal statement that is not a proof of a hypothesis
(explicit and implicit, using exactly the names in the statement). Values are Lean
terms of the right type: `3`, `(1 : ℝ) / 2`, `{{1, 2}}`, `fun x => x ^ 2`.

For each point, decide from the ENGLISH CLAIM and mathematics alone, not from the
formal statement:
- hypotheses_hold: is this a case the claim is about (its conditions hold)?
- conclusion_holds: is what the claim asserts true at this point? null if the claim
  says nothing here.

Pick points you are certain about and that Lean can evaluate (small numbers, finite
sets, explicit functions): boundary cases the claim mentions, cases just inside and
just outside its conditions, and cases where a slightly wrong formalization (an
off-by-one bound, a wrong constant, a typo in an inequality) would give a different
answer. If no variable can sensibly be given a concrete value, return [].

Answer with only a JSON array, no prose:
[{{"values": {{"n": "3"}}, "hypotheses_hold": true, "conclusion_holds": true, "why": "3 = 2^0 * 3^1 ..."}}]
"""


def propose_probes(cmd: str, statement: str, claim: str) -> list[dict]:
    ans = ask(cmd, PROBE_PROMPT.format(claim=claim, statement=statement))
    i, j = ans.find("["), ans.rfind("]")
    if i < 0 or j < i:
        return []
    try:
        ps = json.loads(ans[i:j + 1])
    except json.JSONDecodeError:
        return []
    return [p for p in ps if isinstance(p, dict) and isinstance(p.get("values"), dict)][:5]


def total_ram() -> int | None:
    try:
        return os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    except (ValueError, OSError, AttributeError):
        pass
    if os.name == "nt":
        import ctypes

        class Status(ctypes.Structure):
            _fields_ = [("length", ctypes.c_ulong), ("load", ctypes.c_ulong)] + \
                       [(f, ctypes.c_ulonglong) for f in ("total", "avail", "pf", "apf", "virt", "avirt", "ext")]
        s = Status()
        s.length = ctypes.sizeof(s)
        if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(s)):
            return s.total
    return None


def replay_plan(project: Path, jobs: int | None) -> tuple[int, bool]:
    """(workers, overlap): how many leancheckers to run at once, and whether they can run
    beside the statement audit. A leanchecker loads its module's imports, so its memory grows
    with the imported .olean bytes: on PFR (2 GB of Mathlib .olean) one took 12.5 GB, and so
    did the audit. Too many at once on a small machine swap until nothing finishes."""
    cpus = max(1, min(8, (os.cpu_count() or 2) // 2))
    size = 0
    # sandboxed, the verified dependencies live in the shadow project, not in this one
    packages = SANDBOX.packages if SANDBOX and SANDBOX.packages else project / ".lake" / "packages"
    for d in (packages, project / ".lake" / "build"):
        if d.is_dir():
            size += sum(f.stat().st_size for f in d.rglob("*.olean"))
    need = max(1 << 30, 6 * size)          # rough peak of one leanchecker, and of the audit
    ram = total_ram()
    if export_tools(project):
        # leanexport maps the .olean files (shared between processes) and allocates about
        # 1 GB on PFR or Carleson (2 GB of .olean); its checker about the same
        one = max(1 << 30, size // 2)
        if jobs:
            return jobs, ram is None or ram >= need + one * jobs
        if ram is None:
            return 2, True
        if ram >= need + one:
            return max(1, min(cpus, (ram - need) // one)), True
        return max(1, min(cpus, ram // one)), False
    if jobs:
        return jobs, ram is None or ram >= need * (jobs + 1)
    if ram is None:
        return cpus, True
    if ram >= 2 * need:                    # room for the audit plus at least one replay
        return max(1, min(cpus, (ram - need) // need)), True
    return max(1, min(cpus, ram // need)), False


def kernel_replay(project: Path, modules: list[str], timeout: int, cache: bool = False,
                  workers: int = 1) -> dict[str, str]:
    """Re-check every project module's declarations with the kernel (leanchecker).

    With `cache`, a module is not replayed again when its compiled `.olean` and the `.olean`
    of every project module it imports, directly or not, are byte-identical to a set that
    already replayed cleanly (same toolchain and dependencies). The replay checks the module's
    declarations against its imports, so the imports are part of the key: an edited import
    can break a module whose own bytes did not change."""
    cdir = cache_root(project) / "replay"
    salt = b"".join((project / f).read_bytes() for f in ("lean-toolchain", "lake-manifest.json")
                    if (project / f).exists())
    build = project / ".lake" / "build" / "lib" / "lean"
    built = {".".join(p.relative_to(build).with_suffix("").parts): p
             for p in build.rglob("*.olean")} if cache and build.is_dir() else {}
    digests: dict[str, str] = {}

    # Shared imports recur in many closures. Keep the graph only for this replay
    # so a later audit sees edits and newly built modules.
    @lru_cache(maxsize=None)
    def project_imports(m: str) -> set[str] | None:
        # over-approximate: any built project module whose name occurs in the source
        try:
            text = (project / (m.replace(".", "/") + ".lean")).read_text(encoding="utf-8", errors="replace")
        except OSError:
            return None     # source not where we look (custom srcDir): don't cache
        return {n for n in built if n != m and re.search(r"(?<![\w.'])" + re.escape(n) + r"(?![\w.'])", text)}

    def key(m: str) -> Path | None:
        if m not in built:
            return None
        closure, todo = set(), [m]
        while todo:
            x = todo.pop()
            if x in closure:
                continue
            deps = project_imports(x)
            if deps is None:
                return None
            closure.add(x)
            todo.extend(deps)
        h = hashlib.sha256(m.encode() + b"|" + salt)
        for x in sorted(closure):
            if x not in digests:
                digest = hashlib.sha256()
                with built[x].open("rb") as stream:
                    for chunk in iter(lambda: stream.read(256 * 1024), b""):
                        digest.update(chunk)
                digests[x] = digest.hexdigest()
            h.update(f"|{x}={digests[x]}".encode())
        return cdir / h.hexdigest()

    def one(m: str) -> tuple[str, str]:
        k = key(m)
        if k and k.exists():
            return m, "ok"
        try:
            if SANDBOX:      # the sanitized modules hold the same declarations, and no code
                p = run(SANDBOX.wrap([str(SANDBOX.prefix / "bin" / "leanchecker"), m], None,
                                     [str(SANDBOX.sanitized), *SANDBOX.dep_libs()]), project, timeout)
            else:
                p = run([lake(), "env", "leanchecker", m], project, timeout)
        except subprocess.TimeoutExpired:
            return m, "timeout"
        if p.returncode == 0:
            if k:
                cdir.mkdir(parents=True, exist_ok=True)
                k.write_text("ok", encoding="utf-8")
            return m, "ok"
        dead = died(p.returncode, p.stdout + p.stderr)
        if dead:
            return m, dead
        return m, "FAILED: " + ((p.stdout + p.stderr).strip()[-600:] or f"exit code {p.returncode}")
    tools = export_tools(project)
    if tools:
        return export_replay(project, modules, timeout, key, tools, workers, confirm=lambda m: one(m)[1])
    with ThreadPoolExecutor(max_workers=max(1, workers)) as ex:
        return dict(ex.map(one, modules))


_EXPORT_TOOLS: dict[Path, tuple[str, str] | None] = {}


def export_tools(project: Path) -> tuple[str, str] | None:
    """The toolchain's `leanexport` and `leanchecker` if it has `leanexport` (Lean 4.36 and
    later), else None: the replay then runs `leanchecker MODULE` once per module, a mode Lean
    removed after 4.37 (lean4#16690). LEANAUDIT_REPLAY=modules forces the old mode."""
    if os.environ.get("LEANAUDIT_REPLAY") == "modules":
        return None
    if project not in _EXPORT_TOOLS:
        bindir = None
        if SANDBOX:
            bindir = SANDBOX.prefix / "bin"
        else:
            try:
                p = run([lean_bin(), "--print-prefix"], project, 120)
                if p.returncode == 0 and p.stdout.strip():
                    bindir = Path(p.stdout.strip().splitlines()[-1]) / "bin"
            except (OSError, subprocess.TimeoutExpired):
                pass
        found = []
        for name in ("leanexport", "leanchecker"):
            found += [str(bindir / (name + s)) for s in ("", ".exe")
                      if bindir and (bindir / (name + s)).exists()][:1]
        _EXPORT_TOOLS[project] = (found[0], found[1]) if len(found) == 2 else None
    return _EXPORT_TOOLS[project]


def died(code: int, output: str) -> str | None:
    """The status of a process that was killed (often by the out-of-memory killer) or crashed:
    not evidence about the proofs. `lake env` reports a child's signal as 128 + n."""
    if code < 0:
        return f"killed (signal {-code})"
    if code > 128 and not output.strip():
        return f"killed (signal {code - 128})"
    return None


def export_replay(project: Path, modules: list[str], timeout: int, key, tools: tuple[str, str],
                  workers: int = 1, confirm=None) -> dict[str, str]:
    """Kernel replay through an export file: `leanexport` writes the modules' declarations,
    with everything they use down to the axioms, and `leanchecker --from-export` re-checks the
    file in a fresh kernel. The imports are loaded once for many modules rather than once per
    module: on PFR and Carleson about 2 minutes each, against 10 and 14 minutes for one
    leanchecker per module (which also crashed on Carleson's root module, lean4#17082)."""
    leanexport, leanchecker = tools
    out: dict[str, str] = {}
    todo: dict[str, Path | None] = {}
    for m in modules:
        k = key(m)
        if k and k.exists():
            out[m] = "ok"
        else:
            todo[m] = k
    src = SANDBOX.sanitized if SANDBOX else project / ".lake" / "build" / "lib" / "lean"
    # list every compiled module, not only those to replay: a cached one can still be imported
    listed = [m for m in modules if (src / (m.replace(".", "/") + ".olean")).exists()]
    for m in todo:
        if m not in listed:
            out[m] = "not run (no compiled .olean)"
    names: dict[str, list[str]] = {}
    imports: dict[str, list[str]] = {}
    skipped = 0
    lean = str(SANDBOX.prefix / "bin" / "lean") if SANDBOX else lean_bin()
    for i in range(0, len(listed), 200):
        argv = [lean, "--run", str(HERE / "LeanAuditSanitize.lean"), "--list", str(src), *listed[i:i + 200]]
        try:
            p = run(SANDBOX.wrap(argv, lean_path=[]) if SANDBOX else argv, project, timeout)
            lines = p.stdout.splitlines()
        except subprocess.TimeoutExpired:
            lines = []
        for line in lines:
            if line.startswith("{"):
                d = json.loads(line)
                names[d["module"]], imports[d["module"]] = d["consts"], d["imports"]
                skipped += d["skipped"] if d["module"] in todo else 0
    mods = [m for m in todo if m in listed]
    for m in mods:
        if m not in names:
            out[m] = "not run (listing its declarations failed)"
        elif not names[m]:
            out[m] = "ok"           # declares nothing
    if skipped:
        print(f"note: kernel replay: {skipped} internal declaration name(s) cannot be passed to leanexport; "
              "they are checked only through the declarations that use them", file=sys.stderr)
    batches = export_batches([m for m in mods if names.get(m)], names, imports)
    work = project / ".leanaudit"
    work.mkdir(exist_ok=True)
    status: dict[str, str] = {}
    serial = iter(range(1 << 30))
    with ThreadPoolExecutor(max_workers=max(1, workers)) as ex:
        def submit(b: list[str]):
            return ex.submit(check_export, project, b, [n for m in b for n in names[m]], names, timeout,
                             work / f"replay-{next(serial)}.export", leanexport, leanchecker)
        running = {submit(b): b for b in batches}
        while running:
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in done:
                b = running.pop(f)
                res = f.result()
                # the checker stops at the first rejected declaration: check the rest again without it
                rest = [m for m in b if res[m] == STOPPED]
                if rest and len(rest) < len(b):
                    running[submit(rest)] = rest
                    res = {m: s for m, s in res.items() if s != STOPPED}
                # modules that can't be imported together after all: split them
                elif len(b) > 1 and all("already contains" in s for s in res.values()):
                    for half in (b[:len(b) // 2], b[len(b) // 2:]):
                        running[submit(half)] = half
                    continue
                status.update(res)
    out.update(status)
    # The export checker also rejects some valid proofs: it replays a declaration before the
    # constants the kernel needs to reduce a string literal or a quotient, when the proof does
    # not name them (lean4#15643, e.g. `decide ("a" = "b")`). A rejection stands only if
    # leanchecker on the module, where the toolchain still has that mode, rejects it too.
    for m in mods:
        if confirm and out.get(m, "").startswith("FAILED"):
            again = confirm(m)
            if again == "ok":
                print(f"note: kernel replay: `{m}` passes `leanchecker {m}` but not the export checker, "
                      "which rejects some valid proofs (lean4#15643); counted as passing", file=sys.stderr)
                out[m] = "ok"
            elif not again.startswith("FAILED") or "from-export" in again or "usage" in again.lower():
                out[m] += ("\n(not confirmed by `leanchecker` on the module; the export checker also rejects "
                           "some valid proofs, lean4#15643)")
    for m in mods:
        if out.get(m) == "ok" and todo[m]:
            todo[m].parent.mkdir(parents=True, exist_ok=True)
            todo[m].write_text("ok", encoding="utf-8")
    return {m: out[m] for m in modules}


EQUATION_LEMMA = re.compile(r"\.(eq_\d+|eq_def|eq_unfold)$")


def export_batches(mods: list[str], names: dict[str, list[str]], imports: dict[str, list[str]],
                   limit: int = 30_000 if os.name == "nt" else 1_000_000) -> list[list[str]]:
    """Group the modules to replay into as few exports as possible. `leanexport` imports a
    batch's modules and looks each name up in the result, so a module must not share a batch
    (or the imports of one) with another module that declares one of its names: the import
    either fails ("environment already contains") or, from Lean 4.37 on, silently keeps one
    of the two, and the other version is never checked (PFR's `Challenge` and `Solution`
    declare the same six theorems). Two modules whose imports Lean already loads together
    elsewhere can share a batch as long as neither one's own names are ambiguous. Equation
    lemmas (`f.eq_1`), generated identically in every module that needs them, don't count.
    The names of a batch must also fit on one command line."""
    owners: dict[str, set[str]] = {}
    for m, ns in names.items():
        for n in ns:
            if not EQUATION_LEMMA.search(n):
                owners.setdefault(n, set()).add(m)
    partner: dict[str, set[str]] = {}
    for ms in owners.values():
        if len(ms) > 1:
            for a in ms:
                partner.setdefault(a, set()).update(ms - {a})
    closures: dict[str, set[str]] = {}

    def closure(m: str) -> set[str]:
        if m not in closures:
            seen, stack = {m}, [m]
            while stack:
                for i in imports.get(stack.pop(), ()):
                    if i in names and i not in seen:
                        seen.add(i)
                        stack.append(i)
            closures[m] = seen
        return closures[m]
    together = {(x, y) for m in names for x in closure(m) for y in partner.get(x, ()) if y in closure(m)}
    batches: list[tuple[list[str], set[str], list[int]]] = []
    for m in mods:
        c, size = closure(m), sum(len(n.encode("utf-8")) + 1 for n in names[m])
        for members, union, total in batches:
            u = union | c
            if (total[0] + size <= limit
                    and not any(partner.get(x, set()) & u for x in (*members, m))
                    and all((x, y) in together for x in u for y in partner.get(x, ()) if y in u)):
                members.append(m)
                union |= c
                total[0] += size
                break
        else:
            batches.append(([m], set(c), [size]))
    return [members for members, _, _ in batches]


STOPPED = "not run (the replay stopped at an error in another module)"


def check_export(project: Path, batch: list[str], consts: list[str], names: dict[str, list[str]],
                 timeout: int, file: Path, leanexport: str, leanchecker: str) -> dict[str, str]:
    argv = [leanexport, *batch, "--", *consts]
    if SANDBOX:      # the sanitized modules hold the same declarations, and no code
        cmd = SANDBOX.wrap(argv, None, [str(SANDBOX.sanitized), *SANDBOX.dep_libs()])
    else:
        cmd = [lake(), "env", *argv]
    every = lambda s: {m: s for m in batch}
    try:
        try:
            with open(file, "wb") as fh:
                p = subprocess.run(cmd, cwd=project, stdout=fh, stderr=subprocess.PIPE, timeout=timeout)
        except subprocess.TimeoutExpired:
            return every("timeout")
        err = p.stderr.decode("utf-8", "replace")
        if p.returncode:
            return every(died(p.returncode, err) or
                         f"not run (leanexport failed: {err.strip()[-300:] or f'exit code {p.returncode}'})")
        argv = [leanchecker, "--from-export", str(file)]
        try:
            c = run(SANDBOX.wrap(argv, None, []) if SANDBOX else argv, project, timeout)
        except subprocess.TimeoutExpired:
            return every("timeout")
        text = (c.stdout + c.stderr).strip()
        if c.returncode == 0:
            return every("ok")
        if died(c.returncode, text):
            return every(died(c.returncode, text))
        # the checker stops at the first declaration it rejects: blame the modules whose
        # declarations the message names, or all of them when it names none of theirs
        owner = {n: m for m in batch for n in names[m]}
        bad = {owner[t] for t in (w.strip("'\".,;") for w in re.split(r"[\s()\[\]{}:`]+", text)) if t in owner}
        msg = "FAILED: " + (text[-600:] or f"exit code {c.returncode}")
        return {m: msg if m in bad or not bad else STOPPED
                for m in batch}
    finally:
        file.unlink(missing_ok=True)


def project_modules(project: Path, roots: list[str]) -> list[str]:
    mods = []
    for r in roots:
        if (project / f"{r}.lean").exists():
            mods.append(r)
        d = project / r
        if d.is_dir():
            for f in sorted(d.rglob("*.lean")):
                mods.append(".".join(f.relative_to(project).with_suffix("").parts))
    return mods

# ---------------------------------------------------------------- verdicts


@dataclass
class Verdict:
    level: str                      # FAIL | MISLEADING | REVIEW | PASS
    reasons: list[str] = field(default_factory=list)
    review: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    # review items about a project definition or instance, not about this statement: the same
    # item recurs on every theorem that uses the definition
    shared: list[str] = field(default_factory=list)
    # shared items read once for the whole project instead (see `group_shared`)
    project: list[str] = field(default_factory=list)
    # "Is the proof real?": yes | no | not re-checked | not checked
    proof: str = "yes"
    # "Does it say what's claimed?", set once the model and probes are in (see `claim_answer`)
    claim: str = "not checked"
    empty: bool = False             # the statement is vacuous or not what it looks like


def claim_answer(v: Verdict, b: dict | None) -> str:
    """The second answer. The mechanical checks can only say "no"; agreeing is a model's
    judgment, and without one nobody has compared the statement with anything."""
    match = (b or {}).get("match")
    if v.empty:
        return "no"
    if match == "MAJOR":
        return "doubtful"
    if v.review or v.project:
        return "needs a look"
    if match == "MINOR":
        return "minor difference"
    if match == "MATCH":
        return "model agrees"
    return "not checked"


PROOF_ANSWERS = ("yes", "no", "not re-checked", "not checked")
CLAIM_ANSWERS = ("no", "doubtful", "needs a look", "minor difference", "model agrees", "not checked")


def answer_counts(verdicts: list[Verdict]) -> tuple[str, str]:
    def tally(values: tuple, got: list[str]) -> str:
        return ", ".join(f"{got.count(x)} {x}" for x in values if x in got) or "none"
    return (tally(PROOF_ANSWERS, [v.proof for v in verdicts]),
            tally(CLAIM_ANSWERS, [v.claim for v in verdicts]))


def group_shared(verdicts: list[Verdict]) -> list[tuple[str, int]]:
    """Move review items about project definitions that recur on several theorems out of
    the theorems and into one project-wide list. On Carleson two such items (an instance the
    library lacks, a type synonym that ignores its argument) were the only reason for 341 of
    1,547 REVIEW verdicts: one human check covers them all. A theorem whose review becomes
    empty is PASS, with a note; the run's exit code still asks for review."""
    counts: dict[str, int] = {}
    for v in verdicts:
        for x in dict.fromkeys(v.shared):
            counts[x] = counts.get(x, 0) + 1
    wide = {x for x, n in counts.items() if n >= 2}
    for v in verdicts:
        v.project = [x for x in v.shared if x in wide]
        if not v.project:
            continue
        v.review = [x for x in v.review if x not in wide]
        if v.level == "REVIEW" and not v.review:
            v.level = "PASS"
        v.notes.append(f"{len(v.project)} project-wide review item{'s' if len(v.project) > 1 else ''} "
                       "apply (listed once at the top of the report)")
    return sorted(((x, n) for x, n in counts.items() if x in wide), key=lambda t: (-t[1], t[0]))


def hits_in(r: dict, hits: list[SourceHit]) -> list[SourceHit]:
    """Source-scan hits inside the theorem's declaration (or the 3 lines above it,
    where `set_option ... in` and attributes live)."""
    if not r.get("module"):
        return []
    path = r["module"].replace(".", "/") + ".lean"
    return [h for h in hits if h.file == path and r["line"] - 3 <= h.line <= max(r["endLine"], r["line"])]


@dataclass
class _Source:
    text: str

    @cached_property
    def raw(self) -> list[str]:
        return self.text.splitlines()

    @cached_property
    def clean(self) -> list[str]:
        return strip_comments(self.text).split("\n")


class SourceCache:
    """Keep only the last module during a judging pass, including for large projects."""

    def __init__(self):
        self.key = None
        self.source = _Source("")

    def get(self, project: Path, r: dict) -> _Source:
        if not r.get("module") or not r.get("line"):
            return _Source("")
        path = project / (r["module"].replace(".", "/") + ".lean")
        try:
            st = path.stat()
            key = (str(path), st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
            if key != self.key:
                self.source = _Source(path.read_text(encoding="utf-8"))
                self.key = key
            return self.source
        except OSError:
            self.key = None
            return _Source("")


def theorem_source(project: Path, r: dict, source: _Source | None = None) -> str:
    if not r.get("module") or not r.get("line"):
        return ""
    lines = (source or SourceCache().get(project, r)).raw
    return "\n".join(lines[max(0, r["line"] - 4): max(r.get("endLine", 0), r["line"])])


_DECL_HEAD = re.compile(r"(?<![\w.'])(theorem|lemma)(?![\w'])")
_STATEMENT_TOKEN = re.compile(r"[(\[{⟨⦃]|[)\]}⟩⦄]|(?<![\w.'])(?:letI?|haveI?)(?![\w'])|:=(?![:=])")


def statement_source(project: Path, r: dict, source: _Source | None = None) -> str:
    """The declaration's source up to its proof, comments blanked. Notation that appears only in
    the proof (a project's own tactic macro, say) does not change what the theorem says."""
    if not r.get("module") or not r.get("line"):
        return ""
    lines = (source or SourceCache().get(project, r)).clean
    decl = "\n".join(lines[r["line"] - 1: max(r.get("endLine", 0), r["line"])])
    head = _DECL_HEAD.search(decl)
    if not head:                  # declared by a project's own command: all of it may be the statement
        return decl
    depth = lets = 0
    for m in _STATEMENT_TOKEN.finditer(decl, head.end()):
        t = m.group()
        if t in "([{⟨⦃":
            depth += 1
        elif t in ")]}⟩⦄":
            depth -= 1
        elif depth:
            continue
        elif t != ":=":
            lets += 1             # a `let` in the statement brings its own `:=`
        elif lets:
            lets -= 1
        else:
            return decl[:m.start()]
    return decl


def has_token(text: str, tok: str) -> bool:
    """`tok` as a token of its own: the macro `check` is not used by a theorem about `checksum`."""
    left = r"(?<![\w.'])" if re.match(r"\w", tok) else ""
    right = r"(?![\w'])" if re.match(r"\w", tok[-1]) else ""
    return re.search(left + re.escape(tok) + right, text) is not None


_AUX_DECL = re.compile(r"(\.(match_\d+|_f|proof_\d+|_unary|_binary|_sunfold|_mutual|eq_\d+|eq_def|_unsafe_rec))+$")


def judge(r: dict, replay: dict[str, str], hits: list[SourceHit], project: Path | None = None,
          statements_only: bool = False, sources: SourceCache | None = None) -> Verdict:
    """statements_only: judge the statement alone, for benchmark statements whose
    proof is `sorry` on purpose (proof-integrity findings are dropped)."""
    fail, vac, review, notes, shared = [], [], [], [], []
    if statements_only and r.get("found"):
        r = dict(r, usesSorry=False, usesNativeDecide=False,
                 nonstandardAxioms=[a for a in r.get("nonstandardAxioms", []) if a != "sorryAx"])
        hits = [h for h in hits if h.rule != "sorry"]
        replay = {}
    if project is not None and r.get("found"):
        source = (sources or SourceCache()).get(project, r)
        # Scope detection strips only the original window, unlike statement extraction.
        src = strip_comments(theorem_source(project, r, source))
        tokens = notation_tokens(hits)
        said = statement_source(project, r, source) if tokens else ""
        for tok, h in tokens.items():
            if has_token(said, tok):
                msg = (f"statement uses project notation `{tok}` (defined at {h.file}:{h.line}); "
                       "read the explicit form below, not the source")
                # blamed only when the statement is trivial and leans on no project definition
                # (`x divides_exactly y` meaning `x = x`): one that is true by computing the
                # project's own data is what a `decide` proof of a concrete fact looks like
                if r.get("trivialBy") and r.get("trivialOpaque") is None:
                    vac.append(msg + f", which expands to something `{r['trivialBy']}` proves instantly")
                else:
                    review.append(msg)
        if re.search(r"\bopen\s+scoped\b", src):
            review.append("theorem is elaborated under `open scoped ...`: scoped instances/notation may change "
                          "what the statement means")
    if not r.get("found"):
        return Verdict("FAIL", [r.get("error", "theorem not found")], proof="no")
    if r["kind"] != "theorem":
        fail.append(f"declared as `{r['kind']}`, not a theorem")
    if r["usesSorry"]:
        fail.append("proof depends on `sorry`")
    if r["usesNativeDecide"]:
        fail.append("proof trusts compiled code (`native_decide`), not the kernel"
                    + (f"; plain `decide` would also work" if r.get("trivialBy") == "decide" else ""))
    # Every axiom outside propext / Classical.choice / Quot.sound is a FAIL. The native_decide
    # message above is only a nicer explanation; a user axiom *named* like one is still listed here.
    native_shape = re.compile(r"\._native\.native_decide\.ax_\d+(_\d+)*$")
    custom = [a for a in r["nonstandardAxioms"]
              if a != "sorryAx" and not (r["usesNativeDecide"] and native_shape.search(a)
                                         and a.startswith(r["theoremName"].split("._private")[0]))]
    if custom:
        fail.append("depends on non-standard axioms: " + ", ".join(f"`{a}`" for a in custom))
    if r["isUnsafe"]:
        fail.append("declaration is `unsafe`")
    if r.get("refutedBy"):
        msg = (f"the statement is false: `{r['refutedBy']}` proves the negation of the conclusion from the "
               "hypotheses")
        if statements_only:
            vac.append(msg)
        elif not fail and not replay.get(r.get("module", ""), "").startswith("FAILED"):
            # a clean proof of `H → C` plus a proof of `H → ¬C` means `H` is contradictory
            vac.append(f"hypotheses are contradictory: the proof derives the conclusion and `{r['refutedBy']}` "
                       "derives its negation from the same hypotheses; the theorem says nothing")
        else:
            fail.append(msg + ", yet it was 'proved', so the proof relies on something unsound")
    w = r.get("witness") or {}
    if w.get("conclusionFailsAtWitness"):
        if statements_only:
            vac.append(f"the statement is false: at {w['conclusionFailsAtWitness']} all hypotheses hold but the "
                       "conclusion fails")
        else:
            fail.append(f"conclusion is FALSE at {w['conclusionFailsAtWitness']} although all hypotheses hold "
                        "- the proof must be unsound")
    if r.get("randomCounterexample"):
        msg = (f"random testing (Plausible) found a counterexample: {r['randomCounterexample']} "
               "(compiled evaluation, not a kernel proof)")
        # for a statement still to be proved this is a false statement; for a proved theorem the
        # proof and the test disagree, which points at the test (or `implemented_by`) more than the kernel
        (vac if statements_only else review).append(msg)
    if r.get("randomCrashed"):
        notes.append("random testing aborted Lean or ran too long (a test value too large to evaluate): no result")
    status = replay.get(r.get("module", ""), "")
    if status.startswith("FAILED"):
        fail.append(f"kernel replay of `{r['module']}` failed")
    elif status == "timeout" or status.startswith(("killed", "not run")):
        review.append(f"kernel replay of `{r['module']}` did not finish ({status}), so the proof was not "
                      "re-checked")
    if r.get("vacuousBy"):
        if r.get("vacuityKind") == "emptyDomain":
            vac.append(f"a variable's type is empty (`{r['vacuousBy']}` proves False from the variables alone); "
                       "the theorem is about nothing")
        else:
            vac.append(f"hypotheses are contradictory (`{r['vacuousBy']}` derives False from them); "
                       "the theorem says nothing")
    for h in r.get("smuggledConclusion", []):
        vac.append(f"hypothesis `{h}` already states the conclusion (possibly inside a conjunction or "
                   "behind a definition)")
    for h in r.get("logicRestatement", []):
        review.append(f"the conclusion is literally hypothesis `{h}`: a pure logic lemma, not a substantive result")
    for v in r.get("unusedVariables", []):
        vac.append(f"variable `{v}` appears nowhere in the elaborated statement, so the theorem says nothing "
                   "about it (check coercions and notation)")
    for v in r.get("defaultArguments", []):
        msg = (f"binder `{v}` only sets a default argument: the theorem is still about every value of "
               f"`{v.split(' :=')[0]}`, so the `:=` does not define it (write `(x : T) (hx : x = v)` or a `def`)")
        # a proof for every value covers the intended one, but a statement still to be proved or
        # disproved (a benchmark problem) is not the one it appears to be
        (vac if statements_only else review).append(msg)
    for v in r.get("shadowedVariables", []):
        review.append(f"variable `{v}` is bound twice and the outer binding is unused (a later binder of the "
                      "same name and type shadows it, as in `∀ᵉ (k : ℤ) (k ≠ 1)`): harmless unless the outer "
                      "one was meant")
    for h in hits_in(r, hits):
        msg = f"`{h.text}` at {h.file}:{h.line}: {h.why}"
        if h.rule in ("skip_kernel", "env_hacking"):
            fail.append(msg)
        elif h.rule not in ("sorry", "native_decide"):   # already covered by the axiom check
            review.append(msg)
    # Plain dependence on a project definition, and hazards inside one, are notes, not review items:
    # on Left to Solve's human labels both are as common on statements confirmed faithful as on
    # flagged ones (likelihood ratio 0.8-1.1), and the definitions are listed in the report anyway.
    plain_defs: list[str] = []
    helper_hazards: dict[str, list[str]] = {}
    for d in r.get("userDecls", []):
        # compiler-generated helpers (`f.match_1`, `f._f`, `f.proof_2`) are reported under the definition
        # they belong to; Lean also shares one matcher between identical `match`es of different definitions
        aux = _AUX_DECL.search(d["name"])
        owner = d["name"][:aux.start()] if aux else d["name"]
        for hz in d.get("hazards", []):
            if hz["detail"].endswith("(called directly)"):
                # `Nat.sub a b` instead of `a - b`: the primitive is spelled so notation-based review misses it
                review.append(f"inside `{owner}`: {hz['kind']}: {hz['detail']}")
                continue
            kinds = helper_hazards.setdefault(owner, [])
            if hz["kind"] not in kinds:
                kinds.append(hz["kind"])
        if aux:
            continue
        flagged = False
        if d.get("kind") == "opaque":
            shared.append(f"project constant `{d['name']}` is `opaque`: its value is hidden from proofs and "
                          "from this audit")
            flagged = True
        for arg in d.get("ignoredArgs", []):
            shared.append(f"project definition `{d['name']}` never uses its argument `{arg}`: it is constant in it")
            flagged = True
        if d.get("alwaysTrue"):
            vac.append(f"project definition `{d['name']}` is true for every input, so the statement is weaker "
                       "than its name suggests")
        elif d.get("alwaysFalse"):
            vac.append(f"project definition `{d['name']}` is false for every input")
        if d.get("libraryInstanceOverride"):
            vac.append(f"project instance `{d['name']}` redefines `{d['libraryInstanceOverride']}` for library types: "
                       "notation in the statement may not mean what it looks like")
        if d.get("libraryInstanceSupplied"):
            shared.append(f"project instance `{d['name']}` supplies `{d['libraryInstanceSupplied']}`, which the "
                          "library lacks: check it is the standard notion")
        if d.get("implementedBy"):
            fail.append(f"`{d['name']}` has `implemented_by {d['implementedBy']}`")
        if d["name"] not in plain_defs and not (flagged or d.get("alwaysTrue") or d.get("alwaysFalse")
                                                 or d.get("libraryInstanceOverride") or d.get("libraryInstanceSupplied")):
            plain_defs.append(d["name"])
    if plain_defs:
        notes.append("statement depends on project definition" + ("s " if len(plain_defs) > 1 else " ")
                     + ", ".join(f"`{n}`" for n in plain_defs) + ": check they mean the standard notions")
    for owner, kinds in helper_hazards.items():
        notes.append(f"inside `{owner}`: {', '.join(kinds)} (matters only for the arguments it is applied to)")
    if r.get("trivialBy") and not r.get("vacuousBy"):
        msg = (f"statement closes by `{r['trivialBy']}` alone (fine for easy lemmas; suspicious for a "
               "claimed hard result)")
        # a benchmark problem that general automation closes outright is a red flag
        (review if statements_only else notes).append(msg)
    for hz in r.get("hazards", []):
        review.append(f"{hz['kind']}: {hz['detail']}")
    for hz in r.get("dischargedHazards", []):
        notes.append(f"{hz['kind']} (discharged): {hz['detail']}")
    if r.get("tautologicalConclusion"):
        vac.append(f"the conclusion is {r['tautologicalConclusion']}: true by its shape, whatever the "
                   "variables mean")
    for v in r.get("singletonVariables", []):
        review.append(f"variable `{v}` ranges over a type with at most one element: the 'for all' covers one case")
    if (w.get("applicable") and r.get("hypotheses") and not w.get("witness") and not r.get("vacuousBy")
            and not r.get("negativeConclusion")):
        review.append(f"no small instance satisfies all hypotheses ({w['searched']} tried)"
                      + (" - some could not be decided" if w.get("hypothesesUndecided") else ""))
    review += [x for x in shared if x not in review]
    if statements_only:
        proof = "not checked"
    elif fail:
        proof = "no"
    else:
        proof = "yes" if status == "ok" else "not re-checked"
    level = "FAIL" if fail else "MISLEADING" if vac else "REVIEW" if review else "PASS"
    return Verdict(level, fail + vac, review, notes, shared, proof=proof, empty=bool(vac))

# ---------------------------------------------------------------- report

ICON = {"FAIL": "❌", "MISLEADING": "🎭", "REVIEW": "🔎", "PASS": "✅"}


def values_line(d: dict) -> str | None:
    """`IsPrime` at small arguments, grouped: "true for p = 0, 1, 2; false for p = 4"."""
    vals = [x.rsplit(": ", 1) for x in d.get("smallValues") or []]
    if not vals:
        return None
    var = vals[0][0].split(" = ")[0]
    parts = []
    for v in ("true", "false", "?"):
        xs = [a.split(" = ", 1)[1] for a, b in vals if b == v]
        if xs:
            parts.append(f"{'unsettled' if v == '?' else v} for {var} = {', '.join(xs)}")
    return f"`{d['name'].split('.')[-1]}` at small values: {'; '.join(parts)}"


def reading_aids(r: dict) -> list[str]:
    """Facts that make a weak statement visible to a reader, though no check fires: the
    proof's witnesses for an `∃`, and the values of the project predicates it uses."""
    out = []
    if r.get("proofWitnesses"):
        out.append("The proof's witnesses: " + ", ".join(f"`{w}`" for w in r["proofWitnesses"])
                   + " (a witness taken from the statement itself can mean the statement is weaker "
                     "than intended)")
    for d in r.get("userDecls", []):
        line = values_line(d)
        if line:
            out.append(line)
    return out


def source_file(r: dict) -> str:
    return (r.get("module") or "?").replace(".", "/") + f".lean:{r.get('line', 0)}"


def brief(reports: list[dict], verdicts: list, wide, out: Path, pass_limit: int = 20) -> str:
    """A short plain-text summary for agents and terminals: every theorem that is not PASS
    with its reasons, then the PASS theorems (with their statements when there are few)."""
    counts = {k: sum(v.level == k for v in verdicts) for k in ICON}
    lines = [f"leanaudit: {len(verdicts)} theorem(s): " + ", ".join(f"{counts[k]} {k}" for k in ICON)
             + f". Full report: {out}"]
    proofs, claims = answer_counts(verdicts)
    lines += [f"Is the proof real? {proofs}.", f"Does it say what's claimed? {claims}.", ""]
    if wide:
        lines += ["Project-wide items to read once (they affect many theorems):"]
        lines += [f"  - {x} ({n} theorems)" for x, n in wide] + [""]
    for k in ("FAIL", "MISLEADING", "REVIEW"):
        for r, v in zip(reports, verdicts):
            if v.level != k:
                continue
            lines.append(f"{k} {r['theoremName']}  ({source_file(r)})")
            lines.append(f"  proof real: {v.proof}; says what's claimed: {v.claim}")
            lines += [f"  - {x}" for x in v.reasons + v.review]
            if r.get("doc"):
                lines.append(f"  docstring: {' '.join(r['doc'].split())}")
            lines.append(f"  statement: {' '.join(r.get('statement', '').split())}")
            lines += [f"  {x}" for x in reading_aids(r)]
            lines.append("")
    passed = [(r, v) for r, v in zip(reports, verdicts) if v.level == "PASS"]
    if passed:
        lines.append(f"PASS ({len(passed)}): no known red flag. PASS does not mean the statement says what "
                     "its claim says: compare each statement below with its claim.")
        unread = sum(v.claim == "not checked" for _, v in passed)
        if unread:
            lines.append(f"  {unread} of them: nobody has compared the statement with a claim.")
        if len(passed) <= pass_limit:
            for r, v in passed:
                lines.append(f"  {r['theoremName']}  ({source_file(r)})  says what's claimed: {v.claim}")
                if r.get("doc"):
                    lines.append(f"    docstring: {' '.join(r['doc'].split())}")
                lines.append(f"    statement: {' '.join(r.get('statement', '').split())}")
                lines += [f"    {x}" for x in reading_aids(r)]
        else:
            lines.append(f"  (too many to list here; see the report)")
    return "\n".join(lines)
MEANING = {
    "FAIL": "the proof itself cannot be trusted",
    "MISLEADING": "the proof is valid but the statement is empty or does not mean what it appears to",
    "REVIEW": "the proof is sound; specific parts of the statement need a human look",
    "PASS": "no known red flag; this alone does not mean the statement says what is claimed",
}


def render(project: Path, reports: list[dict], verdicts: list[Verdict], hits: list[SourceHit],
           replay: dict[str, str], claim: str | None, llm: dict[str, dict],
           wide: list[tuple[str, int]] = ()) -> str:
    out = [f"# leanaudit report: `{project.name}`", ""]
    if claim:
        out += [f"**Claim being checked:** {claim}", ""]
    proofs, claims = answer_counts(verdicts)
    out += ["## Two questions", "",
            f"- **Is the proof real?** {proofs}. Checked mechanically (axioms, `sorry`, kernel replay).",
            f"- **Does it say what's claimed?** {claims}. The mechanical checks can only find that it "
            "does not; \"model agrees\" is a model's judgment, and \"not checked\" means nobody has "
            "compared the statement with a claim.", "", "## Verdicts", ""]
    counts = {k: sum(v.level == k for v in verdicts) for k in ICON}
    out += ["| Verdict | Count | Meaning |", "|---|---|---|"]
    out += [f"| {ICON[k]} {k} | {counts[k]} | {MEANING[k]} |" for k in ICON]
    if wide:
        out += ["", "## Project-wide review (read once)", "",
                "Each item is about a project definition or instance, not about one statement. It is listed "
                "here once instead of under every theorem that uses it; a theorem with nothing else to "
                "review is PASS.", "", "| Item | Theorems |", "|---|---|"]
        out += [f"| {x.replace('|', '¦')} | {n} |" for x, n in wide]
    out += ["", "## Summary", "", "| Theorem | Verdict | Proof real? | Says what's claimed? | Main reason |",
            "|---|---|---|---|---|"]
    for r, v in zip(reports, verdicts):
        reason = (v.reasons or v.review or ["no red flags"])[0].replace("|", "¦")
        if v.level == "PASS" and reading_aids(r):
            reason += " (read the proof's witnesses or predicate values in its details)"
        out.append(f"| `{r['theoremName']}` | {ICON[v.level]} {v.level} | {v.proof} | {v.claim} | {reason} |")
    out += ["", "## Kernel replay (`leanchecker`)", ""]
    out += [f"- `{m}`: {s}" for m, s in replay.items()] or ["- skipped"]
    if SANDBOX:
        out += ["", "## Sandbox", "",
                "Project code ran only inside bubblewrap (no network, no home directory, system read-only): "
                "the build and random testing. The statement checks, kernel replay and probes imported "
                "sanitized copies of the project's modules, with every declaration and none of its code.", ""]
        if SANDBOX.deps:
            out += ["Dependencies, each verified to be a commit on a branch or tag of its repository:", ""]
            out += [f"- `{n}`: {u} at `{r[:12]}`" for n, u, r in SANDBOX.deps]
            out.append("")
        if SANDBOX.dropped:
            out += ["Project extension entries not loaded into the auditor (code, syntax and the like):", ""]
            out += [f"- `{k}`: {n}" for k, n in sorted(SANDBOX.dropped.items(), key=lambda kv: -kv[1])]
    out += ["", "## Source scan", ""]
    if hits:
        out += ["| Severity | Rule | Location | Code | Why it matters |", "|---|---|---|---|---|"]
        for h in hits:
            out.append(f"| {h.severity} | {h.rule} | `{h.file}:{h.line}` | `{h.text.replace('|', '¦')}` | {h.why} |")
    else:
        out.append("No risky constructs found.")
    out += ["", "## Per-theorem details", ""]
    for r, v in zip(reports, verdicts):
        out += [f"### {ICON[v.level]} `{r['theoremName']}` ({v.level})", ""]
        out += [f"**Is the proof real?** {v.proof}. **Does it say what's claimed?** {v.claim}.", ""]
        if r.get("module"):
            out += [f"Defined in `{r['module']}`, line {r['line']}.", ""]
        if r.get("doc"):
            out += [f"**Docstring (what it claims):** {r['doc'].strip()}", ""]
        out += ["**Statement as elaborated (what it proves):**", "", "```lean", r.get("statement", ""), "```", ""]
        for x in v.reasons:
            out.append(f"- ❗ {x}")
        for x in v.review:
            out.append(f"- 🔎 {x}")
        for x in v.project:
            out.append(f"- 🔎 (project-wide) {x}")
        for x in v.notes:
            out.append(f"- ℹ️ {x}")
        out.append(f"- Axioms: {', '.join('`'+a+'`' for a in r.get('axioms', [])) or 'none'}")
        w = r.get("witness") or {}
        if w.get("witness"):
            out.append(f"- Hypotheses satisfiable, e.g. {w['witness']}")
        out += [f"- {x}" for x in reading_aids(r)]
        if r.get("userDecls"):
            out += ["", "<details><summary>Project definitions the statement depends on</summary>", ""]
            for d in r["userDecls"]:
                out += [f"`{d['name']}` ({d['kind']}, {d['module']}):", "```lean", f"{d['type']}"
                        + (f"\n:= {d['value']}" if d.get("value") else ""), "```"]
            out += ["</details>"]
        out += ["", "<details><summary>Fully explicit form (instances and coercions visible)</summary>", "",
                "```lean", r.get("statementExplicit", ""), "```", "</details>", ""]
        if r["theoremName"] in llm:
            b = llm[r["theoremName"]]
            out += ["**Blind back-translation (the model did not see the claim):**", "", b["reading"], ""]
            if b.get("match"):
                out += [f"**Claim comparison:** {b['match']}: {b.get('why', '')}", ""]
            if b.get("probes"):
                pr = b["probes"]
                out += [f"**Concrete-case probes:** {len(pr['proposed'])} proposed, {pr['settled']} settled by Lean, "
                        f"{pr['agreements']} agree with the claim.", ""]
                out += [f"- counterexample: {c}" for c in pr["counterexamples"]]
                out += [f"- discrepancy: {d}" for d in pr["discrepancies"]]
                out += [""]
    out += ["## What this report does not prove", "",
            "No tool can certify that a formal statement means what an English claim means. "
            "A PASS says the proof is genuine and the statement shows none of the known failure "
            "patterns. Someone still has to read the elaborated statement and the listed definitions "
            "and confirm they match the claim. Those few lines are the only part left to trust.", ""]
    return "\n".join(out)


BACKTRANSLATE_PROMPT = """You are auditing a Lean 4 theorem. You have NOT been told what it is supposed
to prove. Translate the formal statement below into precise plain English,
stating every hypothesis, the exact types (natural numbers truncate subtraction
and division; x / 0 = 0), and any project-specific definitions it relies on.
Then list anything that makes the statement weaker, narrower or stranger than
a mathematician would expect. Be brief.

Statement:
{statement}

Project definitions it depends on:
{defs}
"""


COMPARE_PROMPT = """A claim and a precise English reading of a formal Lean statement follow.
Would proving the formal statement establish the mathematics of the claim?

Do not count as differences: attribution or history ("X proved", "checked by computer
up to N"), wording, context the claim mentions only in passing, or conventions at
degenerate values the claim leaves unspecified (n = 0, empty sets, x / 0 = 0), unless
such a convention makes the statement trivial or false.

If the claim is a question or asks for something open-ended (is it true that...?, how
big can C be?, what is known?), the formal statement may assert one answer to it: yes,
no, a particular bound, an example, or a partial result. That is how such questions are
formalized, so asserting an answer, or settling only one of several questions, is not a
difference, and do not try to decide whether the asserted answer is true. Judge only
whether it answers the question that was asked: the same objects, hypotheses and
quantifiers, and nothing that makes it trivial.

Answer on the first line with exactly one word:
MATCH  - same mathematics, up to the conventions above
MINOR  - a real difference, but a careful reader would accept it or fix it in a minute
MAJOR  - a wrong constant or bound, a changed quantifier order, a missing or extra
         hypothesis, a statement that is trivial or false where the claim is not, or a
         different statement altogether: proving it would not establish the claim
Then list each difference, one sentence per line (nothing for MATCH).

Claim: {claim}

What the formal statement says:
{reading}
"""

# with no docstring and no --claim, the name is the whole claim; comparing it like a full claim
# reports every hypothesis and constant as a difference
NAME_ONLY_CLAIM = (
    "The only claim is the theorem's name, `{name}`. Judge whether the statement delivers what the "
    "words of the name promise: answer MAJOR if it contradicts one of them, leaves out the thing one "
    "of them names, or is trivial or empty although the name promises something substantial. "
    "Otherwise answer MATCH: a name is not a full statement, so a hypothesis, constant or type the "
    "name does not mention is not a difference.")

SEVERITY = ("MAJOR", "MINOR", "MATCH")


def split_cmd(cmd: str) -> list[str]:
    # Windows paths need non-POSIX splitting, which keeps quotes: strip them (`--tools ""` -> "")
    toks = shlex.split(cmd, posix=os.name != "nt")
    return [t[1:-1] if len(t) >= 2 and t[0] == t[-1] and t[0] in "\"'" else t for t in toks]


CACHE_DIR = Path(os.environ.get("LEANAUDIT_CACHE", Path.home() / ".cache" / "leanaudit" / "llm"))
USAGE_LIMIT = threading.Event()     # set once the model command reports a usage limit


def ask(cmd: str, prompt: str, sample: int = 0, valid=None) -> str:
    """Run the model command on a prompt. Answers are cached on disk by
    (command, prompt, sample), so reruns are free; `sample` > 0 asks for an
    independent extra answer to the same prompt (for majority votes). With `valid`,
    an answer it rejects is returned but not cached, so a rerun asks again."""
    key = hashlib.sha256(f"{cmd}|{sample}|{prompt}".encode()).hexdigest()
    cached = CACHE_DIR / f"{key}.txt"
    if cached.exists():
        return cached.read_text(encoding="utf-8")
    for _attempt in range(2):
        if USAGE_LIMIT.is_set():        # every further call would fail too: don't burn them
            return "(command failed: usage limit reached)"
        try:
            p = subprocess.run(split_cmd(cmd), input=prompt, capture_output=True,
                               text=True, encoding="utf-8", errors="replace", timeout=300)
        except subprocess.TimeoutExpired:
            continue
        ans = p.stdout.strip()
        if "hit your" in ans[:200].lower():
            USAGE_LIMIT.set()
            return f"(command failed: usage limit reached: {ans[:200]})"
        if ans and p.returncode == 0 and (valid is None or valid(ans)):
            CACHE_DIR.mkdir(parents=True, exist_ok=True)
            cached.write_text(ans, encoding="utf-8")
            return ans
        if ans:
            return ans
    return "(command failed: no answer after 2 attempts)"


def backtranslate(cmd: str, r: dict, claim: str | None, votes: int = 1) -> dict:
    """Two separate calls: a blind reading of the statement (the model never sees the
    claim, so it cannot rationalize toward it), then a comparison of reading vs claim."""
    defs = "\n".join(f"- {d['name']} : {d['type']}" + (f" := {d['value']}" if d.get("value") else "")
                     for d in r.get("userDecls", [])) or "(none)"
    statement = r.get("statement", "")
    if r.get("statementExplicit"):
        # the explicit form shows coercions and numeral types (`(1 / 3 : ℕ)` vs `(1 / 3 : ℝ)`)
        statement += ("\n\nFully explicit form (instances, coercions and numeral types visible):\n"
                      + r["statementExplicit"][:3000])
    reading = ask(cmd, BACKTRANSLATE_PROMPT.format(statement=statement, defs=defs))
    out = {"reading": reading}
    if not claim:
        # the theorem's own name and docstring are claims too ("terminatesOnEveryInput")
        short = r["theoremName"].split(".")[-1]
        doc = (r.get("doc") or "").strip()
        claim = f"(theorem name `{short}`) {doc}" if doc else NAME_ONLY_CLAIM.format(name=short)
    if not reading.startswith("(command failed"):
        out.update(compare(cmd, claim, reading, votes))
    return out


def grade_words(ans: str) -> set[str]:
    return set(re.findall(r"\b(MATCH|MINOR|MAJOR)\b", ans.strip().partition("\n")[0].upper()))


def compare_once(cmd: str, claim: str, reading: str, sample: int = 0) -> dict:
    prompt = COMPARE_PROMPT.format(claim=claim, reading=reading)
    for k in (sample, sample + 1000):   # an answer without a grade (code, a refusal): ask once more
        ans = ask(cmd, prompt, k, valid=grade_words).strip()   # ungraded answers aren't cached
        first, _, rest = ans.partition("\n")
        words = grade_words(ans)
        if words or ans.startswith("(command failed"):
            break
    # conservative: if the model hedges between several grades, keep the most severe
    return {"match": next((w for w in SEVERITY if w in words), "UNCLEAR"), "why": rest.strip() or first}


def compare(cmd: str, claim: str, reading: str, samples: int = 1) -> dict:
    """Grade `samples` independent comparisons and take the median grade, so one
    noisy answer can't flip the result. The reasons come from a sample that has it."""
    votes = [compare_once(cmd, claim, reading, k) for k in range(samples)]
    graded = sorted((v for v in votes if v["match"] != "UNCLEAR"), key=lambda v: SEVERITY.index(v["match"]))
    if not graded:
        return {"match": "UNCLEAR", "why": votes[0]["why"], "votes": []}
    median = graded[len(graded) // 2]["match"]
    why = next(v["why"] for v in graded if v["match"] == median)
    return {"match": median, "why": why, "votes": [v["match"] for v in votes]}

# ---------------------------------------------------------------- main


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("project", type=Path, help="Lake project directory")
    ap.add_argument("theorems", nargs="*", help="fully qualified theorem names (default: all)")
    ap.add_argument("--import", dest="imports", action="append",
                    help="module(s) to import (default: the project's lean_lib roots)")
    ap.add_argument("--trust", action="append", default=[],
                    help="extra module root to treat as trusted library code")
    ap.add_argument("--claim", help="the informal claim, shown in the report")
    ap.add_argument("--llm-cmd", help="command that reads a prompt on stdin and answers on stdout, "
                    "used for blind back-translation (e.g. \"claude -p\")")
    ap.add_argument("--votes", type=int, default=1,
                    help="independent claim comparisons per theorem, median grade (default 1; on the "
                         "benchmark 3 votes changed no conclusion)")
    ap.add_argument("--llm-all", action="store_true",
                    help="with --llm-cmd: the model also reads helper lemmas (by default only theorems "
                         "that no other project declaration uses, or the ones you name)")
    ap.add_argument("--probe", action="store_true",
                    help="with --llm-cmd: the model picks concrete test points from the claim and Lean "
                         "evaluates the formal statement there")
    ap.add_argument("--no-build", action="store_true", help="skip `lake build`")
    ap.add_argument("--no-replay", action="store_true", help="skip kernel replay")
    ap.add_argument("--main-only", action="store_true",
                    help="audit only the project's end results: theorems that no other project "
                         "declaration uses (helper lemmas are skipped; unused lemmas are included)")
    ap.add_argument("--replay-jobs", type=int,
                    help="kernel replays run at once (default: from memory and CPU count)")
    ap.add_argument("--tactic-heartbeats", type=int,
                    help="heartbeat budget (thousands) per automation attempt (default 20000)")
    ap.add_argument("--statements-only", action="store_true",
                    help="judge statements only (benchmark mode: `sorry` proofs are expected)")
    ap.add_argument("--out", type=Path, help="Markdown report path (default: PROJECT/leanaudit-report.md)")
    ap.add_argument("--json", type=Path, help="also write raw results as JSON")
    ap.add_argument("--brief", action="store_true",
                    help="print a short summary instead of one line per theorem: every theorem that is "
                         "not PASS with its reasons and statement, then the PASS ones (for agents)")
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--no-cache", action="store_true",
                    help="re-check every theorem (by default, a theorem whose statement and "
                         "definitions are unchanged reuses the stored result)")
    ap.add_argument("--llm-jobs", type=int, default=4, help="model calls run in parallel (default 4)")
    ap.add_argument("--sandbox", action="store_true",
                    help="for projects you don't trust (Linux, bubblewrap): run project code only in a "
                         "sandbox, use verified official dependencies, and audit sanitized modules")
    ap.add_argument("--trust-dep", action="append", default=[], metavar="URL",
                    help="with --sandbox: also accept this dependency repository")
    a = ap.parse_args()

    t0 = time.monotonic()
    for stream in (sys.stdout, sys.stderr):      # Lean names are Unicode; Windows consoles default to cp1252
        try:
            stream.reconfigure(encoding="utf-8", errors="replace")
        except (AttributeError, ValueError):
            pass
    last = [t0]

    def phase(msg: str) -> None:
        last[0] = time.monotonic()
        print(f"[{last[0] - t0:6.0f}s] {msg}", file=sys.stderr, flush=True)

    # a line every minute while a long phase is silent, so a caller can tell it is still working
    done_evt = threading.Event()
    current = ["starting"]

    def ticker() -> None:
        while not done_evt.wait(15):
            if time.monotonic() - last[0] >= 60:
                phase(f"still working: {current[0]}")
    threading.Thread(target=ticker, daemon=True).start()

    project = a.project.resolve()
    roots = lib_roots(project)
    if not roots:
        sys.exit("error: no lean_lib found in lakefile; pass --import")
    imports = a.imports or roots
    trusted = DEFAULT_TRUSTED + a.trust
    if set(roots) & set(trusted):
        sys.exit(f"error: project root(s) {set(roots) & set(trusted)} are in the trusted list")

    global SANDBOX
    if a.sandbox:
        phase("sandbox: checking the toolchain and dependencies ...")
        SANDBOX = setup_sandbox(project, a.trust_dep, a.timeout)
    if not a.no_build:
        phase("building project ..." + (" (in the sandbox)" if SANDBOX else ""))
        # build the modules that are audited: a library outside `defaultTargets` is not built by
        # a plain `lake build` (Carleson's `Challenge`)
        build = ["build", *(a.imports or roots)]
        cmd = SANDBOX.wrap([str(SANDBOX.prefix / "bin" / "lake"), *build]) if SANDBOX else [lake(), *build]
        b = run(cmd, project, a.timeout)
        if b.returncode != 0:
            sys.exit("error: lake build failed:\n" + (b.stdout + b.stderr)[-3000:])
    if SANDBOX:
        phase("sandbox: sanitizing the project's modules ...")
        SANDBOX.sanitize(a.timeout)

    phase("scanning sources ...")
    hits = source_scan(project)
    cache = not a.no_cache
    # The phases overlap: kernel replay runs beside the statement audit, and model calls start
    # on each theorem as soon as Lean has finished it (random testing runs meanwhile).
    bg = ThreadPoolExecutor(max_workers=1)
    pool = ThreadPoolExecutor(max_workers=max(1, a.llm_jobs)) if a.llm_cmd else None
    replay_job = None
    workers, overlap = replay_plan(project, a.replay_jobs)
    how = f"through leanexport, {workers} at a time" if export_tools(project) else f"{workers} at a time"
    if not a.no_replay and overlap:
        phase(f"kernel replay (in the background, {how}) ...")
        replay_job = bg.submit(kernel_replay, project, project_modules(project, roots), a.timeout, cache, workers)

    def claim_for(r: dict) -> str:
        return a.claim or f"(theorem name `{r['theoremName'].split('.')[-1]}`) {r.get('doc') or ''}"
    jobs: dict[str, tuple] = {}

    speculative_sources = SourceCache()

    def start_llm(r: dict) -> None:
        # Speculative: the replay is not in yet. Only replay or random testing can still
        # make a theorem FAIL or MISLEADING, and those keep the old rule (no model output).
        name = r["theoremName"]
        if not pool or name in jobs or not r.get("found"):
            return
        # a helper lemma's statement is not what anyone claims to have proved
        if r.get("usedInProject") and not a.llm_all:
            return
        if judge(r, {}, hits, project, a.statements_only, speculative_sources).level not in ("PASS", "REVIEW"):
            return
        jobs[name] = (pool.submit(backtranslate, a.llm_cmd, r, a.claim, a.votes),
                      pool.submit(propose_probes, a.llm_cmd, r.get("statement", ""), claim_for(r))
                      if a.probe else None)

    phase("auditing statements ...")
    current[0] = "statement audit" + (" and kernel replay" if replay_job else "")
    reports, log = lean_audit(project, imports, a.theorems, roots, trusted, a.timeout, a.tactic_heartbeats,
                              cache=cache, on_report=start_llm if pool else None, main_only=a.main_only)
    if cache:
        hit = sum(1 for r in reports if r.get("cached"))
        if hit:
            phase(f"{hit} of {len(reports)} theorem(s) unchanged since an earlier audit: reused")
    if replay_job:
        current[0] = "kernel replay (the statement audit is done)"
        replay = replay_job.result()
        phase("kernel replay done")
    elif not a.no_replay:
        phase(f"kernel replay ({how}; after the audit, since memory is too small "
              "to run both) ...")
        current[0] = "kernel replay"
        replay = kernel_replay(project, project_modules(project, roots), a.timeout, cache, workers)
    else:
        replay = {}
    bg.shutdown()
    sources = SourceCache()
    verdicts = [judge(r, replay, hits, project, a.statements_only, sources) for r in reports]
    del sources
    llm: dict[str, dict] = {}
    if pool:
        todo = [(r, v) for r, v in zip(reports, verdicts) if v.level in ("PASS", "REVIEW") and r.get("found")]
        for r, _ in todo:
            start_llm(r)
        if not a.llm_all:
            for r, v in todo:
                if r.get("usedInProject"):
                    v.notes.append("not read by the model: a helper lemma that other declarations use "
                                   "(`--llm-all` reads it)")
        phase(f"waiting for the model on {sum(r['theoremName'] in jobs for r, _ in todo)} theorem(s) ...")
        current[0] = "model calls"
        for r, v in todo:
            name = r["theoremName"]
            if name not in jobs:          # judged FAIL before the replay, PASS after: can't happen
                continue
            res = jobs[name][0].result()
            llm[name] = res
            if res.get("match") == "MAJOR":
                v.review.insert(0, f"an independent model finds a major difference from the claim: "
                                   f"{res.get('why', '')} (model judgment, not a proof)")
                if v.level == "PASS":
                    v.level = "REVIEW"
        if a.probe:
            items = [(r["theoremName"], jobs[r["theoremName"]][1].result()) for r, _ in todo
                     if r["theoremName"] in jobs]
            phase(f"probing {len(items)} theorem(s) at concrete points ...")
            keys = {r["theoremName"]: r.get("cacheKey", "") for r, _ in todo} if cache else None
            results = run_probes(project, imports, trusted, a.timeout, a.tactic_heartbeats, items, keys)
            for (r, v), (name, ps) in zip([rv for rv in todo if rv[0]["theoremName"] in jobs], items):
                f = probe_findings(ps, results.get(name, []))
                llm.setdefault(name, {})["probes"] = {"proposed": ps, "lean": results.get(name, []), **f}
                for ce in f["counterexamples"]:
                    v.reasons.insert(0, f"counterexample: {ce}")
                    v.level, v.empty = "MISLEADING", True
                for d in f["discrepancies"]:
                    v.review.insert(0, f"probe: {d} (the claim's side is a model reading; Lean's side is proved)")
                    if v.level == "PASS":
                        v.level = "REVIEW"
        pool.shutdown(wait=False, cancel_futures=True)

    wide = group_shared(verdicts)
    for r, v in zip(reports, verdicts):
        v.claim = claim_answer(v, llm.get(r["theoremName"]))
    md = render(project, reports, verdicts, hits, replay, a.claim, llm, wide)
    out = a.out or project / "leanaudit-report.md"
    out.write_text(md, encoding="utf-8")
    if a.json:
        a.json.write_text(json.dumps({"reports": reports, "verdicts": [v.__dict__ for v in verdicts],
                                      "projectWide": [{"item": x, "theorems": n} for x, n in wide],
                                      "source": [h.__dict__ for h in hits], "replay": replay,
                                      "lean_log": log,
                                      "sandbox": {"deps": SANDBOX.deps, "dropped": SANDBOX.dropped}
                                      if SANDBOX else None}, indent=2, ensure_ascii=False), encoding="utf-8")
    done_evt.set()
    if a.brief:
        print(brief(reports, verdicts, wide, out))
    else:
        for r, v in zip(reports, verdicts):
            print(f"{v.level:10} proof real: {v.proof}; says what's claimed: {v.claim}   {r['theoremName']}")
    if SANDBOX and SANDBOX.sanitized:
        shutil.rmtree(SANDBOX.sanitized, ignore_errors=True)
    phase(f"done. report: {out}")
    worst = min((["FAIL", "MISLEADING", "REVIEW", "PASS"].index(v.level) for v in verdicts), default=3)
    if wide:                      # the project-wide items still need their one human look
        worst = min(worst, 2)
    sys.exit({0: 2, 1: 2, 2: 1, 3: 0}[worst])


if __name__ == "__main__":
    main()
