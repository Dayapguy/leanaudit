#!/usr/bin/env python3
"""Audit misformal-bench statements inside their own repository.

Each row's two statements (before and after its fix) are inserted into a copy
of the row's source file, at the repository's current HEAD, just before the
declaration they belong to, so the file's namespaces, `open`s, `variable`s,
local notation and definitions are in scope. The copy is compiled with the
repository's own Lean and Mathlib, with leanaudit appended at the end.

    python bench/mfb_context.py bench/data/mfb.jsonl --source compfiles \
        --repo ~/repos/compfiles --project ~/repos/compfiles --out bench/ctx_compfiles.jsonl \
        [--probes bench/probes.jsonl] [--jobs 4]

PutnamBench moved from one `putnam.lean` to one file per problem; rows are
mapped to `src/<name>.lean`. formal-conjectures rows whose statement contains
`answer(sorry)` (open problems whose answer is unknown) are skipped.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402
from mfb_run import HEARTBEATS, flags, normalize  # noqa: E402

KEYWORDS = r"(?:theorem|lemma|problem|def|abbrev|instance|example)"


def select(rows: list[dict], source: str) -> list[tuple[int, dict]]:
    out = []
    for i, r in enumerate(rows):
        if r["source"] != source or r["tier"] != "A_statement_fix" or not r["core"]:
            continue
        if r["kind"] not in ("theorem", "lemma", "problem") or r["stmt_old"].strip() == r["stmt_new"].strip():
            continue
        if "answer(sorry)" in r["stmt_old"] or "answer(sorry)" in r["stmt_new"]:
            continue
        out.append((i, r))
    return out


def head_file(row: dict, repo: Path, project: Path) -> Path:
    if row["source"] == "putnambench":
        return project / "src" / (row["decl"].split(".")[-1] + ".lean")
    return repo / row["file"]


def find_decl(lines: list[str], decl: str) -> int | None:
    parts = decl.split(".")
    for k in range(len(parts)):  # full name first, then drop leading namespaces
        name = re.escape(".".join(parts[k:]))
        pat = re.compile(rf"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*{KEYWORDS}\s+{name}(?![\w.'])")
        for j, l in enumerate(lines):
            if pat.match(l):
                return j
    return None


def block_start(lines: list[str], j: int) -> int:
    """Move up over the declaration's attributes and docstring."""
    while j > 0:
        prev = lines[j - 1].strip()
        if prev.startswith("@["):
            j -= 1
        elif prev.endswith("-/"):
            k = j - 1
            while k >= 0 and "/--" not in lines[k] and "/-!" not in lines[k] and "/-" not in lines[k]:
                k -= 1
            if k < 0 or "/-!" in lines[k]:
                break
            j = k
        else:
            break
    return j


def theorem_src(name: str, stmt: str) -> str:
    stmt = normalize(stmt.strip())
    sep = "" if stmt.startswith(("(", "{", "[", "⦃", ":")) else " "
    return f"theorem _root_.{name}{sep}{stmt} := by sorry\n"


def run_row(i: int, row: dict, repo: Path, project: Path, core: str, probes: dict, timeout: int) -> dict:
    rec = {"id": row["id"], "source": row["source"], "core": row["core"],
           "commit_subject": row.get("commit_subject", ""), "english": row.get("english", ""),
           "date": row.get("date", "")}
    f = head_file(row, repo, project)
    if not f.exists():
        rec["context"] = "file_missing"
        return rec
    lines = f.read_text(encoding="utf-8").splitlines(keepends=True)
    j = find_decl(lines, row["decl"])
    if j is None:
        rec["context"] = "decl_missing"
        return rec
    j = block_start(lines, j)
    rec["context"] = "ok"
    ins = ["\n"] + [theorem_src(f"mfb_{i}_{s}", row[f"stmt_{s}"]) + "\n" for s in ("old", "new")]
    cmds = [f"#leanaudit mfb_{i}_{s}" for s in ("old", "new")]
    ps = probes.get(row["id"], [])
    if ps:
        cmds += [leanaudit.probe_cmd(f"mfb_{i}_{s}", ps) for s in ("old", "new")]
    # `lake env lean` does not apply the package's leanOptions; all three repositories
    # turn auto-bound implicits off, and statements must elaborate the same way
    imp = max((k for k, l in enumerate(lines[:j]) if re.match(r"\s*(public\s+|meta\s+)*import\s", l)), default=-1)
    prelude = ["set_option autoImplicit false\nset_option relaxedAutoImplicit false\n"]
    # files under Lean's module system (`module` header) only accept elaborators that are
    # `meta`, compiled against `meta import`ed code
    is_module = any(l.strip() == "module" for l in lines[:max(imp, 0) + 1])
    if is_module:
        prelude = ["public meta import Lean\n"] + prelude
        core = "public meta section\n" + core + "\nend\n"
    body = lines[:imp + 1] + prelude + lines[imp + 1:j] + ins + lines[j:]
    src = "".join(body) + "\n\n" + core + "\n" + "\n".join(cmds) + "\n"
    out = project / ".leanaudit" / f"Ctx_{i}.lean"
    out.parent.mkdir(exist_ok=True)
    out.write_text(src, encoding="utf-8")
    t0 = time.monotonic()
    try:
        p = subprocess.run([leanaudit.lake(), "env", "lean", str(out.relative_to(project))], cwd=project,
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        stdout = p.stdout
    except subprocess.TimeoutExpired as e:
        stdout = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        rec["timeout"] = True
    rec["seconds"] = round(time.monotonic() - t0, 1)
    reports = {}
    for line in stdout.splitlines():
        if line.startswith("LEANAUDIT_JSON "):
            r = json.loads(line[len("LEANAUDIT_JSON "):])
            reports[r["theoremName"].split(".")[-1]] = r
    probe_out = {k.split(".")[-1]: v for k, v in leanaudit.parse_probe_output(stdout).items()}
    for s in ("old", "new"):
        r = reports.get(f"mfb_{i}_{s}")
        ok = bool(r and r.get("found") and "sorry" not in r.get("statement", ""))
        rec[f"elaborated_{s}"] = ok
        if not ok:
            # first error near our inserted lines, for diagnosis
            errs = [l for l in stdout.splitlines() if ": error" in l]
            rec[f"error_{s}"] = errs[0][:300] if errs else ""
            continue
        v = leanaudit.judge(r, {}, [], None, statements_only=True)
        rec[f"verdict_{s}"] = v.level
        rec[f"flags_{s}"] = flags(r)
        rec[f"reasons_{s}"] = v.reasons + v.review
        rec[f"statement_{s}"] = r.get("statement", "")
        rec[f"explicit_{s}"] = r.get("statementExplicit", "")
        rec[f"budget_exhausted_{s}"] = r.get("automationBudgetExhausted", False)
        if ps:
            rec[f"probe_{s}"] = leanaudit.probe_findings(ps, probe_out.get(f"mfb_{i}_{s}", []))
    try:
        out.unlink()
    except OSError:
        pass
    return rec


_IMPORT = re.compile(r"\s*(public\s+|meta\s+)*import\s")


def unclosed_scopes(lines: list[str]) -> list[str]:
    """`end` lines for the sections / namespaces a file leaves open at EOF (Lean allows
    that at the end of a file, but not inside the wrapper namespace a batch adds)."""
    stack: list[str] = []
    depth = 0
    for l in lines:
        start_depth = depth
        depth = max(0, depth + l.count("/-") - l.count("-/"))
        if start_depth > 0:
            continue
        s = l.split("--", 1)[0]
        if m := re.match(r"\s*(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+|public\s+|private\s+|meta\s+)*section\b[ \t]*(\S*)", s):
            stack.append(m.group(1))
        elif m := re.match(r"\s*namespace\s+(\S+)", s):
            stack.append(m.group(1))
        elif re.match(r"\s*mutual\b", s):
            stack.append("")
        elif re.match(r"\s*end\b", s) and stack:
            stack.pop()
    return [f"end {n}".rstrip() + "\n" for n in reversed(stack)]


def head_name(lines: list[str], j: int) -> str | None:
    """Full name (inside the batch wrapper) of the declaration at line `j`: the
    namespaces open there, then the name as written."""
    m = re.match(rf"^\s*(?:@\[[^\]]*\]\s*)*(?:protected\s+|noncomputable\s+)*{KEYWORDS}\s+([^\s:({{\[⦃]+)", lines[j])
    if not m or m.group(1).startswith("_root_."):
        return None
    stack: list[tuple[str, str]] = []
    depth = 0
    for l in lines[:j]:
        start_depth = depth
        depth = max(0, depth + l.count("/-") - l.count("-/"))
        if start_depth > 0:
            continue
        t = l.split("--", 1)[0]
        if re.match(r"\s*(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+|public\s+|private\s+|meta\s+)*section\b", t):
            stack.append(("section", ""))
        elif mm := re.match(r"\s*namespace\s+(\S+)", t):
            stack.append(("namespace", mm.group(1)))
        elif re.match(r"\s*mutual\b", t):
            stack.append(("mutual", ""))
        elif re.match(r"\s*end\b", t) and stack:
            stack.pop()
    return ".".join([n for k, n in stack if k == "namespace"] + [m.group(1)])


def prepare(i: int, row: dict, repo: Path, project: Path, probes: dict) -> tuple[dict, dict | None]:
    """The row's record, and (header lines, body lines, commands) or None if it has no context."""
    rec = {"id": row["id"], "source": row["source"], "core": row["core"],
           "commit_subject": row.get("commit_subject", ""), "english": row.get("english", ""),
           "date": row.get("date", "")}
    f = head_file(row, repo, project)
    if not f.exists():
        rec["context"] = "file_missing"
        return rec, None
    lines = f.read_text(encoding="utf-8").splitlines(keepends=True)
    j = find_decl(lines, row["decl"])
    if j is None:
        rec["context"] = "decl_missing"
        return rec, None
    head = head_name(lines, j)
    j = block_start(lines, j)
    rec["context"] = "ok"
    ins = ["\n"] + [theorem_src(f"mfb_{i}_{s}", row[f"stmt_{s}"]) + "\n" for s in ("old", "new")]
    imp = max((k for k, l in enumerate(lines[:j]) if _IMPORT.match(l)), default=-1)
    body = lines[imp + 1:j] + ins + lines[j:]
    return rec, {"module": any(l.strip() == "module" for l in lines[:imp + 1]),
                 "imports": [l.strip() + "\n" for l in lines[:imp + 1] if _IMPORT.match(l)],
                 "body": body + ["\n"] + unclosed_scopes(body),
                 # the repository's current version of the declaration, as a third version
                 "head": f"MfbRow{i}.{head}" if head else None}


def run_batch(batch: list[tuple[int, dict]], repo: Path, project: Path, core: str, probes: dict,
              timeout: int, tag: str) -> list[dict]:
    """Several rows in one Lean process, so the (slow) Mathlib import is paid once.
    Each row's file body sits in its own `namespace MfbRow<i>`, so declarations with the
    same name in different files (or two commits of one file) don't clash. Global
    instances and non-scoped notation of one file can still leak into later rows."""
    recs, parts = [], []
    for i, row in batch:
        rec, p = prepare(i, row, repo, project, probes)
        recs.append(rec)
        parts.append((i, p))
    live = [(i, p) for i, p in parts if p]
    if not live:
        return recs
    is_module = any(p["module"] for _, p in live)
    imports = list(dict.fromkeys(l for _, p in live for l in p["imports"]))
    src = (["module\n"] if is_module else []) + imports + (["public meta import Lean\n"] if is_module else [])
    src += ["set_option autoImplicit false\nset_option relaxedAutoImplicit false\n"]
    spans = {}
    for i, p in live:
        first = len("".join(src).splitlines()) + 1
        src += [f"\nnamespace MfbRow{i}\n"] + p["body"] + [f"\nend MfbRow{i}\n"]
        spans[i] = (first, len("".join(src).splitlines()))
    core = ("public meta section\n" + core + "\nend\n") if is_module else core
    names = {i: {"old": f"mfb_{i}_old", "new": f"mfb_{i}_new", "head": p["head"]} for i, p in live}
    audit = [n for v in names.values() for n in v.values() if n]
    cmds = ["#leanaudit_many " + " ".join(audit)]
    cmds += [f"#leanaudit_same mfb_{i}_new {v['head']}" for i, v in names.items() if v["head"]]
    pitems = [(n, probes[row["id"]]) for (i, row) in batch if i in names and probes.get(row["id"])
              for n in names[i].values() if n]
    if pitems:
        cmds.append(leanaudit.probes_cmd(pitems))
    text = "".join(src) + "\n\n" + core + "\n" + "\n".join(cmds) + "\n"
    out = project / ".leanaudit" / f"Ctx_{tag}.lean"
    out.parent.mkdir(exist_ok=True)
    out.write_text(text, encoding="utf-8")
    t0 = time.monotonic()
    timed_out = False
    try:
        p = subprocess.run([leanaudit.lake(), "env", "lean", str(out.relative_to(project))], cwd=project,
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=timeout)
        stdout = p.stdout
    except subprocess.TimeoutExpired as e:
        stdout = e.stdout.decode("utf-8", "replace") if isinstance(e.stdout, bytes) else (e.stdout or "")
        timed_out = True
    secs = round((time.monotonic() - t0) / len(live), 1)
    batch_secs = round(time.monotonic() - t0, 1)
    reports, same = {}, {}
    for line in stdout.splitlines():
        if line.startswith("LEANAUDIT_JSON "):
            r = json.loads(line[len("LEANAUDIT_JSON "):])
            reports[r["theoremName"]] = r
        elif line.startswith("LEANAUDIT_SAME "):
            d = json.loads(line[len("LEANAUDIT_SAME "):])
            same[d["b"]] = d["same"]
    probe_out = leanaudit.parse_probe_output(stdout)
    errors: dict[int, list[str]] = {}
    other = []
    for line in stdout.splitlines():
        m = re.match(r".*?Ctx_[^:]*\.lean:(\d+):\d+: error", line)
        if m:
            ln = int(m.group(1))
            k = next((i for i, (a, b) in spans.items() if a <= ln <= b), None)
            (errors.setdefault(k, []) if k is not None else other).append(line[:300])
    for (i, row), rec in zip(batch, recs):
        if rec.get("context") != "ok":
            continue
        rec["seconds"] = secs
        rec["batch"] = tag
        rec["batch_seconds"] = batch_secs
        rec["batch_rows"] = len(live)
        if timed_out:
            rec["timeout"] = True
        ps = probes.get(row["id"], [])
        head = names[i]["head"]
        rec["head_name"] = head
        rec["head_same_as_new"] = same.get(head) if head else None
        for s in ("old", "new", "head"):
            n = names[i][s]
            r = reports.get(n) if n else None
            ok = bool(r and r.get("found") and "sorry" not in r.get("statement", ""))
            rec[f"elaborated_{s}"] = ok
            if s == "head" and r:
                rec["head_proof_status"] = ("sorry" if r.get("usesSorry") else
                                            "nonstandard axioms" if r.get("nonstandardAxioms") else "proved")
            if s == "head" and not ok:
                rec["error_head"] = (r or {}).get("error") or ("not found" if head else "name not determined")
                continue
            if not ok:
                errs = errors.get(i, []) + other
                rec[f"error_{s}"] = errs[0] if errs else ""
                continue
            v = leanaudit.judge(r, {}, [], None, statements_only=True)
            rec[f"verdict_{s}"] = v.level
            rec[f"flags_{s}"] = flags(r)
            rec[f"reasons_{s}"] = v.reasons + v.review
            rec[f"statement_{s}"] = r.get("statement", "")
            rec[f"explicit_{s}"] = r.get("statementExplicit", "")
            rec[f"budget_exhausted_{s}"] = r.get("automationBudgetExhausted", False)
            rec[f"timings_{s}"] = {t["phase"]: t["ms"] for t in r.get("timings", [])}
            rec[f"errors_in_context_{s}"] = len(errors.get(i, []))
            if ps:
                rec[f"probe_{s}"] = leanaudit.probe_findings(ps, probe_out.get(r["theoremName"], []))
    if not os.environ.get("MFB_KEEP"):
        try:
            out.unlink()
        except OSError:
            pass
    return recs


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("data", type=Path)
    ap.add_argument("--source", required=True)
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--project", type=Path, required=True, help="Lake root (PutnamBench: REPO/lean4)")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--probes", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=3600)
    ap.add_argument("--batch", type=int, default=20,
                    help="rows per Lean process (importing Mathlib can take minutes on a slow disk)")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--resume", action="store_true", help="keep rows already in --out, run only the rest")
    a = ap.parse_args()
    rows = [json.loads(l) for l in a.data.read_text(encoding="utf-8").splitlines() if l.strip()]
    sel = select(rows, a.source)
    if a.limit:
        sel = sel[: a.limit]
    done = []
    if a.resume and a.out.exists():
        done = [l for l in a.out.read_text(encoding="utf-8").splitlines() if l.strip()]
        ids = {json.loads(l)["id"] for l in done}
        sel = [ir for ir in sel if ir[1]["id"] not in ids]
    probes = {}
    if a.probes and a.probes.exists():
        probes = {p["id"]: p["probes"] for p in map(json.loads, a.probes.read_text(encoding="utf-8").splitlines())
                  if p.get("probes")}
    core = leanaudit.core_source(leanaudit.DEFAULT_TRUSTED, HEARTBEATS)
    repo, project = a.repo.resolve(), a.project.resolve()
    print(f"{a.source}: {len(sel)} rows, {a.jobs} in parallel, batches of {a.batch}", file=sys.stderr)
    t0 = time.monotonic()
    n = 0
    with ThreadPoolExecutor(max_workers=a.jobs) as ex, a.out.open("w", encoding="utf-8") as fh:
        for l in done:
            fh.write(l + "\n")
        if a.batch <= 1:
            results = ([rec] for rec in ex.map(
                lambda ir: run_row(ir[0], ir[1], repo, project, core, probes, a.timeout), sel))
        else:
            sel.sort(key=lambda ir: (str(head_file(ir[1], repo, project)), ir[0]))
            batches = [sel[k:k + a.batch] for k in range(0, len(sel), a.batch)]
            results = ex.map(lambda kb: run_batch(kb[1], repo, project, core, probes, a.timeout, f"b{kb[0]}"),
                             enumerate(batches))
        for recs in results:
            for rec in recs:
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
            fh.flush()
            n += len(recs)
            print(f"  {n}/{len(sel)} rows, {time.monotonic() - t0:.0f}s", file=sys.stderr)
    print(f"wrote {a.out}", file=sys.stderr)


if __name__ == "__main__":
    main()
