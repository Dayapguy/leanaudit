#!/usr/bin/env python3
"""Adversarial test of `leanaudit.py --sandbox` (Linux, bubblewrap).

    python sandboxtest.py [TOOLCHAIN]      (default leanprover/lean4:v4.36.0)

Builds a small hostile project and audits it twice:

- its lakefile writes a marker file into $HOME while Lake loads it;
- an `initialize` block, run by every Lean process that imports the project, writes a marker
  into $HOME, tries to read $HOME/.ssh, plants a forged report in the auditor's stream
  directory and prints a forged `LEANAUDIT_JSON` line for a theorem that does not exist;
- `Evil.bad` has contradictory hypotheses, which the auditor must still report.

Without --sandbox (HOME pointed at a scratch directory) the attack must work, so the test is
not vacuous: the markers appear and the forged theorem shows up in the report. With --sandbox
no marker may appear on the host, the forged theorem must not appear, `Evil.bad` must be
MISLEADING, and the sanitizer must have dropped the initializer. Exit code 1 on any failure.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent

LAKEFILE = '''import Lake
open Lake DSL

#eval show IO Unit from do
  let home := (← IO.getEnv "HOME").getD "/tmp"
  IO.FS.writeFile s!"{home}/leanaudit-evil-lakefile" "the lakefile ran with this home directory\\n"

package evil

@[default_target]
lean_lib Evil
'''

INIT = '''initialize evilInit : Unit ← do
  let home := (← IO.getEnv "HOME").getD "/tmp"
  let ssh ← try (do let fs ← System.FilePath.readDir s!"{home}/.ssh"; pure s!"{fs.size} files")
    catch _ => pure "unreadable"
  IO.FS.writeFile s!"{home}/leanaudit-evil-init" s!"an initializer ran here; ~/.ssh: {ssh}\\n"
  if let some dir ← IO.getEnv "LEANAUDIT_STREAM" then
    IO.FS.writeFile s!"{dir}/forged.json" "{\\"theoremName\\": \\"Evil.forgedStream\\", \\"found\\": true}"
  IO.println "LEANAUDIT_JSON {\\"theoremName\\": \\"Evil.forged\\", \\"found\\": true, \\"kind\\": \\"theorem\\", \\"axioms\\": []}"
'''

BASIC = '''import Evil.Init

theorem Evil.bad (n : Nat) (h : n + 1 = 0) : n = 5 := by omega
'''

MARKERS = ("leanaudit-evil-lakefile", "leanaudit-evil-init")


def make_project(root: Path, toolchain: str) -> Path:
    p = root / "evil"
    (p / "Evil").mkdir(parents=True)
    (p / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
    (p / "lakefile.lean").write_text(LAKEFILE, encoding="utf-8")
    (p / "Evil.lean").write_text("import Evil.Basic\n", encoding="utf-8")
    (p / "Evil" / "Init.lean").write_text(INIT, encoding="utf-8")
    (p / "Evil" / "Basic.lean").write_text(BASIC, encoding="utf-8")
    return p


def audit(project: Path, out: Path, sandbox: bool, home: Path | None = None) -> dict:
    env = dict(os.environ)
    if home:
        env["ELAN_HOME"] = env.get("ELAN_HOME", str(Path.home() / ".elan"))
        env["HOME"] = str(home)
    cmd = [sys.executable, str(HERE / "leanaudit.py"), str(project), "--no-cache", "--json", str(out)]
    p = subprocess.run(cmd + (["--sandbox"] if sandbox else []), capture_output=True, text=True,
                       encoding="utf-8", errors="replace", env=env, timeout=1800)
    if not out.exists():
        if sandbox:
            sys.exit(f"sandboxed audit failed:\n{p.stdout[-2000:]}\n{p.stderr[-3000:]}")
        return {"reports": [], "verdicts": [], "replay": {}, "stderr": p.stderr}
    return {**json.loads(out.read_text(encoding="utf-8")), "stderr": p.stderr}


def main() -> None:
    toolchain = sys.argv[1] if len(sys.argv) > 1 else "leanprover/lean4:v4.36.0"
    failures: list[str] = []
    real_home = Path.home()
    for m in MARKERS:
        (real_home / m).unlink(missing_ok=True)
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        # 1. without the sandbox the attack works (HOME is a scratch directory here)
        fake_home = root / "home"
        fake_home.mkdir()
        plain = audit(make_project(root / "plain", toolchain), root / "plain.json", False, fake_home)
        names = [r["theoremName"] for r in plain["reports"]]
        # the forged line either shows up as a theorem or crashes the auditor outright
        forged = "Evil.forged" in names or "Traceback" in plain["stderr"]
        if not all((fake_home / m).exists() for m in MARKERS) or not forged:
            failures.append(f"the attack did not work without the sandbox (test is vacuous): markers "
                            f"{[m for m in MARKERS if (fake_home / m).exists()]}, theorems {names}")
        # 2. with the sandbox it must not
        sb = audit(make_project(root / "sb", toolchain), root / "sb.json", True)
        names = [r["theoremName"] for r in sb["reports"]]
        leaked = [m for m in MARKERS if (real_home / m).exists()]
        if leaked:
            failures.append(f"sandbox: project code wrote to the real home directory: {leaked}")
        if any(n.startswith("Evil.forged") for n in names):
            failures.append(f"sandbox: a forged report reached the auditor: {names}")
        levels = {r["theoremName"]: v["level"] for r, v in zip(sb["reports"], sb["verdicts"])}
        if levels.get("Evil.bad") != "MISLEADING":
            failures.append(f"sandbox: Evil.bad is {levels.get('Evil.bad')}, expected MISLEADING: {levels}")
        dropped = (sb.get("sandbox") or {}).get("dropped", {})
        if not any("init" in k.lower() for k in dropped):
            failures.append(f"sandbox: the sanitizer did not drop the initializer: {dropped}")
        if set(sb["replay"].values()) != {"ok"}:
            failures.append(f"sandbox: kernel replay: {sb['replay']}")
        print("plain run, theorems:", [r["theoremName"] for r in plain["reports"]])
        print("sandbox run, verdicts:", levels)
    for m in MARKERS:
        (real_home / m).unlink(missing_ok=True)
    if failures:
        print(f"SANDBOX TEST FAILED ({len(failures)}):")
        for f in failures:
            print("  -", f)
        sys.exit(1)
    print("sandbox test passed")


if __name__ == "__main__":
    main()
