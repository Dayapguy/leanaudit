#!/usr/bin/env python3
"""Audit a project and compare each theorem's verdict with its committed report.

    python ci/check_verdicts.py PROJECT [REPORT] [--save DIR]
                                    (default REPORT: PROJECT/leanaudit-report.md)

The committed report is the expected result: its summary table gives one verdict per theorem.
The script runs `leanaudit.py PROJECT --no-cache` into a scratch directory (the committed report
is not overwritten), then lists every theorem whose verdict changed, appeared or disappeared.
Exit code 1 if any did. After an intended change, regenerate the report and commit it
(`--save DIR` keeps the new report as DIR/PROJECT-report.md; CI uploads it).
"""
from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
ROW = re.compile(r"^\| `([^`]+)` \| \S+ (FAIL|MISLEADING|REVIEW|PASS) \|")


def expected(report: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in report.read_text(encoding="utf-8").splitlines():
        m = ROW.match(line)
        if m:
            out.setdefault(m.group(1), m.group(2))
    return out


def main() -> None:
    args = sys.argv[1:]
    save = None
    if "--save" in args:
        i = args.index("--save")
        save = Path(args[i + 1])
        del args[i:i + 2]
    if not args:
        sys.exit(__doc__)
    project = Path(args[0]).resolve()
    report = Path(args[1]) if len(args) > 1 else project / "leanaudit-report.md"
    want = expected(report)
    if not want:
        sys.exit(f"no verdicts found in {report}")
    with tempfile.TemporaryDirectory() as d:
        js, md = Path(d) / "run.json", Path(d) / "run.md"
        p = subprocess.run([sys.executable, str(HERE / "leanaudit.py"), str(project), "--no-cache",
                            "--json", str(js), "--out", str(md)], capture_output=True, text=True,
                           encoding="utf-8", errors="replace")
        if not js.exists():
            sys.exit(f"leanaudit produced no results (exit {p.returncode}):\n{p.stderr[-3000:]}")
        if save:
            save.mkdir(parents=True, exist_ok=True)
            (save / f"{project.name}-report.md").write_text(md.read_text(encoding="utf-8"), encoding="utf-8")
        run = json.loads(js.read_text(encoding="utf-8"))
        got = {r["theoremName"]: v["level"] for r, v in zip(run["reports"], run["verdicts"])}
        diffs = [f"{n}: expected {want.get(n, '(absent)')}, got {got.get(n, '(absent)')}"
                 for n in sorted(set(want) | set(got)) if want.get(n) != got.get(n)]
        if diffs:
            print(f"{project.name}: {len(diffs)} verdict(s) differ from {report.name}:")
            for x in diffs:
                print("  - " + x)
            print("\nNew report:\n" + md.read_text(encoding="utf-8")[:6000])
            sys.exit(1)
    print(f"{project.name}: all {len(want)} verdicts match {report.name}")


if __name__ == "__main__":
    main()
