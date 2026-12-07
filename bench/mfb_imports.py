#!/usr/bin/env python3
"""Print the repository modules that the selected rows' files import (to `lake build` them).

    python bench/mfb_imports.py bench/data/mfb.jsonl --source formal-conjectures --repo R --project P --prefix FormalConjectures
"""
import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from mfb_context import head_file, select  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("data", type=Path)
ap.add_argument("--source", required=True)
ap.add_argument("--repo", type=Path, required=True)
ap.add_argument("--project", type=Path, required=True)
ap.add_argument("--prefix", required=True)
a = ap.parse_args()
rows = [json.loads(l) for l in a.data.read_text(encoding="utf-8").splitlines() if l.strip()]
mods = set()
for _, r in select(rows, a.source):
    f = head_file(r, a.repo, a.project)
    if f.exists():
        for l in f.read_text(encoding="utf-8").splitlines():
            m = re.match(r"\s*(?:public\s+|meta\s+)*import\s+(?:all\s+)?(\S+)", l)
            if m and m.group(1).split(".")[0] == a.prefix:
                mods.add(m.group(1))
print(" ".join(sorted(mods)))
