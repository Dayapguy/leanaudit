"""Compare two runs of the same benchmark (e.g. before and after a speed change).

Prints every statement whose verdict or flags differ, and the verdict counts of each run.
Accepts `leanaudit.py --json` outputs, `mfb_run.py` outputs and `lts_heldout.py` outputs.

    python bench/compare_runs.py old.jsonl new.jsonl
"""
import collections
import json
import sys


def load(path):
    txt = open(path, encoding="utf-8").read()
    out = {}
    try:
        d = json.loads(txt)   # one JSON document: `leanaudit.py --json`
    except json.JSONDecodeError:
        d = None
    if isinstance(d, dict) and "verdicts" in d:
        for r, v in zip(d["reports"], d["verdicts"]):
            out[r["theoremName"]] = (v["level"], tuple(sorted(set(v["reasons"]))), len(v["review"]))
        return out
    for line in txt.splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if "verdict_old" in r:   # mfb_run: one row per pair
            for side in ("old", "new"):
                out[f"{r['id']}:{side}"] = (r.get(f"verdict_{side}"), tuple(sorted(r.get(f"flags_{side}") or [])), None)
        else:                    # lts_heldout
            out[r["id"]] = (r.get("level"), tuple(sorted(r.get("flags") or [])), None)
    return out


def main():
    a, b = load(sys.argv[1]), load(sys.argv[2])
    for k in sorted(set(a) | set(b)):
        if a.get(k, (None,))[:2] != b.get(k, (None,))[:2]:
            print(f"{k}: {a.get(k)} -> {b.get(k)}")
    for name, run in (("old", a), ("new", b)):
        print(name, dict(collections.Counter(v[0] for v in run.values())))


if __name__ == "__main__":
    main()
