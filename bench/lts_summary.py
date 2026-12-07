#!/usr/bin/env python3
"""Summarize a lts_heldout.py results file: flag rates per review label, with 95% Wilson intervals."""
import collections
import json
import math
import sys


def wilson(k, n, z=1.96):
    if n == 0:
        return 0.0, 0.0
    p = k / n
    d = 1 + z * z / n
    c = p + z * z / (2 * n)
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n))
    return (c - h) / d, (c + h) / d


def main(path):
    rs = {}
    for l in open(path, encoding="utf-8"):
        r = json.loads(l)
        rs[r["id"]] = r          # a rerun replaces an earlier row
    rs = list(rs.values())
    bad = ("FAIL", "MISLEADING")
    print("statements:", len(rs))
    for lab in ("flagged", "confirmed"):
        s = [r for r in rs if r["label"] == lab]
        e = [r for r in s if r["elaborated"]]
        k = sum(r["level"] in bad for r in e)
        lo, hi = wilson(k, len(e))
        print(f"{lab}: {len(s)} statements, {len(e)} elaborated, FAIL/MISLEADING {k} = {k / len(e):.2%} "
              f"(95% CI {lo:.2%}-{hi:.2%}); levels {dict(collections.Counter(r['level'] for r in e))}")
        print("   flags among FAIL/MISLEADING:",
              dict(collections.Counter(f for r in e if r["level"] in bad for f in r["flags"]).most_common()))
        print("   by direction (caught, total):",
              {d: (sum(r["direction"] == d and r["level"] in bad for r in e), sum(r["direction"] == d for r in e))
               for d in ("proof", "disproof", "unknown")})
    for r in rs:
        if r["label"] == "confirmed" and r["level"] in bad:
            print("CONFIRMED BUT FLAGGED:", r["id"], r["level"], r["flags"], [x[:200] for x in r["reasons"][:2]])
    print("budget exhausted:", dict(collections.Counter(bool(r.get("report", {}).get("automationBudgetExhausted"))
                                                          for r in rs if r.get("report"))))
    print("statements with default-argument binders:",
          sum(bool(r.get("report", {}).get("defaultArguments")) for r in rs))


if __name__ == "__main__":
    main(sys.argv[1])
