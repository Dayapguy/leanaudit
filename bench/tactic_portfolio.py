"""Mine a tactic portfolio from tagged traces (strategy scheduling, as in E or Vampire).

Run audits with `LEANAUDIT_TRACE=<file>`: every automation attempt is logged as
`LEANAUDIT_TAC <ms> <heartbeats> <closed?> <check> <goal hash> <tactic>`, and in trace mode
each battery tries every tactic, so the trace says which goals each tactic closes.

For each check this prints, per tactic, the attempts, closes, goals no other tactic
closes, time, and the largest heartbeat count of a successful attempt. It then picks an
ordered portfolio greedily (most newly closed goals per second first), keeping every goal
some tactic closed, and estimates the time of the old and new orders.

    python bench/tactic_portfolio.py trace1.txt [trace2.txt ...] [--csv out.csv]
"""
import argparse
import collections
import csv
import re


def norm(tac: str) -> str:
    t = re.sub(r"\s+", " ", tac).strip()
    t = re.sub(r"\( ", "(", t)
    t = re.sub(r" \)", ")", t)
    t = re.sub(r" ;", ";", t)
    return re.sub(r"(unfold|\[) [^\s\]]+", r"\1 D", t)   # project definition names


def load(paths):
    # (check, goal) -> tactic -> list of (ms, hb, ok); the tactic order seen first per check
    goals = collections.defaultdict(lambda: collections.defaultdict(list))
    order = collections.defaultdict(list)
    for path in paths:
        for line in open(path, encoding="utf-8"):
            p = line.rstrip("\n").split(" ", 6)
            if len(p) < 7 or p[0] != "LEANAUDIT_TAC":
                continue
            _, ms, hb, ok, check, goal, tac = p
            tac = norm(tac)
            goals[(check, goal)][tac].append((int(ms), int(hb), ok == "true"))
            if tac not in order[check]:
                order[check].append(tac)
    return goals, order


def cost(goal_tacs, seq):
    """Time to run `seq` on one goal until the first success (mean of the observed attempts)."""
    total = 0.0
    for t in seq:
        runs = goal_tacs.get(t)
        if not runs:
            continue
        total += sum(r[0] for r in runs) / len(runs)
        if any(r[2] for r in runs):
            break
    return total


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("traces", nargs="+")
    ap.add_argument("--csv")
    a = ap.parse_args()
    goals, order = load(a.traces)
    rows = []
    for check in sorted(order):
        gs = {g: t for (c, g), t in goals.items() if c == check}
        closers = {g: {tac for tac, runs in t.items() if any(r[2] for r in runs)} for g, t in gs.items()}
        closed = {g for g, s in closers.items() if s}
        print(f"\n== {check}: {len(gs)} goals, {len(closed)} closed by some tactic")
        stats = {}
        for tac in order[check]:
            runs = [r for t in gs.values() for r in t.get(tac, [])]
            wins = [r for r in runs if r[2]]
            mine = sum(1 for g in closed if closers[g] == {tac})
            stats[tac] = dict(attempts=len(runs), closes=sum(1 for g in closed if tac in closers[g]), unique=mine,
                              ms=sum(r[0] for r in runs), max_win_hb=max((r[1] for r in wins), default=0),
                              max_win_ms=max((r[0] for r in wins), default=0))
            s = stats[tac]
            print(f"  {s['attempts']:6d} tries {s['closes']:5d} closed {s['unique']:4d} only-this "
                  f"{s['ms'] / 1000:8.1f}s  max win {s['max_win_hb'] / 1000:8.0f}k hb {s['max_win_ms']:6d}ms  {tac}")
            rows.append(dict(check=check, tactic=tac, **s))
        # greedy cover: most newly closed goals per second of total time
        left, port = set(closed), []
        while left:
            best = max((t for t in order[check] if t not in port),
                       key=lambda t: sum(1 for g in left if t in closers[g]) / (stats[t]["ms"] + 1))
            gain = {g for g in left if best in closers[g]}
            if not gain:
                break
            port.append(best)
            left -= gain
        old = sum(cost(t, order[check]) for t in gs.values())
        new = sum(cost(t, port) for t in gs.values())
        print(f"  portfolio ({len(port)} of {len(order[check])} tactics): {port}")
        print(f"  estimated time {old / 1000:.1f}s -> {new / 1000:.1f}s")
    if a.csv:
        with open(a.csv, "w", newline="", encoding="utf-8") as fh:
            w = csv.DictWriter(fh, fieldnames=list(rows[0]))
            w.writeheader()
            w.writerows(rows)


if __name__ == "__main__":
    main()
