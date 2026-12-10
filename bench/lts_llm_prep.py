#!/usr/bin/env python3
"""Build the item list for the large held-out run of the LLM layer (`lts_llm_run.py`).

Samples Left to Solve statements per label from two sources, excluding ids already used by
`lts_llm.py`, and attaches the English the reviewers checked against:

- OEIS (`oeis-a…`): the OEIS entry itself (name plus the lines stating the conjecture),
  as in `lts_llm.py`, never the formalizer's docstring;
- MathOverflow (`mo-…`): the question's title and text from Left to Solve's MathOverflow
  dump (`data/extra3.json.gz`).

    python bench/lts_llm_prep.py --oma OMA_CLONE --heldout lts_heldout.jsonl --exclude lts_llm.jsonl \
        --out items.jsonl [--per-cell 250] [--seed 7]

Each output line: id, label, source, english, body (the statement file without imports or
comments), elaborated (`main` as elaborated by Lean in the held-out run).
"""
from __future__ import annotations

import argparse
import gzip
import json
import random
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
from lts_heldout import statement_body  # noqa: E402
from lts_llm import oeis_english  # noqa: E402


def clean_body(src: str) -> str:
    body, _ = statement_body(src)
    body = re.sub(r"/-!.*?-/", "", body, flags=re.S)       # the formalizer's description is not evidence
    body = re.sub(r"/--.*?-/", "", body, flags=re.S)
    body = re.sub(r"(?m)^\s*--.*$", "", body)
    return re.sub(r"\n{3,}", "\n\n", body).strip()


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--oma", type=Path, required=True)
    ap.add_argument("--heldout", type=Path, required=True)
    ap.add_argument("--exclude", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--cache", type=Path, default=Path("oeis_cache"))
    ap.add_argument("--per-cell", type=int, default=250)
    ap.add_argument("--seed", type=int, default=7)
    a = ap.parse_args()
    a.cache.mkdir(exist_ok=True)
    rows = {r["id"]: r for r in map(json.loads, a.heldout.read_text(encoding="utf-8").splitlines())}
    skip = set()
    if a.exclude:
        skip = {json.loads(l)["id"] for l in a.exclude.read_text(encoding="utf-8").splitlines() if l.strip()}
    mo = {}
    for r in json.load(gzip.open(a.oma / "data" / "extra3.json.gz", "rt", encoding="utf-8"))["rows"]:
        mo[f"mo-{r[0]}"] = f"MathOverflow question {r[0]}: {r[1]}\n\n{r[9]}"
    rng = random.Random(a.seed)
    out = []
    for source, prefix in (("oeis", "oeis-a"), ("mo", "mo-")):
        for lab in ("flagged", "confirmed"):
            pool = sorted(i for i, r in rows.items() if r["label"] == lab and r.get("elaborated")
                          and i.startswith(prefix) and i not in skip
                          and (a.oma / "statements" / f"{i}.lean").exists())
            rng.shuffle(pool)
            picked = 0
            for i in pool:
                if picked == a.per_cell:
                    break
                eng = (oeis_english("A" + i[len(prefix):], a.cache) if source == "oeis" else mo.get(i, ""))
                if not eng:
                    continue
                body = clean_body((a.oma / "statements" / f"{i}.lean").read_text(encoding="utf-8"))
                out.append({"id": i, "label": lab, "source": source, "english": eng, "body": body,
                            "elaborated": rows[i].get("statement", "")})
                picked += 1
            print(f"{source} {lab}: {picked} of {len(pool)}", file=sys.stderr)
    with open(a.out, "w", encoding="utf-8") as fh:
        fh.writelines(json.dumps(x, ensure_ascii=False) + "\n" for x in out)


if __name__ == "__main__":
    main()
