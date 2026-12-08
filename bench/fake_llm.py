#!/usr/bin/env python3
"""Stand-in for a model command, to time leanaudit's pipeline without model calls.

    python leanaudit.py PROJECT --llm-cmd "python bench/fake_llm.py 6" --probe

Reads the prompt on stdin, sleeps the given number of seconds (a typical `claude -p`
call takes 5-15 s) and gives a fixed, well-formed answer: MATCH for comparisons,
no test points for probes, a placeholder for blind readings.
"""
import sys
import time

prompt = sys.stdin.read()
time.sleep(float(sys.argv[1]) if len(sys.argv) > 1 else 6)
if "Choose up to 5 test points" in prompt:
    print("[]")
elif "English claim" in prompt or "claim" in prompt.lower()[:400]:
    print("MATCH\n(fake model: no comparison was made)")
else:
    print("(fake model reading)")
