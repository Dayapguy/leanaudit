#!/usr/bin/env python3
"""leanaudit self-test: every check must fire on a known positive and stay quiet
on honest controls.

    python selftest.py PROJECT          # runs inside PROJECT's Lean toolchain

Run it before any benchmark or audit you rely on. A check that silently stops
working (as a heartbeat-accounting bug once did) shows up here as a failure.
The examples use only Lean core, so this works in any Lake project; with
Mathlib imported, the Mathlib tactics in the batteries take part too.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import leanaudit  # noqa: E402

CASES = r"""
namespace SelfTest

theorem c_sorry : 1 = 2 := sorry

axiom bogus : False
theorem c_axiom : 1 = 2 := bogus.elim

theorem c_native : 2 ^ 10 = 1024 := by native_decide

theorem c_vacuous (n : Nat) (h : n + 1 = 0) : n = 5 := by omega

theorem c_empty (x : Fin 0) : x.val = 7 := x.elim0

theorem c_refuted (n : Nat) (h : n = 3) : n = 4 := sorry

theorem c_witness (n : Nat) (h : n ≤ 3) : n * n * n ≠ 8 := sorry

theorem c_trivial : 2 + 2 = 4 := rfl

theorem c_smuggled (n : Nat) (h : n + 0 = 5 ∧ 0 < n) : n + 0 = 5 := h.1

theorem c_restated (P Q : Prop) (hp : P) (hq : Q) : P := hp

theorem c_unused (n m : Nat) (h : n = 1) : n + 0 = 1 := by omega
-- the same name rebound at another type: a coercion-style trick, must stay "unused"
theorem c_unused_retyped : ∀ (x : Int) (x : Nat), x + 0 = x := fun _ x => by omega
-- the same name rebound at the same type (`∀ᵉ (k : ℤ) (k ≠ 1)`): harmless, only "shadowed"
theorem c_shadowed : ∀ (k : Int) (k : Int), k ≠ 1 → k * 1 = k := fun _ k _ => by omega

theorem c_tautology (n : Nat) : n * 7 = n * 7 := rfl

-- looks like a definition of `S`, but the theorem is about every `S`
-- false only at values the small-instance search never reaches (n = 60…): needs random testing
theorem r_random (n : Nat) (h : 40 < n) : n < 60 := sorry
-- a test value Lean cannot evaluate: Plausible aborts the process (`Nat.pow exponent is too big`)
theorem r_panic (n : Nat) : 0 < 2 ^ (2 ^ (n + 64)) := sorry
theorem c_default (S : Nat → Nat := fun n => n + 1) : S 0 = 1 := sorry
theorem c_singleton (x : Fin 1) : x.val = 0 := by omega

def IsGood (_ : Nat) : Prop := True
theorem c_always_true (n : Nat) : IsGood n := trivial
-- looks like a function of `n`, but is constant
def Scaled (_ : Nat) : Nat := 0
theorem c_ignored (n : Nat) : Scaled n = 0 := rfl

def IsBad (n : Nat) : Prop := n + 1 = 0
theorem c_always_false (n : Nat) (h : IsBad n) : n = 7 := by simp [IsBad] at h

section
local instance sneaky : Add Nat := ⟨Nat.mul⟩
theorem c_override : (2 : Nat) + 3 = 6 := by decide
end

-- a library class at a library type the library has no instance for: worth a look, not an override
instance strMul : Mul String := ⟨fun a b => a ++ b⟩
theorem c_supplied (s : String) : s * "" = s * "" := rfl

theorem c_nat_sub (a b : Nat) (h : a + b = 7) : a - b < 8 := by omega
-- guarded: `b ≤ a` is a hypothesis, so the truncation cannot happen
theorem c_sub_guarded (a b : Nat) (h : b ≤ a) : a - b + b = a := by omega
-- guarded by the `if` condition
theorem c_sub_ite (n : Nat) : (if 0 < n then n - 1 else 0) < n + 1 := by split <;> omega
theorem c_nat_div (a : Nat) (h : a = 4) : a / 3 = 1 := by subst h; decide
theorem c_modulo (a b : Nat) (h : a = 5) : a % b ≤ 5 := by subst h; exact Nat.mod_le _ _
theorem c_div_zero (a : Nat) (h : a = 4) : a / 0 = 0 := by simp
theorem c_fin_wrap : (5 : Fin 3) = 2 := by decide
theorem c_cast_trunc (a b : Nat) (h : a ≤ b) : ((a - b : Nat) : Int) = 0 := by omega
theorem c_junk (xs : List Nat) (h : xs = []) : xs.headD 7 = 7 := by subst h; rfl

theorem c_probe (n : Nat) (h : n ≤ 3) : n * n ≠ 4 := sorry
theorem c_eq_a (n : Nat) : n + 0 = n := by omega
theorem c_eq_b (n : Nat) : n = n + 0 := by omega

-- structure-aware equivalence
theorem sae_a (x y : Nat) (h : 0 < x) : 0 < x + y := by omega
theorem sae_b (a b : Nat) (hb : 0 < b) : 0 < a + b := by omega      -- = sae_a with a ↦ y, b ↦ x
theorem sae_c (x y : Nat) (h : 0 < x) : 0 < x + y + 1 := by omega  -- other conclusion
theorem sae_d (x : Int) (h : 0 < x) : 0 < x + 1 := by omega         -- other variables
theorem sae_t1 : (2 : Nat) + 2 = 4 := rfl
theorem sae_t2 : (3 : Nat) * 3 = 9 := rfl    -- true too, but a different statement
theorem sae_t3 : 4 = (2 : Nat) + 2 := rfl    -- sae_t1 read right to left

-- mutation testing
theorem mut_base (n : Nat) (h : 2 ≤ n) : n < n * n := sorry

-- honest controls
theorem ok_comm (a b : Nat) (h : a ≤ b) : a + (b - a) = b := by omega
theorem ok_lt (n : Nat) (h : 2 ≤ n) : n < 2 * n := by omega
-- a negative statement: `¬False` holds trivially, so it must not count as a refutation
theorem ok_neg (n : Nat) (h : n + 1 = 0) : False := by omega

-- reading aids: a predicate's small values, and the witnesses a proof gives
def IsP (p : Nat) : Prop := ∀ d, 1 < d → d < p → ¬ d ∣ p
theorem c_values : ∃ p, 5 < p ∧ IsP p := sorry
def isPB (p : Nat) : Bool := p ≥ 2 && (List.range p).all (fun d => d < 2 || p % d != 0)
theorem c_values_bool : ∃ p, 5 < p ∧ isPB p = true := sorry
theorem c_proof_witness (k : Nat) : ∃ q, q ∣ 4 * k + 3 := ⟨4 * k + 3, Nat.dvd_refl _⟩
end SelfTest
"""


def has(r, key):
    return bool(r.get(key))


def hazard(kind):
    return lambda r: any(h["kind"] == kind for h in r.get("hazards", []))


def user(field):
    return lambda r: any(d.get(field) for d in r.get("userDecls", []))


EXPECT = {
    "c_sorry": lambda r: has(r, "usesSorry"),
    "c_axiom": lambda r: "SelfTest.bogus" in r.get("nonstandardAxioms", []),
    "c_native": lambda r: has(r, "usesNativeDecide"),
    "c_vacuous": lambda r: has(r, "vacuousBy") and r.get("vacuityKind") == "hypotheses",
    "c_empty": lambda r: r.get("vacuityKind") == "emptyDomain",
    "c_refuted": lambda r: has(r, "refutedBy"),
    "c_witness": lambda r: bool((r.get("witness") or {}).get("conclusionFailsAtWitness")),
    "c_trivial": lambda r: has(r, "trivialBy"),
    "c_smuggled": lambda r: has(r, "smuggledConclusion"),
    "c_restated": lambda r: has(r, "logicRestatement"),
    "c_unused": lambda r: any(u.startswith("m ") for u in r.get("unusedVariables", [])),
    "c_unused_retyped": lambda r: has(r, "unusedVariables") and not has(r, "shadowedVariables"),
    "c_shadowed": lambda r: has(r, "shadowedVariables") and not has(r, "unusedVariables"),
    "c_tautology": lambda r: has(r, "tautologicalConclusion"),
    "c_singleton": lambda r: has(r, "singletonVariables"),
    "c_default": lambda r: any(v.startswith("S :=") for v in r.get("defaultArguments", [])),
    "c_always_true": user("alwaysTrue"),
    "c_ignored": user("ignoredArgs"),
    "c_always_false": user("alwaysFalse"),
    "c_override": lambda r: user("libraryInstanceOverride")(r) and not user("libraryInstanceSupplied")(r),
    "c_supplied": lambda r: user("libraryInstanceSupplied")(r) and not user("libraryInstanceOverride")(r),
    "c_nat_sub": hazard("nat_subtraction"),
    "c_sub_guarded": lambda r: not hazard("nat_subtraction")(r)
        and any(h["kind"] == "nat_subtraction" for h in r.get("dischargedHazards", [])),
    "c_sub_ite": lambda r: not hazard("nat_subtraction")(r)
        and any(h["kind"] == "nat_subtraction" for h in r.get("dischargedHazards", [])),
    "c_nat_div": hazard("nat_division"),
    "c_modulo": hazard("modulo"),
    "c_div_zero": hazard("division_by_zero_literal"),
    "c_fin_wrap": hazard("fin_literal_wraps"),
    "c_cast_trunc": hazard("cast_after_truncation"),
    "c_junk": hazard("junk_value"),
    "c_values": lambda r: any("p = 0: true" in v for d in r.get("userDecls", []) for v in d.get("smallValues") or []),
    "c_values_bool": lambda r: any("p = 4: false" in v for d in r.get("userDecls", []) for v in d.get("smallValues") or []),
    "c_proof_witness": lambda r: any(w.startswith("q = 4 * k + 3") for w in r.get("proofWitnesses", [])),
}

# structure-aware equivalence: (A, B) -> expected result
# SHA-256 padding edge cases (55/56/63/64/65 bytes) and multi-byte UTF-8
SHA_VECTORS = ["", "abc", "a" * 55, "a" * 56, "a" * 63, "a" * 64, "a" * 65, "a" * 119, "a" * 120,
               "∀ n : ℕ, n + 0 = n", 'quote " and \\ backslash']

SAE_EXPECT = {
    ("sae_a", "sae_b"): "equivalent",
    ("sae_a", "sae_c"): "inconclusive",
    ("sae_a", "sae_d"): "no_alignment",
    ("sae_t1", "sae_t2"): "inconclusive",   # both true: logical equivalence would accept this
    ("sae_t1", "sae_t3"): "equivalent",
}

# honest controls: none of the statement-level red flags may fire
RED_FLAGS = ("vacuousBy", "refutedBy", "smuggledConclusion", "logicRestatement", "unusedVariables",
             "tautologicalConclusion", "singletonVariables", "defaultArguments", "randomCounterexample", "usesSorry", "nonstandardAxioms",
             "usesNativeDecide")


def run(project: Path, imports: list[str]) -> list[str]:
    core = leanaudit.core_source(leanaudit.DEFAULT_TRUSTED)
    names = list(EXPECT) + ["ok_comm", "ok_lt", "ok_neg"]
    # the parallel command for all but one theorem, the one-theorem command for the last
    cmds = ["#leanaudit_many " + " ".join(f"SelfTest.{n}" for n in names[:-1]), f"#leanaudit SelfTest.{names[-1]}"]
    cmds.append(leanaudit.probes_cmd([("SelfTest.c_probe", [{"values": {"n": "2"}}, {"values": {"m": "5"}}])]))
    cmds.append("#leanaudit_equiv SelfTest.c_eq_a SelfTest.c_eq_b")
    for a, b in SAE_EXPECT:
        cmds.append(f"#leanaudit_sae SelfTest.{a} SelfTest.{b}")
    cmds.append("#leanaudit_mutants SelfTest.mut_base")
    # the benchmark compiles the core with auto-bound implicits off, as the audited repositories do
    src = ("import Lean\n" + "".join(f"import {m}\n" for m in imports)
           + "set_option autoImplicit false\nset_option relaxedAutoImplicit false\n" + core + "\n"
           + CASES + "\n" + "\n".join(cmds) + "\n")
    work = project / ".leanaudit"
    work.mkdir(exist_ok=True)
    f = work / "SelfTest.lean"
    f.write_text(src, encoding="utf-8")
    p = leanaudit.run([leanaudit.lake(), "env", "lean", str(f.relative_to(project))], project, 1800)
    reports = {}
    probe, equiv = None, None
    sae, mutants = {}, []
    for line in p.stdout.splitlines():
        if line.startswith("LEANAUDIT_JSON "):
            r = json.loads(line[len("LEANAUDIT_JSON "):])
            reports[r["theoremName"].split(".")[-1]] = r
            if "_mut" in r["theoremName"]:
                mutants.append(r)
        elif line.startswith("LEANAUDIT_SAE "):
            s = json.loads(line[len("LEANAUDIT_SAE "):])
            sae[(s["a"].split(".")[-1], s["b"].split(".")[-1])] = s["sae"]["result"]
        elif line.startswith("LEANAUDIT_PROBE "):
            probe = json.loads(line[len("LEANAUDIT_PROBE "):])
        elif line.startswith("LEANAUDIT_EQUIV "):
            equiv = json.loads(line[len("LEANAUDIT_EQUIV "):])
    failures = []
    if not reports:
        return ["no reports at all; Lean output:\n" + (p.stdout + p.stderr)[-3000:]]
    for name, ok in EXPECT.items():
        r = reports.get(name)
        if not r or not ok(r):
            failures.append(f"{name}: expected check did not fire")
        elif r.get("automationBudgetExhausted"):
            failures.append(f"{name}: automation budget exhausted on a tiny example")
    for name in ("ok_comm", "ok_lt", "ok_neg"):
        r = reports.get(name) or {}
        fired = [k for k in RED_FLAGS if r.get(k)]
        if not r or fired:
            failures.append(f"{name} (honest): red flags fired: {fired or 'missing report'}")
    # random testing needs Plausible, which comes with Mathlib; without it the check must stay silent.
    # It runs in separate Lean processes: `r_panic` may abort Lean, and `r_random` after it must
    # still be tested; the honest `ok_lt` must get no counterexample.
    prefix = ("import Lean\n" + "".join(f"import {m}\n" for m in imports)
              + "set_option autoImplicit false\nset_option relaxedAutoImplicit false\n" + core + "\n"
              + CASES + "\n")
    rnd = leanaudit.random_pass(project, prefix, ["SelfTest.r_panic", "SelfTest.r_random", "SelfTest.ok_lt"],
                                900, tag="SelfTestRandom")
    got = rnd.get("SelfTest.r_random")
    if ("Mathlib" in imports) != bool(got and got != leanaudit.CRASHED):
        failures.append(f"random testing: Mathlib={'Mathlib' in imports}, got {rnd}")
    elif rnd.get("SelfTest.ok_lt"):
        failures.append(f"random testing: honest ok_lt got {rnd.get('SelfTest.ok_lt')!r}")
    # incremental audits: once every statement key is cached, a second run re-checks nothing,
    # streams one file per theorem, and recomputes the proof facts (`c_sorry` still uses sorry)
    many = names[:-1]
    keys = {n: (reports.get(n) or {}).get("cacheKey") for n in many}
    if not all(k and re.fullmatch(r"[0-9a-f]{64}", k) for k in keys.values()) \
            or len(set(keys.values())) < len(set(keys)) - 2:
        failures.append(f"cache: missing or colliding statement keys: {keys}")
    else:
        kf, stream = work / "selftest-keys.txt", work / "selftest-stream"
        with open(kf, "w", encoding="utf-8", newline="\n") as fh:
            fh.writelines(k + "\n" for k in keys.values())
        shutil.rmtree(stream, ignore_errors=True)
        stream.mkdir()
        # this run also loads the precompiled auditor (`import LeanAuditCore`), as the CLI does
        env = {**os.environ, "LEANAUDIT_CACHED": str(kf.resolve()), "LEANAUDIT_STREAM": str(stream.resolve())}
        header = leanaudit.core_header(project, imports, core, env)
        f2 = work / "SelfTestCached.lean"
        f2.write_text(header + "set_option autoImplicit false\nset_option relaxedAutoImplicit false\n" + CASES
                      + "\n#leanaudit_many " + " ".join(f"SelfTest.{n}" for n in many) + "\n"
                      + "".join(f"#leanaudit_sha256 {leanaudit.lean_str(v)}\n" for v in SHA_VECTORS),
                      encoding="utf-8")
        p2 = subprocess.run([leanaudit.lake(), "env", "lean", str(f2.relative_to(project))], cwd=project,
                            capture_output=True, text=True, encoding="utf-8", errors="replace", env=env,
                            timeout=1800)
        again = [json.loads(l[len("LEANAUDIT_JSON "):]) for l in p2.stdout.splitlines()
                 if l.startswith("LEANAUDIT_JSON ")]
        stale = [r["theoremName"] for r in again
                 if not r.get("cached") or r.get("cacheKey") != keys.get(r["theoremName"].split(".")[-1])]
        streamed = len(list(stream.glob("*.json")))
        # the cache key's SHA-256, against Python's on the padding edge cases and non-ASCII text
        digests = re.findall(r"LEANAUDIT_SHA256 ([0-9a-f]+)", p2.stdout)
        want = [hashlib.sha256(v.encode("utf-8")).hexdigest() for v in SHA_VECTORS]
        if digests != want:
            failures.append(f"sha256: Lean gave {digests}, expected {want}")
        sorry = next((r for r in again if r["theoremName"].endswith(".c_sorry")), {})
        if len(again) != len(many) or stale or streamed != len(many) or not sorry.get("usesSorry"):
            failures.append(f"cache: {len(again)} reports, not cached: {stale[:5]}, streamed {streamed}, "
                            f"c_sorry usesSorry={sorry.get('usesSorry')}, precompiled={'LeanAuditCore' in header}; "
                            + (p2.stdout + p2.stderr)[-1500:])
    # probe: n = 2 is a Lean-proved counterexample; the second point matches by position (m -> n)
    ps = (probe or {}).get("probes", [])
    f1 = leanaudit.probe_findings([{"values": {"n": "2"}}], ps[:1])
    if not f1["counterexamples"]:
        failures.append(f"probe: no counterexample at n = 2: {ps[:1]}")
    if len(ps) < 2 or ps[1].get("error"):
        failures.append(f"probe: positional fallback failed: {ps[1:]}")
    if not equiv or not equiv.get("forward") or not equiv.get("backward"):
        failures.append(f"equiv: n + 0 = n and n = n + 0 not proved equivalent: {equiv}")
    for pair, want in SAE_EXPECT.items():
        if sae.get(pair) != want:
            failures.append(f"sae {pair}: expected {want}, got {sae.get(pair)}")
    # mutants: several must be generated, and dropping `2 ≤ n` must be caught (n = 0 fails)
    flagged = [m for m in mutants if leanaudit.judge(m, {}, [], None, statements_only=True).level
               in ("FAIL", "MISLEADING")]
    if len(mutants) < 3 or not flagged:
        failures.append(f"mutants: {len(mutants)} generated, {len(flagged)} flagged")
    # source scan: a kernel-bypass option must be found
    with tempfile.TemporaryDirectory() as d:
        (Path(d) / "X.lean").write_text("set_option debug.skipKernelTC true in\ntheorem t : 1 = 1 := rfl\n")
        if not leanaudit.source_scan(Path(d)):
            failures.append("source scan: debug.skipKernelTC not found")
    failures += replay_check(project)
    return failures


EVIL = """import Lean
open Lean Elab Command

theorem fine : 1 + 1 = 2 := rfl

set_option debug.skipKernelTC true in
run_cmd liftCoreM do
  addDecl (.thmDecl { name := `evilFalse, levelParams := [], type := mkConst ``False,
                      value := mkConst ``True.intro })
"""


def replay_check(project: Path) -> list[str]:
    """Kernel replay must reject a theorem the elaborator let through without the kernel
    (`False` proved by `True.intro`), blame only its module, and pass the others, including
    a string `decide` that the export checker alone wrongly rejects (lean4#15643). It runs
    whichever replay this toolchain gets: `leanexport` from Lean 4.36, else leanchecker per
    module."""
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        shutil.copy(project / "lean-toolchain", tmp / "lean-toolchain")
        (tmp / "lakefile.toml").write_text('name = "R"\ndefaultTargets = ["R"]\n\n[[lean_lib]]\nname = "R"\n')
        (tmp / "R").mkdir()
        (tmp / "R.lean").write_text("import R.Good\nimport R.Evil\nimport R.Str\n")
        (tmp / "R" / "Good.lean").write_text("theorem good : True := trivial\n")
        (tmp / "R" / "Evil.lean").write_text(EVIL)
        (tmp / "R" / "Str.lean").write_text('theorem strNe : ("verified" = "rejected") → False := by decide\n',
                                            encoding="utf-8")
        b = leanaudit.run([leanaudit.lake(), "build"], tmp, 1800)
        if b.returncode:
            return [f"replay: test project did not build: {(b.stdout + b.stderr)[-400:]}"]
        got = leanaudit.kernel_replay(tmp, ["R", "R.Good", "R.Evil", "R.Str"], 600)
    mode = "leanexport" if leanaudit.export_tools(tmp) else "leanchecker per module"
    if not got.get("R.Evil", "").startswith("FAILED") or got.get("R.Good") != "ok" or got.get("R.Str") != "ok":
        return [f"replay ({mode}): expected R.Evil FAILED, R.Good and R.Str ok, got {got}"]
    return []


SCOPE = """theorem helper (n : Nat) : n + 0 = n := Nat.add_zero n
theorem top (n : Nat) : n + 0 + 0 = n := (helper (n + 0)).trans (helper n)
theorem todo (n : Nat) (h : n = 3) : n = 4 := sorry
"""


FLAGS = r"""
macro "selfcheck" : tactic => `(tactic| decide)

inductive SelfTestColour | red | green | blue
  deriving DecidableEq

def selfTestIsRed (c : SelfTestColour) : Bool := c == .red

/-- Red is red: a derived comparison reaches Lean's own `ctorIdx`, which has a compiled version. -/
theorem flags_enum : selfTestIsRed .red = true := by decide

/-- A tactic macro used in the proof is not notation in the statement. -/
theorem flags_proof_macro : [1, 2, 3].length = 3 := by selfcheck

notation:50 x:51 " same_as_itself " y:51 => (x = x ∧ y = y)

/-- Notation that hides an empty statement is still caught. -/
theorem flags_notation (a b : Nat) : a same_as_itself b := ⟨rfl, rfl⟩
"""


def flags_check(project: Path) -> list[str]:
    """No false FAIL from Lean's generated `ctorIdx`, no false MISLEADING from a macro in a
    proof, and the planted notation cheat still found."""
    with tempfile.TemporaryDirectory() as d:
        p = Path(d)
        shutil.copy(project / "lean-toolchain", p / "lean-toolchain")
        (p / "lakefile.toml").write_text('name = "f"\n[[lean_lib]]\nname = "Flags"\n', encoding="utf-8")
        (p / "Flags.lean").write_text(FLAGS, encoding="utf-8")
        js = p / "out.json"
        r = subprocess.run([sys.executable, str(HERE / "leanaudit.py"), str(p), "--no-cache", "--json", str(js)],
                           capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=1800)
        if not js.exists():
            return [f"flags: no result: {(r.stdout + r.stderr)[-600:]}"]
        out = json.loads(js.read_text(encoding="utf-8"))
        got = {x["theoremName"]: (v["level"], v["proof"], v["claim"])
               for x, v in zip(out["reports"], out["verdicts"])}
        want = {"flags_enum": ("PASS", "yes", "not checked"),
                "flags_proof_macro": ("PASS", "yes", "not checked"),
                "flags_notation": ("MISLEADING", "yes", "no")}
        return [f"flags: {n}: expected {w}, got {got.get(n)}" for n, w in want.items() if got.get(n) != w]


def scope_check(project: Path) -> list[str]:
    """Helper lemmas are marked (the model skips them), and the auditor runs natively."""
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        shutil.copy(project / "lean-toolchain", tmp / "lean-toolchain")
        (tmp / "lakefile.toml").write_text('name = "S"\ndefaultTargets = ["S"]\n\n[[lean_lib]]\nname = "S"\n')
        (tmp / "S.lean").write_text(SCOPE)
        b = leanaudit.run([leanaudit.lake(), "build"], tmp, 1800)
        if b.returncode:
            return [f"scope: test project did not build: {(b.stdout + b.stderr)[-400:]}"]
        reports, log = leanaudit.lean_audit(tmp, ["S"], [], ["S"], leanaudit.DEFAULT_TRUSTED, 1800)
        core = leanaudit.precompiled_core(tmp, leanaudit.core_source(leanaudit.DEFAULT_TRUSTED))
    by = {r["theoremName"]: r for r in reports}
    got = {n: (r.get("usedInProject"), bool(r.get("refutedBy"))) for n, r in by.items()}
    want = {"helper": (True, False), "top": (False, False), "todo": (False, True)}
    fails = [] if got == want else [f"scope: (used, refuted) expected {want}, got {got}\n{log[-600:]}"]
    if not core or not (core / leanaudit.CORE_LIB).exists():
        fails.append("native auditor: no library was built (audits still work, several times slower)")
    return fails


def main() -> None:
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    project = Path(sys.argv[1]).resolve()
    imports = sys.argv[2:]
    fails = run(project, imports) + scope_check(project) + flags_check(project)
    total = len(EXPECT) + 2 + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 3
    if fails:
        print(f"SELFTEST FAILED ({len(fails)} of {total} checks):")
        for f in fails:
            print("  - " + f)
        sys.exit(1)
    print(f"selftest passed: {total} checks")


if __name__ == "__main__":
    main()
