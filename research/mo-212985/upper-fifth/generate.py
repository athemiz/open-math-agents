"""Generate the kernel arithmetic for the fifth Meissel prime-prefix certificate."""

from argparse import ArgumentParser
from functools import cache
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from aggregate234_generate import mask_literal
from aggregate234_manifest import prime_sum, write_source
from fourth_prepare_basis import row_source


N = 1_865_955_979
R = 1231
ROOT = isqrt(N)
OLD = 1_216_847
STRIDE = 128
WIDTH = ((N // (R + 1) - OLD + STRIDE - 1) // STRIDE) * STRIDE
CAP = OLD + WIDTH
TARGET = 83_556_903_098_276_790
NS = "OMA.S_mo_212985.FifthRough"
HEADER = f"""set_option maxRecDepth 160000
set_option maxHeartbeats 0

namespace {NS}

open RoughRecursion

"""
END = f"\nend {NS}\n"


def primality_source():
    divisors = (2, 3, 389, 266489)
    assert 2*3*3*389*266489 == N-1
    lines = [f"""import Mathlib.NumberTheory.LucasPrimality

set_option maxRecDepth 12000
set_option maxHeartbeats 0

namespace OMA.S_mo_212985.FifthPrimality

private theorem doublePower {{e v w : ℕ}} (prior : (3 : ZMod {N}) ^ e = (v : ZMod {N}))
    (arithmetic : (v : ZMod {N}) * v = (w : ZMod {N})) :
    (3 : ZMod {N}) ^ (e+e) = (w : ZMod {N}) := by
  rw [pow_add, prior]
  exact arithmetic

private theorem doublePlusOnePower {{e v w : ℕ}} (prior : (3 : ZMod {N}) ^ e = (v : ZMod {N}))
    (arithmetic : (v : ZMod {N}) * v * 3 = (w : ZMod {N})) :
    (3 : ZMod {N}) ^ (e+e+1) = (w : ZMod {N}) := by
  rw [pow_succ, pow_add, prior]
  exact arithmetic

private theorem power0 : (3 : ZMod {N}) ^ (0 : ℕ) = ((1 : ℕ) : ZMod {N}) := rfl
"""]

    @cache
    def power(e):
        if e == 0:
            return 1
        prev = power(e//2)
        value = pow(3, e, N)
        lemma = "doublePlusOnePower" if e % 2 else "doublePower"
        lines.append(f"private theorem power{e} : (3 : ZMod {N}) ^ ({e} : ℕ) = (({value} : ℕ) : ZMod {N}) :=\n"
                     f"  {lemma} (e := {e//2}) (v := {prev}) (w := {value}) power{e//2} (by decide)\n")
        return value

    assert power(N-1) == 1
    assert all(power((N-1)//q) != 1 for q in divisors)
    lines.append(f"""
private theorem largest_factor_prime : (266489 : ℕ).Prime := by
  have root : (266489 : ℕ).sqrt = 516 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have checks : ((List.range 517).all fun d => if d < 2 then true else decide (266489 % d ≠ 0)) = true := by
    decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, fun d hd hroot dvd => ?_⟩
  rw [root] at hroot
  have check := List.all_eq_true.mp checks d (List.mem_range.mpr (Nat.lt_succ_of_le hroot))
  simp only [if_neg (Nat.not_lt.mpr hd), decide_eq_true_eq] at check
  exact check (Nat.dvd_iff_mod_eq_zero.mp dvd)

private theorem prime_divisor {{q : ℕ}} (prime : q.Prime) (divides : q ∣ {N-1}) :
    q = 2 ∨ q = 3 ∨ q = 389 ∨ q = 266489 := by
  have d : q ∣ 2 * (3 * (3 * (389 * 266489))) := divides
  rcases prime.dvd_mul.mp d with two | d
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp two)
  rcases prime.dvd_mul.mp d with three | d
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp three))
  rcases prime.dvd_mul.mp d with three | d
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp three))
  rcases prime.dvd_mul.mp d with low | high
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq prime (by decide)).mp low)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq prime largest_factor_prime).mp high)))

theorem terminal_prime : ({N} : ℕ).Prime := by
  apply lucas_primality {N} (3 : ZMod {N})
  · exact power{N-1}
  · intro q prime divides
    rcases prime_divisor prime divides with rfl | rfl | rfl | rfl
""")
    for q in divisors:
        lines.append(f"    · change (3 : ZMod {N}) ^ ({(N-1)//q} : ℕ) ≠ 1\n"
                     f"      rw [power{(N-1)//q}]\n      decide\n")
    lines.append("\n#print axioms terminal_prime\n\nend OMA.S_mo_212985.FifthPrimality\n")
    return "".join(lines)


def generate(primesum, bundle):
    bits = bytearray(b"\x01") * (CAP + 1)
    bits[:2] = b"\0\0"
    for p in range(2, isqrt(CAP) + 1):
        if bits[p]:
            bits[p*p::p] = bytes((CAP - p*p) // p + 1)
    prefix = list(accumulate(x if prime else 0 for x, prime in enumerate(bits)))
    residues = [0, *(x if gcd(x, 210) == 1 else 0 for x in range(1, 210))]
    weights = list(accumulate(residues))
    counts = list(accumulate(bool(x) for x in residues))

    def wheel(x):
        q, a = divmod(x, 210)
        return 5040*q*q + 210*q*counts[a] + weights[a] + sum(p for p in (2, 3, 5, 7) if p <= x) - (x > 0)

    levels = [p for p in range(11, R + 1) if bits[p]]
    terminals = set()

    @cache
    def rough(j, x):
        if j == 0:
            return wheel(x)
        p = levels[j-1]
        if x < p*p:
            terminals.add(x)
            return prefix[x]
        return rough(j-1, x) - p * (rough(j-1, x // p) - prefix[p-1])

    branch_values = [rough(j, N // p) for j, p in enumerate(levels)]
    corrected = [wheel(N)]
    for p, branch in zip(levels, branch_values):
        corrected.append(corrected[-1] - p*(branch - prefix[p-1]))
    sifted = corrected[-1]
    assert sifted == rough(len(levels), N)
    assert max(terminals) <= OLD
    assert N < (R + 1)**3 and CAP + 1 <= (R + 1)**2
    assert CAP < 2**40 and prefix[CAP] < 2**40

    def write(name, content):
        return write_source(HERE, name, content)

    def bundle_modules(name, dependency, modules):
        sections = [(HERE / f"{module}.lean").read_text(encoding="utf-8").split("\n", 1)[1]
                    for module in modules]
        write(name, f"import {dependency}\n" + "\n".join(sections))
        return [name]

    write("FifthPrimality", primality_source())

    # Numerical definitions have the prefix sum immediately below each level inlined.
    defs = [f"import FifthRoughCore\nimport FastFourthKernel\nimport IndicesPrimosDoQuarto\n\n{HEADER}",
            "def l0 : List ℕ := []\ndef q0 (v : ℕ) : ℕ := fastWheel v\n\n"]
    proofs = [f"import FifthRoughLevels\n\n{HEADER}",
              "theorem sound0 (v : ℕ) : q0 v = eval read l0 v := fastWheel_eq v\n\n"]
    for j, p in enumerate(levels):
        k = j + 1
        before = prefix[p-1]
        op = f"q{j} v - {p} * (q{j} (v / {p}) - {before})"
        defs += [f"def l{k} : List ℕ := {p} :: l{j}\n",
                 f"def q{k} (v : ℕ) : ℕ := if v < {p*p} then read v else {op}\n\n"]
        proofs += [f"""private theorem prefix{k} : read {p-1} = {before} := by fourth_kernel_rfl

theorem sound{k} (v : ℕ) : q{k} v = eval read l{k} v := by
  change (if v < {p*p} then read v else {op}) =
    (if v < {p*p} then read v else eval read l{j} v - {p} * (eval read l{j} (v / {p}) - read {p-1}))
  rw [← sound{j} v, ← sound{j} (v / {p}), prefix{k}]

theorem step{k} {{a b total : ℕ}} (lhs : q{j} {N} = a) (rhs : q{j} ({N} / {p}) = b)
    (value : a - {p} * (b - {before}) = total) : q{k} {N} = total := by
  simpa only [q{k}, if_neg (by decide : ¬ {N} < {p*p}), lhs, rhs] using value

"""]
    old_levels = sum(p <= 1103 for p in levels)
    defs.append(f"theorem levels_ok : descending {R-7} = l{len(levels)} := by\n"
                f"  have h1096 : descending 1096 = l{old_levels} := FourthRough.levels_eq.symm\n")
    for n in range(1104, R+1):
        step = "add_prime_level" if bits[n] else "add_composite_level"
        h = "" if bits[n] else "¬ "
        defs.append(f"  have h{n-7} := FourthRough.{step} h{n-8} (by decide : {h}({n} : ℕ).Prime)\n")
    defs.append(f"  exact h{R-7}\n")
    write("FifthRoughLevels", "".join(defs) + END)
    write("FifthRoughCorrect", "".join(proofs) + f"#print axioms sound{len(levels)}\n" + END)

    rough_modules = []
    for idx, first in enumerate(range(0, len(levels), 24)):
        last = min(first+24, len(levels))
        name = f"FifthRoughPart{idx:02d}"
        lines = [f"import FifthRoughCorrect\n\n{HEADER}"]
        for j in range(first, last):
            q, v = N//levels[j], branch_values[j]
            lines += [f"private theorem b{j} : q{j} {q} = {v} := by fourth_kernel_rfl\n"]
        lines += [f"\ntheorem part{idx:02d} (s{first} : q{first} {N} = {corrected[first]}) :\n",
                  f"    q{last} {N} = {corrected[last]} := by\n"]
        for j in range(first, last):
            lines += [f"  have s{j+1} : q{j+1} {N} = {corrected[j+1]} := step{j+1} s{j} b{j} (by decide)\n"]
        lines += [f"  exact s{last}\n\n#print axioms part{idx:02d}\n", END]
        write(name, "".join(lines))
        rough_modules.append(name)
    rough_imports = bundle_modules("FifthRoughNumeric", "FifthRoughCorrect", rough_modules) if bundle else rough_modules
    join = "".join(f"import {name}\n" for name in rough_imports)
    join += f"\n{HEADER}theorem sifted : LegendreSieve.S {N} {R+1} = {sifted} := by\n"
    join += f"  have s0 : q0 {N} = {corrected[0]} := by fourth_kernel_rfl\n"
    for j in range(len(rough_modules)):
        join += f"  have s{j+1} := part{j:02d} s{j}\n"
    join += f"  have model := sifted_eq {N} {R-7}\n  rw [levels_ok] at model\n"
    join += f"  exact model.symm.trans ((sound{len(levels)} {N}).symm.trans s{len(rough_modules)})\n"
    write("FifthSifted", join + "\n#print axioms sifted\n" + END)

    write("FifthRows", row_source(R, "FifthRows"))
    packed = sum(prefix[OLD+i*STRIDE] << (40*i) for i in range(WIDTH//STRIDE+1))
    table = f"""import FifthRows
import FifthRoughCore
import FastFourthKernel

namespace OMA.S_mo_212985.FifthPrimeTable

open BitSieve BitSieve.Certified.FifthRows FourthPrefixTable Progress FourthMeissel

set_option maxRecDepth 160000
set_option maxHeartbeats 0

private def mask : ℕ := {mask_literal(bits[OLD+1:CAP+1])}
private def packed : ℕ := {packed:#x}

private theorem mask_ok : mask = lowBits (compositeMask ({OLD}+1) (rows {WIDTH})) {WIDTH} := by
  fourth_kernel_rfl

private theorem table_ok : check {OLD} {STRIDE} 7 {WIDTH//STRIDE} mask packed = true := by
  fourth_kernel_rfl

private theorem old_value : FifthRough.read {OLD} = {prefix[OLD]} := by fourth_kernel_rfl
private theorem new_value : digit packed 0 = {prefix[OLD]} := by fourth_kernel_rfl

private theorem anchor : primes ({OLD} : ℤ) = digit packed 0 := by
  have oldCheck : FifthRough.read {OLD} = primePrefix {OLD} := FifthRough.read_correct {OLD}
  calc
    primes ({OLD} : ℤ) = (primePrefix {OLD} : ℤ) := (cast_primePrefix {OLD}).symm
    _ = (FifthRough.read {OLD} : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) oldCheck.symm
    _ = (digit packed 0 : ℤ) := by rw [old_value, new_value]

def read (x : ℕ) : ℕ :=
  if x ≤ {OLD} then FifthRough.read x else value {OLD} {STRIDE} 7 mask packed x

theorem read_correct {{x : ℕ}} (hi : x ≤ {CAP}) : read x = primePrefix x := by
  unfold read
  split
  next small => exact FifthRough.read_correct x
  next big =>
    have sum := value_sound (rows_ok {WIDTH}) (by decide : {R} ≤ {OLD}) (by decide)
      (by decide) mask_ok (by decide) (by decide) (by decide) anchor table_ok (by omega) hi
    exact_mod_cast sum.symm.trans (cast_primePrefix x).symm

#print axioms read_correct

end OMA.S_mo_212985.FifthPrimeTable
"""
    write("FifthPrimeTable", table)

    first, stop = R+1, ROOT+1
    bmask = mask_literal(bits[first:stop])
    small_diff = first - 1104
    small_width = stop - first
    semibase = f"""import FifthPrimeTable
import FourthSemiprimeEval

namespace OMA.S_mo_212985.FifthSemiprime

open FourthMeissel BitSieve BitSieve.Certified.FourthCubeRows

set_option maxRecDepth 160000
set_option maxHeartbeats 0

def mask : ℕ := {bmask}

private theorem mask_ok : mask = lowBits (FourthSmallBand001.mask >>> {small_diff}) {small_width} := by
  fourth_kernel_rfl

private theorem bit_ok {{p : ℕ}} (lo : {R} < p) (hi : p ≤ {ROOT}) :
    mask.testBit (p - {first}) = false ↔ p.Prime := by
  rw [mask_ok]
  have checked := mask_segment_prime_iff (a := 1103) (offset := {small_diff}) (k := {small_width})
    (rows_ok 262144) (by decide) (by decide) (by decide) FourthSmallBand001.mask_ok (by decide)
    (show p - {first} < {small_width} by omega)
  simpa only [show 1103 + {small_diff} + 1 + (p - {first}) = p by omega] using checked

def computed (a b : ℕ) : ℕ := evalSlice {N} {R} mask FifthPrimeTable.read a b

theorem add {{a b c l r n : ℕ}} (ab : a ≤ b) (bc : b ≤ c)
    (left : computed a b = l) (right : computed b c = r) (total : l + r = n) : computed a c = n :=
  (slice_join ab bc).trans ((congrArg₂ (· + ·) left right).trans total)

theorem computed_sound : computed {first} {stop} = semiprimeSum {N} {R} := by
  have root : ({N} : ℕ).sqrt = {ROOT} := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  apply evalSemiprimes_sound (show {stop} = ({N} : ℕ).sqrt + 1 by rw [root])
  · intro p hp hs
    exact bit_ok hp (by omega)
  · intro p hp hs
    exact FifthPrimeTable.read_correct (by omega)
  · intro p hp hs
    have up : {N} / p ≤ {CAP} := calc
      _ ≤ {N} / {first} := Nat.div_le_div_left hp (by decide)
      _ ≤ _ := by decide
    exact FifthPrimeTable.read_correct up

#print axioms computed_sound

end OMA.S_mo_212985.FifthSemiprime
"""
    write("FifthSemiprimeCore", semibase)

    def subtotal(a, b):
        return sum(p*(prefix[N//p]-prefix[p-1]) for p in range(a, b) if bits[p])

    def join_parts(parts):
        lines = [f"  have running0 := {parts[0][3]}\n"]
        mass = parts[0][2]
        for i, (a, b, weight, lemma) in enumerate(parts[1:], 1):
            mass += weight
            lines += [f"  have running{i} : computed {parts[0][0]} {b} = {mass} :=\n",
                      f"    add (b := {a}) (by decide) (by decide) running{i-1} {lemma} (by decide)\n"]
        return lines + [f"  exact running{len(parts)-1}\n"], mass

    semins = "OMA.S_mo_212985.FifthSemiprime"
    semiheader = f"\nset_option maxRecDepth 160000\nset_option maxHeartbeats 0\n\nnamespace {semins}\n\n"
    parts = []
    for idx, a in enumerate(range(first, stop, 8192)):
        b = min(a+8192, stop)
        name = f"FifthSemiPart{idx:02d}"
        lines = ["import FifthSemiprimeCore\n", semiheader]
        spans = []
        for l in range(a, b, 256):
            u = min(l+256, b)
            m = subtotal(l, u)
            lemma = f"slice{l}"
            lines.append(f"private theorem {lemma} : computed {l} {u} = {m} := by fourth_kernel_rfl\n")
            spans.append((l, u, m, lemma))
        body, m = join_parts(spans)
        ident = f"span{idx:02d}"
        lines += [f"\ntheorem {ident} : computed {a} {b} = {m} := by\n", *body, f"\nend {semins}\n"]
        write(name, "".join(lines))
        parts.append((a, b, m, ident, name))
    body, semi = join_parts([part[:4] for part in parts])
    semi_modules = [part[4] for part in parts]
    semi_imports = bundle_modules("FifthSemiNumeric", "FifthSemiprimeCore", semi_modules) if bundle else semi_modules
    lines = [*(f"import {name}\n" for name in semi_imports), semiheader,
             f"private theorem numeric : computed {first} {stop} = {semi} := by\n", *body,
             f"\ntheorem corrected : FourthMeissel.semiprimeSum {N} {R} = {semi} := computed_sound.symm.trans numeric\n",
             f"\n#print axioms corrected\n\nend {semins}\n"]
    write("FifthSemiprimes", "".join(lines))

    result = sifted - semi
    assert result > TARGET > result-N
    if primesum:
        for value, cut in ((result, N), (result-N, N-1), (prefix[CAP], CAP)):
            assert all(prime_sum(primesum, cut, name) == value for name in ("--deleglise_rivat", "--lmo"))
    write("FifthUpper", f"""import FifthSifted
import FifthSemiprimes
import FifthPrimeGap

namespace OMA.S_mo_212985.LowerFactors.Range.AfterFifth

open Progress

theorem fifth_prime_sum : primes ({N} : ℤ) = {result} := by
  have part := FourthMeissel.meissel (v := {N}) (r := {R}) (by decide)
  rw [FifthRough.sifted, FifthSemiprime.corrected] at part
  have eq : FourthMeissel.primePrefix {N} = {result} := by omega
  exact (FourthMeissel.cast_primePrefix {N}).symm.trans (by exact_mod_cast eq)

theorem fifth_bracket :
    primes ({N-1} : ℤ) = {result-N} ∧ primes ({N} : ℤ) = {result} := bracket_of_endpoint fifth_prime_sum

theorem fifth_skipped : ({TARGET} : ℤ) ∉ primeSums := skipped_of_endpoint fifth_prime_sum

#print axioms fifth_prime_sum
#print axioms fifth_bracket
#print axioms fifth_skipped

end OMA.S_mo_212985.LowerFactors.Range.AfterFifth
""")
    record = dict(cutoff=N, radius=R, sqrt=ROOT, semiprime_oracle_cap=CAP,
                  rough_terminal_max=max(terminals), rough_terminals=len(terminals),
                  rough_terminal_beyond_fast_pages=sorted(x for x in terminals if x>=36864),
                  rough_states=rough.cache_info().currsize, rough_levels=len(levels),
                  sifted=sifted, semiprime_correction=semi, prime_sum=result,
                  preceding_prime_sum=result-N, triangular_candidate=TARGET,
                  double_prime_sum_check=primesum is not None,
                  modules=["FifthRoughCore", "FifthPrimality", "FifthPrimeGap", "FifthRoughLevels", "FifthRoughCorrect",
                           *rough_imports, "FifthSifted", "FifthRows", "FifthPrimeTable", "FifthSemiprimeCore",
                           *semi_imports, "FifthSemiprimes", "FifthUpper"])
    (HERE / "manifest.json").write_text(json.dumps(record, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({k:v for k,v in record.items() if k != "modules"}, indent=2))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--primesum", type=Path)
    cli.add_argument("--bundle", action="store_true", help="Check the numerical groups using just two Lean invocations")
    args = cli.parse_args()
    generate(args.primesum.resolve(strict=True) if args.primesum else None, args.bundle)
