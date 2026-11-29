"""Generate the sixth upper bracket by extending the fifth Meissel certificate."""

from argparse import ArgumentParser
from functools import cache
from itertools import accumulate
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from aggregate234_generate import mask_literal
from aggregate234_manifest import prime_sum, write_source
from fourth_prepare_basis import row_source

N = 2_983_842_709
ROOT = isqrt(N)
R = 1439
Y = 208_955_344_344_897_381
OLD_R = 1231
OLD_CAP = 1_514_575
STRIDE = 128
MAX_BLOCK = 262_144
CAP = OLD_CAP + ((N // (R + 1) - OLD_CAP + STRIDE - 1) // STRIDE) * STRIDE
OPTIONS = "set_option maxRecDepth 160000\nset_option maxHeartbeats 0\n"
NS = "OMA.S_mo_212985"


def write(name, content):
    return write_source(HERE, name, content)


def module(imports, namespace, body, opens=()):
    head = "".join(f"import {imp}\n" for imp in imports)
    opening = "".join(f"open {op}\n" for op in opens)
    return f"{head}\n{OPTIONS}\nnamespace {namespace}\n\n{opening}\n{body}\nend {namespace}\n"


def bundle(name, dependency, members):
    content = [f"import {dependency}\n"]
    for member in members:
        content.append((HERE / f"{member}.lean").read_text(encoding="utf-8").split("\n", 1)[1])
    write(name, "\n".join(content))
    return name


def primality_source():
    factors = (2, 2, 3, 7, 11, 3229267)
    distinct = tuple(dict.fromkeys(factors))
    base = 6
    big = factors[-1]
    root = isqrt(big)
    assert prod(factors) == N - 1 and all(big % d for d in range(2, root + 1))
    lines = [f"""private theorem squarePower {{e v w : ℕ}} (prev : ({base} : ZMod {N}) ^ e = (v : ZMod {N}))
    (answer : (v : ZMod {N}) * v = (w : ZMod {N})) :
    ({base} : ZMod {N}) ^ (e+e) = (w : ZMod {N}) := by
  rw [pow_add, prev]
  exact answer

private theorem squareMulPower {{e v w : ℕ}} (prev : ({base} : ZMod {N}) ^ e = (v : ZMod {N}))
    (answer : (v : ZMod {N}) * v * {base} = (w : ZMod {N})) :
    ({base} : ZMod {N}) ^ (e+e+1) = (w : ZMod {N}) := by
  rw [pow_succ, pow_add, prev]
  exact answer

private theorem power0 : ({base} : ZMod {N}) ^ (0 : ℕ) = ((1 : ℕ) : ZMod {N}) := rfl
"""]

    @cache
    def calculate(exponent):
        if exponent == 0:
            return 1
        half = exponent // 2
        past = calculate(half)
        value = pow(base, exponent, N)
        step = "squareMulPower" if exponent % 2 else "squarePower"
        lines.append(f"private theorem power{exponent} : ({base} : ZMod {N}) ^ ({exponent} : ℕ) = "
                     f"(({value} : ℕ) : ZMod {N}) :=\n"
                     f"  {step} (e := {half}) (v := {past}) (w := {value}) power{half} (by decide)\n")
        return value

    assert calculate(N - 1) == 1
    assert all(calculate((N - 1) // q) != 1 for q in distinct)
    lines.append(f"""
private theorem large_factor : ({big} : ℕ).Prime := by
  have root : ({big} : ℕ).sqrt = {root} := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have checks : ((List.range {root+1}).all fun d => if d < 2 then true else decide ({big} % d ≠ 0)) = true := by
    decide +kernel
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, fun d hd hroot dvd => ?_⟩
  rw [root] at hroot
  have check := List.all_eq_true.mp checks d (List.mem_range.mpr (Nat.lt_succ_of_le hroot))
  simp only [if_neg (Nat.not_lt.mpr hd), decide_eq_true_eq] at check
  exact check (Nat.dvd_iff_mod_eq_zero.mp dvd)

private theorem prime_divisor {{q : ℕ}} (prime : q.Prime) (divides : q ∣ {N-1}) :
    {" ∨ ".join(f"q = {q}" for q in distinct)} := by
  have d : q ∣ 2 * (2 * (3 * (7 * (11 * {big})))) := divides
""")
    for q in factors[:-1]:
        index = distinct.index(q)
        proof = "(Nat.prime_dvd_prime_iff_eq prime (by decide)).mp factor"
        proof = "Or.inr (" * index + "Or.inl (" + proof + ")" * (index + 1)
        lines.append(f"  rcases prime.dvd_mul.mp d with factor | d\n  · exact {proof}\n")
    last = "Or.inr (" * (len(distinct) - 1) + "(Nat.prime_dvd_prime_iff_eq prime large_factor).mp d"
    last += ")" * (len(distinct) - 1)
    lines.append(f"  exact {last}\n\ntheorem terminal_prime : ({N} : ℕ).Prime := by\n"
                 f"  apply lucas_primality {N} ({base} : ZMod {N})\n  · exact power{N-1}\n"
                 "  · intro q prime divides\n    rcases prime_divisor prime divides with rfl | rfl | rfl | rfl | rfl\n")
    for q in distinct:
        exponent = (N - 1) // q
        lines.append(f"    · change ({base} : ZMod {N}) ^ ({exponent} : ℕ) ≠ 1\n"
                     f"      rw [power{exponent}]\n      decide\n")
    lines.append("\n#print axioms terminal_prime\n")
    return module(["Mathlib.NumberTheory.LucasPrimality"], f"{NS}.SixthPrimality", "".join(lines))


def rough_modules(bits, prefix):
    weights = [x if gcd(x, 210) == 1 else 0 for x in range(210)]
    sums = list(accumulate(weights))
    counts = list(accumulate(bool(x) for x in weights))

    def wheel(x):
        q, a = divmod(x, 210)
        return 5040*q*q + 210*q*counts[a] + sums[a] + sum(p for p in (2, 3, 5, 7) if p <= x) - (x > 0)

    levels = [p for p in range(11, R + 1) if bits[p]]
    old_count = sum(p <= OLD_R for p in levels)
    assert old_count == 198
    terminals = set()

    @cache
    def rough(j, x):
        if j == 0:
            return wheel(x)
        p = levels[j - 1]
        if x < p*p:
            terminals.add(x)
            return prefix[x]
        return rough(j - 1, x) - p * (rough(j - 1, x // p) - prefix[p - 1])

    branches = [rough(j, N // p) for j, p in enumerate(levels)]
    values = [wheel(N)]
    for p, branch in zip(levels, branches):
        values.append(values[-1] - p * (branch - prefix[p - 1]))
    assert values[-1] == rough(len(levels), N) and max(terminals) <= 1216847

    namespace = f"{NS}.SixthRough"
    opens = ["RoughRecursion FifthRough"]
    sections = []
    for j, p in enumerate(levels[old_count:], old_count):
        i = j + 1
        term = f"q{j} v - {p} * (q{j} (v / {p}) - {prefix[p-1]})"
        sections.append(f"""def l{i} : List ℕ := {p} :: l{j}
def q{i} (v : ℕ) : ℕ := if v < {p*p} then read v else {term}

private theorem prefix{i} : read {p-1} = {prefix[p-1]} := by fourth_kernel_rfl

theorem sound{i} (v : ℕ) : q{i} v = eval read l{i} v := by
  change (if v < {p*p} then read v else {term}) =
    (if v < {p*p} then read v else eval read l{j} v - {p} * (eval read l{j} (v / {p}) - read {p-1}))
  rw [← sound{j} v, ← sound{j} (v / {p}), prefix{i}]

""")
    sections.append(f"theorem levels_ok : descending {R-7} = l{len(levels)} := by\n"
                    f"  have h{OLD_R-7} : descending {OLD_R-7} = l{old_count} := FifthRough.levels_ok\n")
    for x in range(OLD_R + 1, R + 1):
        step = "add_prime_level" if bits[x] else "add_composite_level"
        neg = "" if bits[x] else "¬ "
        sections.append(f"  have h{x-7} := FourthRough.{step} h{x-8} (by decide : {neg}({x} : ℕ).Prime)\n")
    sections.append(f"  exact h{R-7}\n\n#print axioms sound{len(levels)}\n#print axioms levels_ok\n")
    write("SixthRoughLevels", module(["FifthRoughCorrect"], namespace, "".join(sections), opens))

    names = []
    for part, first in enumerate(range(0, len(levels), 28)):
        stop = min(first + 28, len(levels))
        lines = [f"private theorem branch{j} : q{j} {N//levels[j]} = {branches[j]} := by fourth_kernel_rfl\n"
                 for j in range(first, stop)]
        lines.append(f"\ntheorem part{part:02d} (s{first} : q{first} {N} = {values[first]}) :\n"
                     f"    q{stop} {N} = {values[stop]} := by\n")
        for j in range(first, stop):
            p = levels[j]
            lines.append(f"  have s{j+1} : q{j+1} {N} = {values[j+1]} := by\n"
                         f"    have rhs : q{j} ({N} / {p}) = {branches[j]} := branch{j}\n"
                         f"    simpa only [q{j+1}, if_neg (by decide : ¬ {N} < {p*p}), s{j}, rhs] using\n"
                         f"      (show ({values[j]} : ℕ) - {p} * ({branches[j]} - {prefix[p-1]}) = {values[j+1]} by decide)\n")
        lines.append(f"  exact s{stop}\n\n#print axioms part{part:02d}\n")
        name = f"SixthRoughPart{part:02d}"
        write(name, module(["SixthRoughLevels"], namespace, "".join(lines), opens))
        names.append(name)
    join = [f"theorem sifted : LegendreSieve.S {N} {R+1} = {values[-1]} := by\n"
            f"  have s0 : q0 {N} = {values[0]} := by fourth_kernel_rfl\n"]
    join += [f"  have s{i+1} := part{i:02d} s{i}\n" for i in range(len(names))]
    join.append(f"  have model := sifted_eq {N} {R-7}\n  rw [SixthRough.levels_ok] at model\n"
                f"  exact model.symm.trans ((sound{len(levels)} {N}).symm.trans s{len(names)})\n"
                "\n#print axioms sifted\n")
    numeric = bundle("SixthRoughNumeric", "SixthRoughLevels", names)
    write("SixthSifted", module([numeric], namespace, "".join(join), opens))
    details = dict(rough_levels=len(levels), reused_levels=old_count, rough_states=rough.cache_info().currsize,
                   rough_terminals=len(terminals), largest_rough_terminal=max(terminals))
    return ["SixthRoughLevels", numeric, "SixthSifted"], values[-1], details


def prime_table(bits, prefix):
    write("SixthRows", row_source(R, "SixthRows"))
    sections = ["abbrev read0 := FifthPrimeTable.read\n\n"
                f"theorem read0_ok {{x : ℕ}} (hi : x ≤ {OLD_CAP}) : read0 x = primePrefix x :=\n"
                "  FifthPrimeTable.read_correct hi\n\n"]
    for i, base in enumerate(range(OLD_CAP, CAP, MAX_BLOCK), 1):
        end = min(base + MAX_BLOCK, CAP)
        width = end - base
        slots = width // STRIDE
        packed = sum(prefix[base + k * STRIDE] << (40*k) for k in range(slots + 1))
        sections.append(f"""private def mask{i} : ℕ := {mask_literal(bits[base+1:end+1])}
private def packed{i} : ℕ := {packed:#x}

private theorem mask{i}_ok : mask{i} = lowBits (compositeMask ({base}+1) (rows {width})) {width} := by
  fourth_kernel_rfl

private theorem table{i}_ok : check {base} {STRIDE} 7 {slots} mask{i} packed{i} = true := by
  fourth_kernel_rfl

private theorem anchor{i} : primes ({base} : ℤ) = digit packed{i} 0 := by
  have eq : read{i-1} {base} = primePrefix {base} := read{i-1}_ok (by decide)
  have oldVal : read{i-1} {base} = {prefix[base]} := by fourth_kernel_rfl
  have newVal : digit packed{i} 0 = {prefix[base]} := by fourth_kernel_rfl
  calc
    primes ({base} : ℤ) = (primePrefix {base} : ℤ) := (cast_primePrefix {base}).symm
    _ = (read{i-1} {base} : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) eq.symm
    _ = (digit packed{i} 0 : ℤ) := by rw [oldVal, newVal]

def read{i} (x : ℕ) : ℕ :=
  if x ≤ {base} then read{i-1} x else value {base} {STRIDE} 7 mask{i} packed{i} x

theorem read{i}_ok {{x : ℕ}} (hi : x ≤ {end}) : read{i} x = primePrefix x := by
  unfold read{i}
  split
  next small => exact read{i-1}_ok small
  next big =>
    have sum := value_sound (rows_ok {width}) (by decide : {R} ≤ {base}) (by decide)
      (by decide) mask{i}_ok (by decide) (by decide) (by decide) anchor{i} table{i}_ok (by omega) hi
    exact_mod_cast sum.symm.trans (cast_primePrefix x).symm

""")
    sections.append(f"abbrev read := read{i}\n\ntheorem read_correct {{x : ℕ}} (hi : x ≤ {CAP}) : read x = primePrefix x :=\n"
                    f"  read{i}_ok hi\n\n#print axioms read_correct\n")
    text = module(["SixthRows", "FifthPrimeTable"], f"{NS}.SixthPrimeTable", "".join(sections),
                  ["BitSieve BitSieve.Certified.SixthRows FourthPrefixTable Progress FourthMeissel"])
    write("SixthPrimeTable", text)
    return ["SixthRows", "SixthPrimeTable"]


def semiprime_modules(bits, prefix):
    first, stop = R + 1, ROOT + 1
    shift, width = first - 1104, stop - first
    namespace = f"{NS}.SixthSemiprime"
    core = f"""def mask : ℕ := {mask_literal(bits[first:stop])}

private theorem mask_ok : mask = lowBits (FourthSmallBand001.mask >>> {shift}) {width} := by
  fourth_kernel_rfl

private theorem bit_ok {{p : ℕ}} (lo : {R} < p) (hi : p ≤ {ROOT}) :
    mask.testBit (p - {first}) = false ↔ p.Prime := by
  rw [mask_ok]
  have checked := mask_segment_prime_iff (a := 1103) (offset := {shift}) (k := {width})
    (rows_ok 262144) (by decide) (by decide) (by decide) FourthSmallBand001.mask_ok (by decide)
    (show p - {first} < {width} by omega)
  simpa only [show 1103 + {shift} + 1 + (p - {first}) = p by omega] using checked

def computed (a b : ℕ) : ℕ := evalSlice {N} {R} mask SixthPrimeTable.read a b

theorem add {{a b c l r n : ℕ}} (ab : a ≤ b) (bc : b ≤ c)
    (left : computed a b = l) (right : computed b c = r) (total : l + r = n) : computed a c = n :=
  (slice_join ab bc).trans ((congrArg₂ (· + ·) left right).trans total)

theorem computed_sound : computed {first} {stop} = semiprimeSum {N} {R} := by
  have root : ({N} : ℕ).sqrt = {ROOT} := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  apply evalSemiprimes_sound (show {stop} = ({N} : ℕ).sqrt + 1 by rw [root])
  · intro p hp hs
    exact bit_ok hp (by omega)
  · intro p hp hs
    exact SixthPrimeTable.read_correct (by omega)
  · intro p hp hs
    have up : {N} / p ≤ {CAP} := calc
      _ ≤ {N} / {first} := Nat.div_le_div_left hp (by decide)
      _ ≤ _ := by decide
    exact SixthPrimeTable.read_correct up

#print axioms computed_sound
"""
    write("SixthSemiprimeCore", module(["SixthPrimeTable", "FourthSemiprimeEval"], namespace, core,
                                       ["FourthMeissel BitSieve BitSieve.Certified.FourthCubeRows"]))

    def join(parts):
        lines = [f"  have s0 := {parts[0][3]}\n"]
        total = parts[0][2]
        for j, (a, b, weight, lemma) in enumerate(parts[1:], 1):
            total += weight
            lines.append(f"  have s{j} : computed {parts[0][0]} {b} = {total} :=\n"
                         f"    add (b := {a}) (by decide) (by decide) s{j-1} {lemma} (by decide)\n")
        lines.append(f"  exact s{len(parts)-1}\n")
        return "".join(lines), total

    names, parts = [], []
    for i, a in enumerate(range(first, stop, 8192)):
        b = min(a + 8192, stop)
        spans, lines = [], []
        for l in range(a, b, 256):
            u = min(l + 256, b)
            m = sum(p * (prefix[N//p]-prefix[p-1]) for p in range(l, u) if bits[p])
            lemma = f"computed{l}"
            spans.append((l, u, m, lemma))
            lines.append(f"private theorem {lemma} : computed {l} {u} = {m} := by fourth_kernel_rfl\n")
        code, total = join(spans)
        lemma = f"part{i:02d}"
        lines.append(f"\ntheorem {lemma} : computed {a} {b} = {total} := by\n{code}\n#print axioms {lemma}\n")
        name = f"SixthSemiPart{i:02d}"
        write(name, module(["SixthSemiprimeCore"], namespace, "".join(lines)))
        names.append(name)
        parts.append((a, b, total, lemma))
    code, total = join(parts)
    body = f"""private theorem numeric : computed {first} {stop} = {total} := by
{code}
theorem corrected : FourthMeissel.semiprimeSum {N} {R} = {total} := computed_sound.symm.trans numeric

#print axioms corrected
"""
    numeric = bundle("SixthSemiNumeric", "SixthSemiprimeCore", names)
    write("SixthSemiprimes", module([numeric], namespace, body))
    return ["SixthSemiprimeCore", numeric, "SixthSemiprimes"], total


def final_source(result):
    return module(["SixthSifted", "SixthSemiprimes", "SixthPrimality", "ContinuarDepoisDoEncontro",
                   "PotenciasPrimasNaJanela"], f"{NS}.LowerFactors.Range.AfterSixth", f"""
theorem terminal_prime : ({N} : ℕ).Prime := SixthPrimality.terminal_prime

theorem sixth_prime_sum : primes ({N} : ℤ) = {result} := by
  have part := FourthMeissel.meissel (v := {N}) (r := {R}) (by decide)
  rw [SixthRough.sifted, SixthSemiprime.corrected] at part
  have eq : FourthMeissel.primePrefix {N} = {result} := by omega
  exact (FourthMeissel.cast_primePrefix {N}).symm.trans (by exact_mod_cast eq)

theorem terminal_step : primes ({N} : ℤ) = primes ({N-1} : ℤ) + {N} := by
  change primes ((({N-1} : ℕ) + 1 : ℕ) : ℤ) = primes ((({N-1} : ℕ)) : ℤ) + {N}
  rw [TerminalPrimePower.primes_eq_sum_primesLE, TerminalPrimePower.primes_eq_sum_primesLE,
    Nat.primesLE_succ, if_pos terminal_prime, Finset.sum_insert (Nat.notMem_primesLE _), add_comm]
  rfl

theorem sixth_bracket : primes ({N-1} : ℤ) = {result-N} ∧ primes ({N} : ℤ) = {result} :=
  ⟨by linarith only [terminal_step, sixth_prime_sum], sixth_prime_sum⟩

theorem sixth_triangle : total (646460121 : ℤ) = {Y} := by
  have double := twice_total 646460121
  norm_num at double
  omega

theorem sixth_crossing : primes ({N-1} : ℤ) < total (646460121 : ℤ) ∧
    total (646460121 : ℤ) < primes ({N} : ℤ) := by
  rw [sixth_bracket.1, sixth_bracket.2, sixth_triangle]
  decide

theorem sixth_excess : primes ({N} : ℤ) - total (646460121 : ℤ) = {result-Y} := by
  calc
    _ = ({result} : ℤ) - {Y} := congrArg₂ (· - ·) sixth_prime_sum sixth_triangle
    _ = {result-Y} := by decide

theorem sixth_skipped : ({Y} : ℤ) ∉ primeSums := by
  apply AfterFirst.strict_prime_gap (n := {N-1})
  · rw [← sixth_triangle]; exact sixth_crossing.1
  · change ({Y} : ℤ) < primes {N}
    rw [← sixth_triangle]; exact sixth_crossing.2

#print axioms terminal_prime
#print axioms sixth_prime_sum
#print axioms sixth_bracket
#print axioms sixth_crossing
#print axioms sixth_excess
#print axioms sixth_skipped
""", ["Progress"])


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--primesum", type=Path)
    args = p.parse_args()
    assert R**3 <= N < (R + 1)**3 and CAP + 1 <= (R + 1)**2
    bits = bytearray(b"\x01") * (CAP + 1)
    bits[:2] = b"\0\0"
    for q in range(2, isqrt(CAP) + 1):
        if bits[q]:
            bits[q*q::q] = bytes((CAP - q*q) // q + 1)
    prefix = list(accumulate(i if prime else 0 for i, prime in enumerate(bits)))
    assert prefix[CAP] < 2**40

    write("SixthPrimality", primality_source())
    rough, sifted, details = rough_modules(bits, prefix)
    table = prime_table(bits, prefix)
    semiprimes, secondary = semiprime_modules(bits, prefix)
    result = sifted - secondary
    assert result - N < Y < result and Y == 646460121*646460122//2
    controls = {}
    if args.primesum:
        exe = args.primesum.resolve(strict=True)
        for cut, expected in ((N - 1, result - N), (N, result), (CAP, prefix[CAP])):
            controls[cut] = {method: prime_sum(exe, cut, method)
                             for method in ("--deleglise_rivat", "--lmo")}
            assert set(controls[cut].values()) == {expected}
    write("SixthUpper", final_source(result))
    record = dict(cutoff=N, radius=R, sqrt=ROOT, triangular_index=646460121, triangular_candidate=Y,
                  preceding_prime_sum=result - N, prime_sum=result, excess=result - Y, sifted=sifted,
                  semiprime_correction=secondary, added_oracle_positions=CAP - OLD_CAP,
                  semiprime_oracle_cap=CAP, **details, primesum_controls=controls,
                  modules=["SixthPrimality", *table, *rough, *semiprimes, "SixthUpper"])
    (HERE / "manifest.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
