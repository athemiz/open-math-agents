"""Generate equivalent aggregate and per-prime checks of one lower window."""

from argparse import ArgumentParser
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
WORK = HERE.parent
OUTPUTS = WORK.parent / "outputs"
sys.path.insert(0, str(OUTPUTS))
from generate_lower_factor_certificate import guide_digit, encode_gaps

A = 663_430_730
PA = 11_114_822_740_984_434
MACRO = 131_072
START = 8_192
STOP = 40_960
WIDTH = 512
NS = "OMA.S_mo_212985.LowerBlockKernel"
OPEN = "open Progress LowerFactors BitSieve BitSieve.Certified.LocalPrimeMassRows"


def triangular(n):
    return n * (n + 1) // 2


def sieve():
    flags = bytearray(b"\x01") * (MACRO+1)
    flags[0] = 0
    trial = bytearray(b"\x01") * (isqrt(A + MACRO) + 1)
    trial[:2] = b"\0\0"
    for q in range(2, len(trial)):
        if trial[q]:
            if q*q < len(trial):
                trial[q*q::q] = bytes((len(trial)-1-q*q)//q+1)
            first = (-A) % q or q
            if first <= MACRO:
                flags[first::q] = bytes((MACRO-first)//q+1)
    return flags


def numbers(prefix, offset, width):
    b = A + offset
    end = b + width
    before, after = prefix[offset], prefix[offset+width]
    c = triangular(b) - before
    t = (isqrt(8*c+1)-1)//2
    t += triangular(t) < c
    r = triangular(t) - c
    k = (after-before)//b
    m = (triangular(end)-triangular(b)-(after-before))//b
    assert k+m == width and 0 <= r < t < b
    d = m*(b-t+k)//t
    lo, hi = m*k, (b-t)-(m*d+triangular(d))
    safe = all(lo < (r+e*t)%(b-t) < hi for e in range(d+1))
    return b, end, before, after, t, r, m, k, d, safe


def sharp_reject(data):
    """Numerical comparison using an aggregate's exact two-sided envelope."""
    b, end, before, after, t, r, m, k, d_max, _ = data
    g = b-t
    if m*k >= g-d_max:
        return False
    full = triangular(end)-triangular(b)-(after-before)-m*b-triangular(m)
    assert 0 <= full <= m*k and m > 0
    a, tail = divmod(full, m)
    for d in range(d_max+1):
        rank, residual = divmod(r+d*t+triangular(d), g-d)
        if 0 < rank <= m:
            suffix = m-rank
            if max(0, full-suffix*k) <= residual <= rank*a+max(0, tail-suffix):
                return False
    return True


def write(name, imports, body):
    data = "".join(f"import {i}\n" for i in imports) + f"""
namespace {NS}

{OPEN}

set_option maxRecDepth 160000
set_option maxHeartbeats 0

{body}
end {NS}
"""
    path = HERE / (name+".lean")
    source = data.encode("utf-8")
    path.write_bytes(source)
    return sha256(source).hexdigest()


def mask_mass(offset, width, delta, name):
    start, end = A + offset, A + offset + width
    return f"""theorem {name} : primes ({end} : ℤ) = primes ({start} : ℤ) + {delta} :=
  aggregate_segment (a := {A}) (offset := {offset}) (k := {width}) (depth := {(width-1).bit_length()})
    (macroMask := pilot_mask) (subMask := lowBits (pilot_mask >>> {offset}) {width})
    (rows_ok {MACRO}) (by decide) (by decide) (by decide) pilot_mask_ok
    (by decide) (by decide) rfl (by fourth_kernel_rfl)

"""


def main():
    cli = ArgumentParser(description=__doc__)
    cli.parse_args()
    flags = sieve()
    prefix = [PA]
    for i in range(1, len(flags)):
        prefix.append(prefix[-1] + (A+i if flags[i] else 0))
    for i in range(START+1, STOP+1):
        if not flags[i]:
            discriminant = 8*(triangular(A+i)-prefix[i])+1
            assert isqrt(discriminant)**2 != discriminant
    hashes = {}
    t0, n0, P0 = A + START, A + STOP, prefix[START]
    mask = bytearray((MACRO+7)//8)
    for i, is_prime in enumerate(flags[1:]):
        if not is_prime:
            mask[i//8] |= 1 << (i%8)
    common = f"""def pilot_mask : ℕ := {int.from_bytes(mask, 'little'):#x}

theorem pilot_mask_ok : pilot_mask = lowBits (compositeMask ({A}+1) (rows {MACRO})) {MACRO} := by
  fourth_kernel_rfl

""" + mask_mass(0, START, P0-PA, "prefix_to_start") + f"""
theorem pilot_start : State {t0} {t0} {P0} := by
  refine ⟨?_, ?_⟩
  · change primes ({t0} : ℤ) = {P0}
    rw [prefix_to_start, LowerSixthEndpoint.prime_sum]
    decide
  · intro b lo hi
    omega

#print axioms pilot_start
"""
    hashes["BlockAnchor"] = write("BlockAnchor", ["BlockReject", "SomaDaMascaraPrima", "LocalPrimeMassRows",
                                                 "LowerSixthEndpoint", "FastFourthKernel"], common)
    data = []
    for offset in range(START, STOP, WIDTH):
        b, end, before, after, t, r, m, k, d, safe = numbers(prefix, offset, WIDTH)
        assert safe and k == sum(flags[offset+1:offset+WIDTH+1])
        data.append([b, end, before, after, t, r, m, k, d])
    body = []
    for b, end, before, after, t, r, m, k, d in data:
        body.append(mask_mass(b-A, WIDTH, after-before, f"mass{end}"))
        body.append(f"""private theorem step{end} (old : State {t0} {b} {before}) : State {t0} {end} {after} := by
  have known : primes ({end} : ℤ) = {after} := by
    calc
      _ = primes ({b} : ℤ) + {after-before} := mass{end}
      _ = ({before} : ℤ) + {after-before} := congrArg (fun x : ℤ => x + {after-before}) old.known
      _ = {after} := by decide
  exact extend_aggregate (W := {WIDTH}) (t := {t}) (M := {m}) (K := {k}) (D := {d}) (r := {r}) old known
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by fourth_kernel_rfl)

""")
    body.append(f"theorem aggregate_scan : State {t0} {n0} {prefix[STOP]} := by\n  have h := pilot_start\n")
    body.extend(f"  have h := step{end} h\n" for _, end, *_ in data)
    body.append("  exact h\n\n#print axioms aggregate_scan\n")
    hashes["BlockWindow"] = write("BlockWindow", ["BlockAnchor"], "".join(body))

    factor_tests, body, ends = 0, [], []
    for offset in range(START, STOP, 8192):
        b, end = A+offset, A+offset+8192
        before, after = prefix[offset], prefix[offset+8192]
        primes = [b+k for k in range(1, 8193) if flags[offset+k]]
        guide, at, sum_ = bytearray(), b, before
        for nxt in [*primes, end+1]:
            digit, tests = guide_digit(at, nxt-at-1, sum_)
            guide.extend(digit.to_bytes(4, "little"))
            factor_tests += tests
            at, sum_ = nxt, sum_ + nxt
        assert sum_ == after + end+1
        ends.append(end)
        body.append(f"""private def gaps{end} : ℕ := {encode_gaps(primes, b):#x}
private def guide{end} : ℕ := {int.from_bytes(guide, 'little'):#x}

private theorem step{end} (old : State {t0} {b} {before}) : State {t0} {end} {after} := by
  have bits : gapMask {len(primes)} gaps{end} = gapPrimeSlice pilot_mask {offset} 8192 := by
    fourth_kernel_rfl
  exact LowerFactors.extend (a := {A}) (offset := {offset}) (k := 8192) (guide := guide{end})
    (rows_ok {MACRO}) (by decide) (by decide) (by decide) pilot_mask_ok (by decide)
    old bits (by fourth_kernel_rfl)

""")
    body.append(f"theorem factor_scan : State {t0} {n0} {prefix[STOP]} := by\n  have h := pilot_start\n")
    body.extend(f"  have h := step{end} h\n" for end in ends)
    body.append("  exact h\n\n#print axioms factor_scan\n")
    hashes["BlockFactorBench"] = write("BlockFactorBench", ["BlockAnchor"], "".join(body))
    resolution = {}
    for width in (256, 512, 1024, 2048, 4096, 8192):
        all_ = [numbers(prefix, k, width) for k in range(0, MACRO, width)]
        resolution[width] = dict(total=len(all_), clear=sum(x[-1] for x in all_),
                                 clear_with_exact_envelope=sum(sharp_reject(x) for x in all_))
    manifest = dict(start=t0, finish=n0, starting_prime_sum=P0, final_prime_sum=prefix[STOP],
                    primes=sum(flags[START+1:STOP+1]), direct_nonprime_cutoffs=STOP-START-sum(flags[START+1:STOP+1]),
                    blocks=len(data), block_width=WIDTH, residue_tests=sum(x[-1]+1 for x in data),
                    factor_candidates=factor_tests, resolution=resolution, sources_sha256=hashes)
    (HERE/"manifest.json").write_text(json.dumps(manifest, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
