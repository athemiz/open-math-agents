"""Independent dyadic norm enumeration by CRT roots and continued fractions."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import product
from json import dumps, loads
from math import gcd, isqrt, prod
from pathlib import Path
import subprocess
from time import monotonic


SCALE = 10**14
COVERED_CUTOFF = 36 * 10**12
AXLER_FROM = 905_238_547


def logarithm_mantissa_floor(numerator, denominator):
    """Return an integer floor bound for SCALE times ln(numerator/denominator)."""
    assert denominator <= numerator <= 2 * denominator
    x = SCALE * (numerator - denominator) // (numerator + denominator)
    power = x
    square = x * x
    result = 0
    for j in range(12):
        result += 2 * power // (2*j + 1)
        power = power * square // SCALE**2
    return result


LN2_LOW = logarithm_mantissa_floor(2, 1)
LOG_MANTISSA_ERROR = 256


def logarithm_bounds(n):
    bits = n.bit_length() - 1
    low = bits * LN2_LOW + logarithm_mantissa_floor(n, 1 << bits)
    return low, low + (bits + 1) * LOG_MANTISSA_ERROR


def axler_boundary(log_scaled, numerator_c):
    # F(v) = 1/v + 1/(2v²) + 1/(2v³) + (numerator_c/40)/v⁴.
    w = log_scaled
    v = SCALE
    return 40*v*w**3 + 20*v**2*w**2 + 20*v**3*w + numerator_c*v**4, 40*w**4


def axler_accepts(b, t):
    assert b >= AXLER_FROM
    numerator = (b-t) * (b+t+1)
    denominator = b*b
    low_log, high_log = logarithm_bounds(b)
    low_num, low_den = axler_boundary(high_log, 12)
    high_num, high_den = axler_boundary(low_log, 53)
    return low_num*denominator < low_den*numerator and high_den*numerator < high_num*denominator


def half_crt_roots(modulus, prime_powers, reference_root):
    """One root from each pair ±r. The first prime-power sign stays positive."""
    if not prime_powers:
        assert modulus == 1
        return
    root = reference_root % modulus
    yield root
    increments = []
    for power in prime_powers[1:]:
        other = modulus // power
        # Add this residue to flip that sign from positive to negative.
        increment = (-2 * (root % power) * pow(other, -1, power)) % power * other
        increments.append(increment)
    for i in range(1, 1 << len(increments)):
        toggle = i & -i
        increment = increments[toggle.bit_length() - 1]
        if i & (toggle << 1):
            root -= increment
            if root < 0:
                root += modulus
        else:
            root += increment
            if root >= modulus:
                root -= modulus
        yield root


def cone_pairs(number, factors, reference_root):
    """Enumerate all (u,z) with u²-2z²=number and u>3z>0, z even."""
    factor_powers = tuple(Counter(factors).items())
    choices = [range(multiplicity//2 + 1) for _, multiplicity in factor_powers]
    for exponents in product(*choices):
        divisor = prod(p**a for (p, _), a in zip(factor_powers, exponents))
        prime_powers = [
            p**(multiplicity - 2*a)
            for (p, multiplicity), a in zip(factor_powers, exponents)
            if multiplicity > 2*a
        ]
        modulus = number // (divisor * divisor)
        assert prod(prime_powers) == modulus
        # A square modulus of 1 permits z'=0 only in this cone.
        if modulus == 1:
            continue
        smallest_u = isqrt(modulus) + 1
        largest_u = isqrt((9*modulus-1)//7)
        greatest_z = isqrt((modulus-1)//7)
        for root in half_crt_roots(modulus, prime_powers, reference_root):
            # The Euclidean remainder is |root*q - modulus*p| for the
            # corresponding convergent p/q. Conjugating ±root fixes the abs.
            old_r, remainder = modulus, root
            old_q, denominator = 0, 1
            while remainder >= smallest_u and denominator <= greatest_z:
                if (remainder <= largest_u and denominator % 2 == 0
                        and 3*denominator < remainder
                        and remainder*remainder - 2*denominator*denominator == modulus):
                    yield remainder*divisor, denominator*divisor
                quotient, new_r = divmod(old_r, remainder)
                old_r, remainder = remainder, new_r
                old_q, denominator = denominator, old_q + quotient*denominator


def dyadic_roots(e, factors):
    number = (1 << (e+3)) + 1
    assert prod(factors) == number and all(p % 8 == 1 for p in factors)
    v = 1 << ((e+3)//4)
    root = (v*v+1) * pow(v, -1, number) % number
    assert (root*root-2) % number == 0
    return number, root


def classify(e, factors):
    number, root = dyadic_roots(e, factors)
    close, covered, angular, gcd_cases = 0, 0, 0, Counter()
    survivors = []
    seen = set()
    for u, z in cone_pairs(number, factors, root):
        close += 1
        assert u % 2 == 1 and z % 2 == 0 and (u, z) not in seen
        seen.add((u, z))
        b, t = (u+2*z-1)//2, (u+z-1)//2
        assert 0 < t < b and t*(t+1) - b*(b+1)//2 == 1 << e
        covered += b <= COVERED_CUTOFF
        angular += u <= (e+3)*z <= 2*u
        gcd_cases[gcd(u,z)] += 1
        if axler_accepts(b, t):
            survivors.append([b, t])
    return {
        "exponent": e,
        "positive_small_coordinates": close,
        "pairs_within_continuous_coverage": covered,
        "in_angular_band": angular,
        "coordinate_gcd_counts": dict(sorted(gcd_cases.items())),
        "candidates": sorted(survivors),
    }


def direct_cone(number):
    answer = set()
    for z in range(2, isqrt((number-1)//7)+1, 2):
        u = isqrt(number + 2*z*z)
        if u*u == number + 2*z*z:
            answer.add((u, z))
    return answer


def small_factorization(number):
    factors = []
    trial = 3
    while trial * trial <= number:
        while number % trial == 0:
            factors.append(trial)
            number //= trial
        trial += 2
    if number > 1:
        factors.append(number)
    return factors


def controls():
    for e in (1, 5, 9, 13, 17, 21, 25, 29):
        factors = small_factorization((1 << (e+3)) + 1)
        number, root = dyadic_roots(e, factors)
        actual = list(cone_pairs(number, factors, root))
        assert len(set(actual)) == len(actual) and set(actual) == direct_cone(number)
    # Include a positive solution with nontrivial coordinate gcd in a small cone.
    # The primitive (17,2) has norm 281, and multiplication by 17 gives norm 17²*281.
    factors = [17, 17, 281]
    number = prod(factors)
    root = next(r for r in range(281) if r*r % 281 == 2)
    root = next(root+281*j for j in range(17**2) if (root+281*j)**2 % (17**2) == 2)
    actual = list(cone_pairs(number, factors, root))
    assert len(set(actual)) == len(actual) and set(actual) == direct_cone(number)
    assert (17*17, 2*17) in actual


def certified_primes(table, exponents, executable):
    factors = sorted({p for e in exponents for p in table[str(e+3)]})
    source = "default(parisizemax, 1000000000);\ncertified=0;\n"
    source += "".join(f'if(isprime({p}),certified++,error("composite table entry"));\n' for p in factors)
    source += 'print("certified-prime-count=",certified);\nquit\n'
    result = subprocess.run([str(executable.resolve()), "-q"], input=source,
                            capture_output=True, text=True, check=True)
    errors = [line for line in result.stderr.splitlines() if line.strip()
              and not line.strip().startswith(("***   Warning: new maximum stack size",
                                               "*** isprime: Warning: increasing stack size"))]
    if errors or result.stdout.strip() != f"certified-prime-count={len(factors)}":
        raise RuntimeError(f"unexpected PARI response\n{result.stdout}\n{result.stderr}")
    return len(factors)


def read_table(path):
    source = path.read_bytes()
    parsed = loads(source)
    return parsed.get("table2+_data", parsed), sha256(source).hexdigest()


def compare_counts(records, files, key, require_coverage):
    others = {}
    for path in files:
        for record in loads(path.read_bytes()):
            e = record["exponent"]
            assert e not in others, f"duplicate comparison record for e={e}"
            others[e] = record
    matched = 0
    for record in records:
        e = record["exponent"]
        if e not in others and not require_coverage:
            continue
        other = others[e]
        assert record[key] == other[key], f"different {key} count at e={e}"
        # The other programs apply the separate continuous endpoint cutoff.
        above_coverage = [pair for pair in record["candidates"] if pair[0] > COVERED_CUTOFF]
        assert above_coverage == sorted(other["candidates"]), f"different candidates at e={e}"
        matched += 1
    assert matched, "no comparable records"
    print(f"Compared {key} and candidates at {matched} exponents", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("--first", type=int, default=89)
    parser.add_argument("--last", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--supplement", type=Path, help="extra factor-table JSON")
    parser.add_argument("--certify", type=Path, help="certify the prime factors via this GP executable")
    parser.add_argument("--certify-only", action="store_true")
    parser.add_argument("--compare-cone", type=Path, action="append", default=[])
    parser.add_argument("--compare-angular", type=Path, action="append", default=[])
    args = parser.parse_args()
    assert __debug__, "run with assertions enabled"
    assert 89 <= args.first <= args.last and args.first % 4 == args.last % 4 == 1
    table, table_hash = read_table(args.table)
    exponents = range(args.first, args.last+1, 4)
    controls()
    result = {"method": "CRT square roots and convergents",
              "cunningham_table_sha256": table_hash,
              "first": args.first, "requested_last": args.last, "records": []}
    if args.supplement:
        supplemental, supplemental_hash = read_table(args.supplement)
        for k, factors in supplemental.items():
            assert k not in table or Counter(table[k]) == Counter(factors), f"overlap conflict at k={k}"
        table.update(supplemental)
        result["supplement_sha256"] = supplemental_hash
    if args.certify is not None:
        result["factors_certified_by_pari_isprime"] = certified_primes(table, exponents, args.certify)
        print(f"Certified {result['factors_certified_by_pari_isprime']} distinct table primes", flush=True)
    if args.certify_only:
        assert args.certify is not None
        args.output.write_text(dumps(result, indent=2)+"\n", encoding="utf8")
        return
    start = monotonic()
    for e in exponents:
        record = classify(e, table[str(e+3)])
        result["records"].append(record)
        result["completed_through"] = e
        if (e-args.first) % 40 == 0 or e == args.last or record["candidates"]:
            args.output.write_text(dumps(result, indent=2)+"\n", encoding="utf8")
            print(f"Through e={e}, {monotonic()-start:.1f}s, "
                  f"{sum(x['positive_small_coordinates'] for x in result['records'])} cone pairs, "
                  f"{sum(len(x['candidates']) for x in result['records'])} candidates", flush=True)
            for candidate in record["candidates"]:
                print(f"e={e}, (B,t)={candidate}", flush=True)
    if args.compare_cone:
        compare_counts(result["records"], args.compare_cone, "positive_small_coordinates", True)
    if args.compare_angular:
        compare_counts(result["records"], args.compare_angular, "in_angular_band", False)


if __name__ == "__main__":
    main()
