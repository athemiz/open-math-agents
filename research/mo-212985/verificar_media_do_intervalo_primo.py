"""Check midpoint residues using consecutive primes at the actual prefix cuts."""

import argparse
import json
from bisect import bisect_right
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
from subprocess import check_output


def triangle(n):
    return n * (n + 1) // 2


def is_prime(n):
    if n == 2:
        return True
    if n < 2 or n % 2 == 0:
        return False
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def first_prime_after(n):
    if n < 2:
        return 2
    r = (n + 1) | 1
    while not is_prime(r):
        r += 2
    return r


def check_agreement(executable, flags):
    @lru_cache(maxsize=None)
    def evaluate(n):
        values = [int(check_output([str(executable), str(n), flag, "-t1"])) for flag in flags]
        assert len(set(values)) == 1, (executable, n, values)
        return values[0]

    return evaluate


def midpoint_record(B, p, Y, U, m, r):
    S = Y - U
    assert m >= 1 and B < r <= p and (p + r) % 2 == 0
    M = (p + r) // 2
    K = m * M - S
    g = gcd(S, m)
    A, d = S // g, m // g
    k = K // g
    floor_mean, rem = divmod(S, m)
    X, Z = 2 * A - d * p, d * (p + r) - 2 * A
    assert k == d * M - A and gcd(K, m) == g
    assert gcd(A, k) == gcd(A, M)
    assert X + Z == d * r and Z == 2 * k
    hypotheses = r < p and m < r and K > 0 and X > 0
    if hypotheses:
        assert not (p * r) == gcd(p * r, S * K)
        assert gcd(X, Z) == gcd(2, d) * (r if K % r == 0 else 1)
        for q in (r, p):
            if K % q == 0:
                assert q <= k
    return dict(B=B, p=p, r=r, Y=Y, U=U, C_B=triangle(B) - U, m=m, S=S,
                M=M, K=K, A=A, d=d, k=k, X=X, Z=Z, floor_mean=floor_mean,
                mean_remainder=rem, hypotheses=hypotheses, S_mod_p=S % p, S_mod_r=S % r,
                K_mod_p=K % p, K_mod_r=K % r, endpoint_gcd=gcd(p * r, S * K))


def small_controls(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - p * p) // p + 1)
    primes = [p for p in range(limit + 1) if sieve[p]]
    prefix = [0]
    for p in primes:
        prefix.append(prefix[-1] + p)

    selected = {}
    B = 0
    for i, p in enumerate(primes, 1):
        Y = prefix[i]
        j = bisect_right(primes, B)
        while triangle(B) - prefix[j] < Y:
            B += 1
            j += sieve[B]
        if 1 < j < i - 1:
            r, U = primes[j], prefix[j]
            row = midpoint_record(B, p, Y, U, i - j, r)
            if row["hypotheses"]:
                witness = [key for key in ("S_mod_p", "S_mod_r", "K_mod_p", "K_mod_r")
                           if row[key] == 0]
                assert len(witness) <= 1
                selected.setdefault(witness[0] if witness else "no_endpoint_factor", row)
    return selected


def main():
    local = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primecount", type=Path, default=local / "primecount-9.1/primecount.exe")
    parser.add_argument("--primesum", type=Path, default=local / "primesum-1.8/primesum.exe")
    parser.add_argument("--input", type=Path, default=local / "auditoria_normas_a154587.json")
    parser.add_argument("--output", type=Path, default=local / "media_do_intervalo_primo.json")
    args = parser.parse_args()

    count_flags = ("--gourdon", "--deleglise-rivat")
    sum_flags = ("--deleglise_rivat", "--lmo")
    pi = check_agreement(args.primecount.resolve(), count_flags)
    P = check_agreement(args.primesum.resolve(), sum_flags)
    rows = []
    for old in json.loads(args.input.read_text(encoding="utf-8"))["rows"]:
        B, p, Y = (old[k] for k in ("B", "p", "Y"))
        U = P(B)
        assert U == old["U"] and P(p) == Y == triangle(B) - U
        assert is_prime(p) and not is_prime(B)
        t = (isqrt(8 * Y + 1) - 1) // 2
        triple = triangle(t) == Y
        if p <= B:
            assert p == 3 and B == 4 and U == Y and pi(p) == pi(B)
            rows.append(dict(B=B, p=p, Y=Y, U=U, m=0, triple=triple))
            continue
        m = pi(p) - pi(B)
        r = first_prime_after(B)
        assert pi(r) == pi(B) + 1 and pi(r - 1) == pi(B)
        row = midpoint_record(B, p, Y, U, m, r)
        row.update(triple=triple, twice_rank_offset=2 * (pi(row["floor_mean"]) - pi(B)) - m)
        if triple:
            assert (B, p, Y, r, m, row["K"], row["d"]) == (9, 11, 28, 11, 1, 0, 1)
        rows.append(row)

    controls_limit = 50_000
    controls = small_controls(controls_limit)
    report = dict(complete=True, prime_count_algorithms=count_flags, prime_sum_algorithms=sum_flags,
                  supplied_pair_count=len(rows), known_exact_pairs=rows,
                  canonical_cut_controls_limit=controls_limit, canonical_cut_controls=controls)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(len(rows), sorted(controls))


if __name__ == "__main__":
    main()
