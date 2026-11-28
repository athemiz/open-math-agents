"""Verify all positive entries of A154587 and audit their quadratic norm orbits."""

import argparse
from ast import literal_eval
from fractions import Fraction
from functools import cache
import json
from math import isqrt, prod
from pathlib import Path
from subprocess import check_output

from auditoria_normas_diadicas import log_integer, normalize


HERE = Path(__file__).resolve().parent
AXLER_FLOOR = 905_238_547
OEIS_SOURCE = "https://github.com/oeis/oeisdata/blob/main/seq/A154/A154587.seq"
OEIS_BLOB = "11af9d3d08d13cdb37131aa27a78c0497e9faab9"
REFERENCE = [
    (5, 3, 4),
    (28, 11, 9),
    (71208, 967, 414),
    (74139, 983, 423),
    (9260197734, 482593, 142511),
    (12374540078, 561199, 164637),
    (7574780746329, 15592813, 4031808),
    (11101148723618, 18991039, 4878612),
    (102581905748236, 59735051, 14793444),
    (3325997869054417, 357198967, 83961758),
    (2886018916559052244845, 388702976989, 77569266495),
    (46437379006448216748610, 1600816664717, 310800308114),
    (120197329614203475099994, 2597969646739, 499848655087),
]


def T(n):
    return n*(n+1)//2


@cache
def prime_sum(exe, n, algorithm):
    return int(check_output([str(exe), str(n), "-t1", algorithm], text=True))


def real_prefixes(exe):
    rows = []
    for y, p, b in REFERENCE:
        dr, lmo = "--deleglise_rivat", "--lmo"
        assert prime_sum(exe, p, dr) == prime_sum(exe, p, lmo) == y
        assert prime_sum(exe, p-1, dr) == y-p
        u = prime_sum(exe, b, dr)
        assert prime_sum(exe, b, lmo) == prime_sum(exe, b-1, dr) == u == T(b)-y
        assert T(b-1)-u == y-b < y
        s = y-u
        assert s >= 0
        rows.append(dict(Y=y, p=p, B=b, U=u, S=s, N=8*s+1))
        print(f"DR/LMO verified Y={y}, p={p}, B={b}", flush=True)
    return rows


def pari_orbits(exe, rows):
    data = repr([[r["p"], r["B"], r["N"]] for r in rows])
    gp = r"""
K = bnfinit(x^2-2);
if (!bnfcertify(K) || K.no != 1, error("Q(sqrt(2)) not certified"));
audit(a) = {
  my(p=a[1], b=a[2], N=a[3], F=factor(N), n=matsize(F)[1], sols, f);
  if (!isprime(p) || isprime(b), error("invalid prime/nonprime endpoints", p, b));
  for (i=1,n, if (!isprime(F[i,1]), error("uncertified factor", N, i)));
  sols=bnfisintnorm(K,N);
  f=vector(n,i,[F[i,1],F[i,2],kronecker(2,F[i,1])]);
  print([N,f,vector(#sols,i,[polcoef(sols[i],0),polcoef(sols[i],1)])]);
};
"""
    gp += f"data={data};\nfor (j=1,#data,audit(data[j]));\nquit();\n"
    raw = check_output([str(exe), "-q", "-f"], input=gp, text=True)
    parsed = [literal_eval(line) for line in raw.splitlines() if line.strip()]
    assert [e[0] for e in parsed] == [r["N"] for r in rows]
    return parsed


def axler_polynomial(w, c):
    return 1/w + 1/(2*w**2) + 1/(2*w**3) + c/w**4


def axler_window(b, required_u):
    assert b >= AXLER_FLOOR
    target = Fraction(2*required_u, b*b)
    for n in (16, 32, 64, 128):
        lo, hi = log_integer(b, n)
        if target <= axler_polynomial(hi, Fraction(3, 10)):
            return "lower_bound_rejects"
        if target >= axler_polynomial(lo, Fraction(53, 40)):
            return "upper_bound_rejects"
        if axler_polynomial(lo, Fraction(3, 10)) < target < axler_polynomial(hi, Fraction(53, 40)):
            return "within_axler_window"
    raise ArithmeticError(f"inconclusive exact log interval for {b}")


def cut_record(u, z, row, axler_cap):
    assert u%2 and z%2 == 0
    b, t = (u+2*z-1)//2, (u+z-1)//2
    assert 0 < t < b
    required = T(b)-T(t)
    assert 2*T(t)-T(b) == row["S"]
    if b < AXLER_FLOOR:
        obstruction = "below_axler_domain"
    elif b > axler_cap:
        obstruction = "upper_bound_tail_rejects"
    else:
        obstruction = axler_window(b, required)
    return dict(B=b, t=t, signed_B_offset=b-row["B"], U_required=required, axler=obstruction)


def classify(row, certificate):
    norm, factors, reps = certificate
    assert norm == row["N"] == prod(p**e for p, e, _ in factors)
    assert len({p for p, _, _ in factors}) == len(factors) and all(
        p%2 and e > 0 and k == (1 if p%8 in (1, 7) else -1) for p, e, k in factors)
    inert_odd = [[p, e] for p, e, k in factors if k == -1 and e%2]
    expected = 0 if inert_odd else prod(e+1 for _, e, k in factors if k == 1)
    reduced = sorted({normalize(u,z,norm) for u,z in reps})
    assert len(reps) == len(reduced) == expected

    s, true_b = row["S"], row["B"]
    # For b in Axler's domain, P(b)/T(b)<1/4 implies T(b)<2*S.
    axler_cap = max(0, (isqrt(max(1, 16*s-7))-1)//2)
    if true_b >= AXLER_FLOOR:
        assert true_b <= axler_cap and axler_window(true_b, row["U"]) == "within_axler_window"
    cap = max(true_b, axler_cap)
    orbits = []
    for reduced_u, reduced_z in reduced:
        u, z = reduced_u, reduced_z
        cuts = []
        while True:
            if z > 0:
                record = cut_record(u, z, row, axler_cap)
                cuts.append(record)
                if record["B"] > cap:
                    break
            u, z = 3*u+4*z, 2*u+3*z
        orbits.append(dict(reduced_pair=[reduced_u,reduced_z], cuts_through_first_above_cap=cuts))
    all_cuts = [r for q in orbits for r in q["cuts_through_first_above_cap"]]
    closest = min((abs(r["signed_B_offset"]) for r in all_cuts), default=None)
    meets = [r for r in all_cuts if r["B"] == true_b]
    root = isqrt(8*row["Y"]+1)
    assert bool(meets) == (root*root == 8*row["Y"]+1)
    for match in meets:
        assert match["t"] == (root-1)//2 and match["U_required"] == row["U"]
    if inert_odd:
        classification = "no_norm_representation"
    elif meets:
        classification = "hits_true_cut"
    else:
        classification = "representations_miss_true_cut"
    return dict(**row, factors=factors, inert_odd=inert_odd, reduced_classes=expected,
                classification=classification, closest_B_distance=closest,
                closest_cuts=[dict(r) for r in all_cuts if abs(r["signed_B_offset"]) == closest],
                hits=meets, axler_possible_maximum_B=axler_cap,
                axler_survivors=[r for r in all_cuts if r["axler"] == "within_axler_window"], orbits=orbits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", type=Path, default=HERE / "primesum-1.8/primesum.exe")
    parser.add_argument("--gp", type=Path, default=HERE / "gp64-2-19-1.exe")
    parser.add_argument("--output", type=Path, default=HERE / "auditoria_normas_a154587.json")
    args = parser.parse_args()
    assert log_integer(AXLER_FLOOR, 16)[0] > 20 and axler_polynomial(Fraction(20), Fraction(53,40)) < Fraction(1,4)
    rows = real_prefixes(args.primesum.resolve())
    certificates = pari_orbits(args.gp.resolve(), rows)
    results = [classify(row, cert) for row, cert in zip(rows, certificates, strict=True)]
    assert [r["Y"] for r in results if r["hits"]] == [28]
    counts = {category: sum(r["classification"] == category for r in results) for category in (
        "no_norm_representation", "representations_miss_true_cut", "hits_true_cut")}
    report = dict(source=OEIS_SOURCE, source_blob_sha=OEIS_BLOB, count=len(results),
                  prime_sum_algorithms=["--deleglise_rivat", "--lmo"], pari_certified=True,
                  axler_floor=AXLER_FLOOR, counts=counts, rows=results)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(counts))
