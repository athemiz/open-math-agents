"""Check the vertical norm identities on archived genuine cutoffs."""

import json
from fractions import Fraction
from math import factorial, isqrt
from pathlib import Path


WORK = Path(__file__).resolve().parents[2]
NOV29 = WORK / "conjectura-nov29"


def read(path):
    return json.loads(path.read_bytes())


def genuine_cutoffs():
    lower = read(NOV29 / "niveis-do-deficit/catalogo/catalog.json")["rows"]
    lower_neighbours = {
        int(row["B"]): row
        for row in read(NOV29 / "duas-fatoracoes-reais/transported_witnesses.json")["records"]
    }
    for row in lower:
        B, p, Y, U, S = (int(row[key]) for key in ("B", "p", "target", "P_B", "P_p"))
        record = lower_neighbours[B]
        neighbours = {int(item["lag"]): item for item in record["neighbors"]}
        q = int(neighbours[1]["q"])
        assert int(neighbours[-1]["prime_mass"]) == int(row["preceding_prime_sum"]) == S-p
        assert int(neighbours[1]["prime_mass"]) == S+q
        assert B*(B+1)//2-U == Y and S >= Y
        yield B, p, q, U, S

    upper = read(WORK / "upper-level-audit/results.json")["rows"]
    upper_neighbours = {
        int(row["p"]): row
        for row in read(WORK / "upper-level-audit/bilateral_results.json")["rows"]
    }
    for row in upper:
        p, t, B, excess = (
            int(row[key]) for key in ("p", "t", "canonical_lower_cutoff", "lower_excess_at_endpoint")
        )
        Y = t*(t+1)//2
        record = upper_neighbours[p]
        q = int(record["next_prime"])
        assert int(record["s"]) == Y
        assert list(map(int, record["adjacent_prime_sums"])) == [Y-p, Y+q]
        U = B*(B+1)//2-Y-excess
        yield B, p, q, U, Y


def radicals(p, q, U, S):
    n = 2*(p+q)
    out = []
    for center_square in (8*S+1, 8*(S+U)+1):
        previous, following = center_square-8*p, center_square+8*q
        assert 0 < previous < following
        M = center_square + 4*(q-p)
        radicand = previous*following
        assert radicand == M*M-4*n*n
        denominator = Fraction(M, n).denominator
        assert denominator % 4 == 0
        out.append((radicand, denominator))
    return out


def check_margins():
    Q = Fraction
    L = Q("31.4")
    growth = 10**13
    assert sum(Q(31)**k/factorial(k) for k in range(65)) > growth
    assert Q("4.08")/Q("1.95")**2 < Q("1.08")
    assert Q("1.08")/L < Q(".035")
    assert Q("1.08")**2/(1-Q(".035")**2/2) < Q("1.17")
    assert Q("1.001")*Q("4.001")/(16*Q(".97")**2) < Q(".267")
    assert Q("1.96")**4*Q("4.81") > 4*Q("4.2")**2
    assert (1-Q(".52")/L)*Q(".54") > Q(".5")+Q(".07")/3
    assert 4*16*Q(".97")**2/(2*Q("4.001")) > 7
    assert 3*L/growth < Q(".58")-Q("1.08")/L
    assert Q("1.96")**2-Q("1.95")**2 > Q("8.4")*6/growth
    assert Q("4.2")*6/growth+Q(4, growth)+Q(1, growth**2) < Q(".001")
    assert 4*Q("4.2")**2*L/(Q("1.95")**4*growth**2) < Q("1.001")**2-1
    assert 3*6*100*L**2/growth < 1
    assert Q("4.81")*100*L**3/growth**2 < 1
    assert Q("1.001")*Q("4.08")/Q("1.95")**2 < Q("1.075")
    t = Q("1.075")/L
    assert Q("1.075")*(1+t/(2*(1-t))) < Q("1.10")


def main():
    check_margins()
    cases = sorted(set(genuine_cutoffs()))
    identical = []
    for B, p, q, U, S in cases:
        (left, dl), (right, dr) = radicals(p, q, U, S)
        if isqrt(left*right)**2 == left*right:
            identical.append((B, p))
        if (B, p) == (9, 11):
            assert (left, right, dl, dr) == (45073, 126945, 48, 16)
    print(f"rational margins checked; distinct archived pairs: {len(cases)}")
    print(f"equal vertical square classes: {identical}")
    assert len(cases) == 29 and not identical


if __name__ == "__main__":
    main()
