"""Reproduce the reflected prime-tail moments and check rational margins."""

import argparse
from fractions import Fraction as Q
import json
from math import isqrt
from pathlib import Path
from subprocess import check_output


HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent


def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def triangle(x):
    return x * (x + 1) // 2


def check_constants():
    l0 = Q("31.4")
    assert Q(".5") / l0 + Q(".5") / l0**2 + Q("1.325") / l0**3 < Q(".02")
    assert 25 * Q("1.02") / l0 < Q(".82") < 1 - Q("1.02") / l0
    assert (1 - Q("1.02") / l0) / Q("1.02") > Q(".97")**2
    assert Q(".3") / (Q("5.5") * (31 - Q(".25"))) < Q(".002")
    assert Q(".125") * 31 / (31 - Q(".25")) + Q(".002") < Q(".13")
    n_error = Q(".3") / (31 * Q("5.5") * (31 - Q(".25")))
    assert n_error < Q(".001")
    assert 31 / (31 - Q(".25")) + n_error < Q("1.009")
    assert Q("1.25") - Q(".51") * Q("1.07") - Q("1.275") / 31 > Q(".66")
    assert Q(".75") + Q("4.75") / 31 < Q(".905")
    assert Q(".52") * Q("1.009")**2 < Q(".53")
    assert Q(".907") < Q(".93") * Q(".999")**2
    assert Q(".52") * (Q(".999") / Q("1.07"))**2 > Q(".45")
    assert Q(".93") * Q("1.009")**2 < Q(".95")
    assert Q("3.6") / (31 - Q(".25")) < Q(1, 7)
    assert 1 / Q(".18")**2 < l0
    assert Q(".79") / Q("1.07") > Q(".73")
    assert Q(".5") / Q(".73") < Q(".7")
    assert Q("4.75") / 15 + Q(".3") / (225 - Q(".25")) < Q(1, 3) - Q(".01")
    assert Q(".2675") * Q("5.5") + Q("1.917") < Q(".23") * 15
    assert 1 - 1 / (Q(".97") * 15) > Q(".93")
    assert 1 - Q(".25") / 225 > Q(".998")
    r_error = 1 / (3 * Q(".93") * Q(".97") * Q(".998")**2)
    assert r_error + Q(".3") / (225 - Q(".25")) < Q(".38")
    n_error = Q(".25") * 225 / (225 - Q(".25")) + Q(".3") / (15 * (225 - Q(".25")))
    assert n_error < Q(".26")
    assert 2 * Q(".26") + Q(".26")**2 / 225 < Q(".521")
    assert Q(".61") + Q(".75") * Q(".521") / 15 < Q(".64")


def reflected_cut(label, B, p, mass, pi_B, pi_p, pi_inter, P_p, P_previous, P_inter):
    upper_interval_rank = pi_p - pi_inter
    E = P_p - mass
    assert P_previous == P_p - p
    assert P_previous < mass <= P_p
    assert 0 <= E < p
    reflected_sum = p * upper_interval_rank - P_p + P_inter
    moment = p * pi_p - 2 * P_p
    inner_gap = p * pi_inter - P_inter - mass
    U = triangle(B) - mass
    assert reflected_sum >= 0 and reflected_sum % 2 == 0
    assert inner_gap == moment - reflected_sum + E
    assert U - reflected_sum == triangle(B) - p*upper_interval_rank - P_inter + E
    assert (P_inter - reflected_sum - mass) % p == E
    root = isqrt(8 * mass + 1)
    return {
        "label": label, "B": B, "p": p, "mass": mass,
        "triangular": root*root == 8*mass+1, "upper_excess": E,
        "pi_B": pi_B, "pi_p": pi_p, "pi_p_minus_B": pi_inter,
        "P_B": U, "P_p": P_p, "P_p_minus_B": P_inter,
        "reflected_rank": upper_interval_rank, "reflected_sum": reflected_sum,
        "upper_moment": moment, "inner_gap": inner_gap,
        "gap_over_reflected_rank_squared": str(Q(moment-reflected_sum, upper_interval_rank**2)),
    }


def check_oracle(executable, cutoff, methods, expected):
    for method in methods:
        result = int(check_output([str(executable), str(cutoff), method, "-t2"]))
        assert result == expected, (cutoff, method, result, expected)


def check_real_controls(primecount, primesum):
    small = reflected_cut("known triple", 9, 11, 28, 4, 5, 1, 28, 17, 2)
    assert small["reflected_sum"] == sum(11-q for q in (3, 5, 7, 11))

    catalog = read(RESEARCH / "niveis-do-deficit" / "catalogo" / "catalog.json")
    lower = max(catalog["rows"], key=lambda row: row["B"])
    assert (lower["B"], lower["p"]) == (19124668901030, 106016100865679)
    overlap = reflected_cut(
        "largest catalogued lower triangular prefix",
        lower["B"], lower["p"], int(lower["target"]),
        647294601028, 3391396915787, 2797432339859,
        int(lower["P_p"]), int(lower["preceding_prime_sum"]), 119511195771357223878145282,
    )
    assert overlap["triangular"]
    assert overlap["upper_excess"] == int(lower["E"])
    assert overlap["P_B"] == int(lower["P_B"])

    high = read(RESEARCH / "contraexemplo" / "upper_from_previous_result.json")
    assert (high["cut"], high["first_upper"]) == (45500250000000, 255822213231881)
    assert len(set(high["direct_prime_counts"].values())) == 1
    assert high["direct_prime_sums_deleglise_rivat"] == high["direct_prime_sums_lmo"]
    anchor = reflected_cut(
        "canonical upper crossing at a large lower cutoff",
        high["cut"], high["first_upper"], int(high["nonprime_value"]),
        next(iter(high["direct_prime_counts"].values())), 7959074255230, 6583641202061,
        int(high["first_sum_above"]), int(high["preceding_sum"]), 681136327114599964625322714,
    )
    for row in (overlap, anchor):
        B, p = row["B"], row["p"]
        n, r, s, u = row["reflected_rank"], row["reflected_sum"], row["upper_moment"], row["P_B"]
        assert row["upper_excess"] > 0
        assert 0 < r < s < u
        assert Q(".52") * n*n < s-r < row["inner_gap"] < Q(".93") * n*n
        assert row["pi_B"] * B > 2*u and 2*r > n*B
        assert 0 < 2*(u-r) < B*(row["pi_B"]-n)
        if primecount:
            check_oracle(primecount, p-B, ("--gourdon", "--deleglise-rivat"), row["pi_p_minus_B"])
        if primesum:
            check_oracle(primesum, p-B, ("--deleglise_rivat", "--lmo"), row["P_p_minus_B"])
    return [small, overlap, anchor]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primecount", type=Path)
    parser.add_argument("--primesum", type=Path)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    check_constants()
    data = check_real_controls(args.primecount, args.primesum)
    if args.check:
        assert data == read(args.check)
    serialized = json.dumps(data, indent=2) + "\n"
    if args.output:
        args.output.write_text(serialized, encoding="utf-8")
    print(serialized, end="")


if __name__ == "__main__":
    main()
