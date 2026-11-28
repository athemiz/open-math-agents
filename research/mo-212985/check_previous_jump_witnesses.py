"""Check one local norm obstruction for every recorded lower crossing above 28."""

import argparse
import json
import subprocess
from math import isqrt
from pathlib import Path

# Upper prime, use of the second preceding discriminant, witness prime.
WITNESSES = [
    (59, False, 3049), (347, False, 19), (2467, False, 3),
    (4091, True, 7), (7937, True, 53), (96731, False, 431),
    (132911, True, 5), (1686749, True, 5), (7065041, False, 5303),
    (9239887, False, 3), (46077943, False, 3), (173297087, False, 593),
    (245648639, False, 11), (372208231, False, 3), (1343338849, True, 7),
    (1865955979, False, 17), (2983842709, True, 17),
    (82559408543, True, 18911), (106016100865679, False, 24277932403),
]

# The other pair of sequences, in the order (triangular index, prime
# endpoint, first nonprime cutoff, excess at that cutoff, witness).
TRIANGULAR_PRIME_PREFIXES = [
    (516, 1327, 564, 144, 19),
    (2904, 8539, 3115, 1618, 5),
    (328777, 1207429, 343101, 90320, 470864175217),
    (171790983, 767241479, 176637805, 88415183, 151),
    (1095997277, 5122568573, 1123993716, 201043052, 151),
    (9075459423, 44467195021, 9284694604, 3823534080, 26701),
    (693657303293, 3698556899839, 706985480161, 446322466586, 13),
    (1643184242208, 8895645933511, 1673744414056, 121371164572, 5),
]


def verify_witness(delta, p, q):
    assert q > 2 and q != p and all(q % m for m in range(2, isqrt(q)+1))
    assert delta % q == 0 and (delta//q) % q != 0
    assert pow(8*p, (q-1)//2, q) == q-1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", type=Path, help="independently check the two prefix sums for each listed triangular prime prefix")
    args = parser.parse_args()
    data = json.loads(Path(__file__).with_name("cobertura_36t.json").read_bytes())
    rows = [r for r in data["all_triangular_nonprime_pairs"] if int(r["Sum"]) > 28]
    assert len(rows) == len(WITNESSES)
    for r, (p, second, q) in zip(rows, WITNESSES, strict=True):
        t, b, value = r["Index"], r["Endpoint"], int(r["Sum"])
        assert t*(t+1)//2 == value and r["UpperPrime"] == p
        u = b*(b+1)//2 - value
        current = value + r["Above"]
        previous = current - p
        assert previous == value - r["Below"]
        delta = 8*(previous + (u if second else 0)) + 1
        verify_witness(delta,p,q)
    for t,p,b,excess,q in TRIANGULAR_PRIME_PREFIXES:
        y=t*(t+1)//2
        u=b*(b+1)//2-y-excess
        assert 0 < excess < b
        assert all(p % m for m in range(2,isqrt(p)+1))
        assert any(b % m == 0 for m in range(2,isqrt(b)+1))
        if args.primesum:
            for x,expected in ((p,y),(b,u)):
                got = subprocess.check_output([str(args.primesum.resolve()),str(x),"-d","-t2"],text=True)
                assert int(got.strip())==expected, (x,expected,got)
        verify_witness(8*(y+u-p)+1,p,q)
    print(f"Verified {len(rows)} lower crossings and {len(TRIANGULAR_PRIME_PREFIXES)} triangular prime prefixes.")


if __name__ == "__main__":
    main()
