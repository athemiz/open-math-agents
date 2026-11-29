"""Verify local obstructions against the archived genuine A154587 cuts."""

import argparse
import json
import subprocess
from math import isqrt
from pathlib import Path


DELETIONS = {
    967: (967, 67),
    983: (983, 7),
    482593: (482539, 17),
    561199: (561161, 7),
    15592813: (15592771, 5),
    18991039: (18991039, 3),
    59735051: (59735023, 13),
    357198967: (357198949, 5),
    388702976989: (388702976989, 37),
    1600816664717: (1600816664411, 7),
    2597969646739: (2597969646731, 5),
}


def is_prime(n):
    if n == 2:
        return True
    if n < 2 or n % 2 == 0:
        return False
    return all(n % divisor for divisor in range(3, isqrt(n) + 1, 2))


def triangle(n):
    return n * (n + 1) // 2


def check_local_obstruction(discriminant, deleted, witness):
    removed_norm = discriminant - 8 * deleted
    assert 0 < removed_norm and witness > 2 and is_prime(witness)
    assert removed_norm % witness == 0 and removed_norm % (witness * witness) != 0
    assert pow(8 * deleted, (witness - 1) // 2, witness) == witness - 1


def check_main_example(row, primesum):
    p, b, y = (row[key] for key in ("p", "B", "Y"))
    discriminant = 8 * y + 1
    old_norm = discriminant - 8 * p
    factors = (56533, 470662800397)
    assert old_norm == factors[0] * factors[1] == 26607980094843601
    assert all(is_prime(factor) for factor in factors) and factors[0] != factors[1]
    assert all(pow(8 * p, (factor - 1) // 2, factor) == 1 for factor in factors)
    assert old_norm % p != 0 and pow(old_norm, (p - 1) // 2, p) == 1
    assert old_norm % 8 == 1
    previous = DELETIONS[p][0]
    assert all(not is_prime(n) for n in range(previous + 1, p))
    assert (discriminant - 8 * previous) % 25 == 20 and 8 * previous % 5 == 2

    if primesum is not None:
        for flag in ("-d", "-l"):
            for cutoff, expected in ((p, y), (b, row["U"])):
                found = subprocess.check_output(
                    [str(primesum.resolve()), str(cutoff), flag, "-t1"], text=True
                )
                assert int(found.strip()) == expected
        print("Both genuine endpoint sums in the detailed example recomputed in two modes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum", type=Path, help="independently recompute the two detailed endpoint sums")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    source = root / "auditoria_normas_a154587.json"
    table = json.loads(source.read_text(encoding="utf-8"))["rows"]
    assert len(table) == len(DELETIONS) + 2
    checked = set()
    for row in table:
        p, b, y = (row[key] for key in ("p", "B", "Y"))
        assert is_prime(p) and not is_prime(b)
        assert y == triangle(b) - row["U"]
        if y in (5, 28):
            assert sum(n for n in range(2, p + 1) if is_prime(n)) == y
            assert sum(n for n in range(2, b + 1) if is_prime(n)) == row["U"]
            if y == 5:
                assert (p, b) == (3, 4) and (8 * y + 1) % 3 == 2
            else:
                assert (p, b) == (11, 9) and y == triangle(7)
            continue
        deleted, witness = DELETIONS[p]
        assert is_prime(deleted) and b < deleted <= p and p - deleted <= 306
        assert witness <= min(67, b)
        check_local_obstruction(8 * y + 1, deleted, witness)
        if p == 357198967:
            check_main_example(row, args.primesum)
        checked.add(p)
    assert checked == DELETIONS.keys()
    print("11 one-deletion local witnesses, the direct modulus for 5, and the genuine value 28 verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    main()
