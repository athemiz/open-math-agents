"""Check the real-cutoff bounds and the join to the known triple at 28."""
import json
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
from argparse import ArgumentParser

from check_defects import HIGH_SUM, LOW_SUM
from check_normalized import add, exp_upper, mul, positive, scale


def check(path):
    limit = Q(61, 2)
    z = [0, 1]
    small = [1, Q(529, 1000)]
    positive(add(LOW_SUM, scale(z, -1)), limit - 1)
    positive(add([0, 1, Q(52, 100)], scale(HIGH_SUM, -1)), limit - 1)
    positive(add(mul(small, small, [1, -1, -Q(52, 100)]), [-1, -Q(1, 100)]), limit)
    assert sum(limit**i / factorial(i) for i in range(20)) > 1000 * limit
    # log(30.5)<3.42, log(1.035)<.035; the ratio then decreases.
    a = Q(342, 100)
    assert sum(a**i / factorial(i) for i in range(21)) > limit
    assert (a/2+Q(35,1000))/limit < Q(6,100)
    assert Q(1034,1000)**2/Q(106,100) > 1+Q(1,1000)/limit
    assert limit > (10*Q(53,100)*Q(1035,1000))**2
    rows = json.loads(path.read_bytes())["controls"]
    anchor, = [r for r in rows if r["t"] == 18_804_014_192_964]
    assert exp_upper(limit) < anchor["t"]
    d = anchor["a"] - anchor["h"]
    v = anchor["a"] + anchor["k"] - Q(anchor["upper_excess"], anchor["p"])
    assert d == 326_639_892_962 and v-10*d > 0 and d>2
    return d,v


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path, nargs="?", default=Path("pivot244_controls.json"))
    d,v = check(parser.parse_args().record)
    print("Checked the ten increasing labels and their starting values.", d, v)
