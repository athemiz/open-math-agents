"""Check both boundary divisors in the twenty recorded positive lower pairs."""

from argparse import ArgumentParser
import json
from math import isqrt
from pathlib import Path
from legendre235_check import prime_count_and_sum


def check(record):
    rows = json.loads(record.read_bytes())["all_recorded_pair_controls"]
    controls = {}
    both = []
    divides_previous = []
    for row in rows:
        b, t, h = row["B"], row["t"], row["h"]
        y, u, p = row["Y"], row["U"], row["terminal_prime"]
        assert h == b-t and 2*y == t*(t+1) and 2*(y+u) == b*(b+1)
        j = b+t+1
        assert 8*(y-u) == (j-3*h)**2-(8*h*h+1)
        assert isqrt(8*h*h+1)**2 != 8*h*h+1
        ry, ru = row["half_divisors"]["Y"], row["half_divisors"]["U"]
        if ry and ru:
            both.append(b)
        previous = y + row["upper_excess"] - p - u
        for q in ry + ru:
            assert q > (b+1)//2
            if previous % q == 0:
                divides_previous.append((b, p, q, previous))
        if b in (34,41653):
            assert prime_count_and_sum(p-1)["prime_sum"] - prime_count_and_sum(b)["prime_sum"] == previous
            controls[b] = (previous, ry, ru)
    assert len(rows) == 20 and not both and divides_previous == [(9,11,7,0)]
    assert controls == {34:(221,[29],[]), 41653:(696419627,[],[27067])}
    assert 221 == 13*17 and 221 % 29 == 18 and 696419627 % 27067 == 12784
    assert prime_count_and_sum(261)["prime_sum"] == 6338
    assert prime_count_and_sum(2141)["prime_sum"] == 318562
    assert 257*258//2 - 1038 == 2141*15 == 1789+257*118 == 1321+173*178
    print("Checked all 20 recorded lower pairs and both constructed boundary examples.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable arithmetic checks.")
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--record", type=Path, default=Path(__file__).with_name("legendre235_rank.json"))
    check(cli.parse_args().record)
