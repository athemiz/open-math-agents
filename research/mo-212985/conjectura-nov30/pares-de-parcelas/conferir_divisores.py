"""Factor each odd cutoff by trial division and locate its ramified witnesses."""

import json
from pathlib import Path


def prime_divisors(n):
    assert n > 0 and n % 2
    q = 3
    while q*q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 2
    if n > 1:
        yield n


expected = {414: 829, 423: 7, 164637: 13171, 4031808: 13417, 4878612: 390289,
            83961758: 539947, 77569266495: 13, 310800308114: 241, 499848655087: 5}
root = Path(__file__).resolve().parents[2]
rows = json.loads((root / "auditoria_normas_a154587.json").read_bytes())["rows"]
actual = {}
for row in rows:
    B, p, S = row["B"], row["p"], row["Y"]
    if B <= 9:
        continue
    d = next((q for q in prime_divisors(2*B+1) if pow(8*S+1, (q-1)//2, q) == q-1), None)
    if d is not None:
        assert d <= p and (B == 414 or d <= B)
        actual[B] = d
assert len(rows) == 13 and actual == expected
print(actual)
