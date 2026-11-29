"""Independent Eratosthenes check of the preceding-prime divisibility case."""

import json
from math import isqrt


LIMIT = 1000
CONTROL = 8269
SIZE = CONTROL + 1
flags = bytearray(b"\x01") * SIZE
flags[:2] = b"\0\0"
for base in range(2, isqrt(SIZE - 1) + 1):
    if flags[base]:
        flags[base*base::base] = bytes((SIZE - 1 - base*base) // base + 1)

total = 0
previous = 0
hits = []
control = None
for prime in (n for n, flag in enumerate(flags) if flag):
    total += prime
    if prime < LIMIT and previous and total % previous == 0:
        root = isqrt(8*total + 1)
        index = (root - 1) // 2 if root*root == 8*total + 1 else None
        hits.append({"p": prime, "predecessor": previous, "sum": total, "triangular_index": index})
    if prime == CONTROL:
        index = (isqrt(8*total + 1) - 1) // 2
        below = index * (index + 1) // 2
        above = (index + 1) * (index + 2) // 2
        if previous != 8263 or total != 482*previous or not below < total < above:
            raise RuntimeError("nontriangular divisibility control failed")
        control = {"p": prime, "predecessor": previous, "sum": total, "quotient": 482,
                   "triangular_bracket": [below, above]}
    previous = prime

expected = [{"p": 11, "predecessor": 7, "sum": 28, "triangular_index": 7}]
if hits != expected:
    raise RuntimeError(f"unexpected figures: {hits}")
if control is None:
    raise RuntimeError("control prime absent")
print(json.dumps({"limit_exclusive": LIMIT, "primes": sum(flags[:LIMIT]), "hits": hits,
                  "nontriangular_control": control}, indent=2))
