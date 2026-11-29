"""Count prime-only witnesses and the exceptional radical sizes at real upper crossings."""

from array import array
from math import gcd, isqrt
import argparse
import json


def crossings(limit):
    size = 8*limit+80
    prime = bytearray([1])*(size+1)
    prime[:2] = bytes(2)
    for q in range(2,isqrt(size)+1):
        if prime[q]:
            prime[q*q::q] = bytes((size-q*q)//q+1)
    radical = array("Q",[1])*(limit+2)
    for q in range(2,limit+2):
        if prime[q]:
            for n in range(q,limit+2,q):
                radical[n] *= q
    p = 1
    mass = 0
    missed = 0
    hits = []
    small = 0
    invisible = []
    for t in range(2,limit+1):
        a = t//gcd(t,2)
        b = (t+1)//gcd(t+1,2)
        y = a*b
        while mass < y:
            p += 1
            while p <= size and not prime[p]:
                p += 1
            if p>size:
                raise ArithmeticError("Sieve does not reach the final crossing")
            mass += p
        rad = radical[a]*radical[b]
        small += rad < p
        if mass==y:
            hits.append(t)
        else:
            missed += 1
            if mass%rad==0:
                assert rad <= mass-y < p
                invisible.append(dict(t=t,y=y,p=p,upper=mass,radical=rad))
    return dict(first_index=2,last_index=limit,last_prime=p,triangular_hits=hits,
                misses=missed,radical_below_prime=small,misses_invisible_to_primes=invisible)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit",type=int,default=1_000_000)
    args = parser.parse_args()
    print(json.dumps(crossings(args.limit),indent=2))
