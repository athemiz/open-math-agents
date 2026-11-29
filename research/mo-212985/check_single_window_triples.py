"""Check two triples made by changing four labels in one sequence's cutoff window."""

from argparse import ArgumentParser
from json import dumps
from math import isqrt
from pathlib import Path

from check_four_balanced_exchanges import factors, triangle


def sieve(limit):
    flags = bytearray([1])*(limit+1)
    flags[0:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return flags


def prefixes(flags, want_prime):
    subtotal = 0
    for n in range(1,len(flags)):
        if bool(flags[n]) == want_prime:
            subtotal += n
            yield n,subtotal


def nearest(flags, target, want_prime):
    best = None
    for n,total in prefixes(flags,want_prime):
        if (total-target)%2 == 0:
            distance = abs(total-target)
            if best is None or distance < best[0]:
                best = (distance,n,total)
        if best is not None and total>target+best[0]:
            return best[1:]
    raise ValueError("sieve did not cover both sides of the target")


def move(flags, center, side, delta, lower, upper, family):
    for near_distance in range(1,100_001):
        near = center+side*near_distance
        far = near+side*abs(delta)
        old,new = (near,far) if far-near==delta else (far,near)
        if not (lower<min(old,new)<=max(old,new)<upper):
            break
        if not flags[old] or flags[new] or new%2==0:
            continue
        primes = factors(new)
        fixed_pair = len(primes)==len(set(primes))==3 and primes[:2]==[19,23]
        near_square = len(primes)==len(set(primes))==2 and (100*primes[0])**2>98**2*new
        if (family=="three-factors" and fixed_pair) or (family=="near-square" and near_square):
            return {"removed":old,"added":new,"prime_factors":primes}
    raise ValueError(f"no balanced move at {center} on side {side}")


def run(flags,t,genuine_cut,genuine_is_prime,family):
    value = triangle(t)
    assert bool(flags[genuine_cut])==genuine_is_prime
    assert next(y for n,y in prefixes(flags,genuine_is_prime) if n==genuine_cut)==value
    cut,other_sum = nearest(flags,value,not genuine_is_prime)
    assert other_sum!=value
    p,b = (genuine_cut,cut) if genuine_is_prime else (cut,genuine_cut)
    assert b<p
    delta = other_sum-value if genuine_is_prime else value-other_sum
    lower,upper = (1,p) if genuine_is_prime else (b,len(flags))
    edits = [move(flags,cut,side,shift,lower,upper,family) for side,shift in ((-1,delta),(1,-delta))]
    altered = flags.copy()
    for edit in edits:
        altered[edit["removed"]] = 0
        altered[edit["added"]] = 1
    assert sum(altered)==sum(flags) and sum(e["removed"] for e in edits)==sum(e["added"] for e in edits)
    for center in (b,p):
        assert sum(altered[:center+1])==sum(flags[:center+1]) and altered[center]==flags[center]
    assert next(y for n,y in prefixes(altered,True) if n==p)==value
    assert next(y for n,y in prefixes(altered,False) if n==b)==value
    return {"family":family,"triangular_index":t,"value":value,"prime_cutoff":p,"nonprime_cutoff":b,
            "original_matching_sequence":"primes" if genuine_is_prime else "nonprimes",
            "other_sum_before_edits":other_sum,"edited_window_center":cut,"edits":edits}


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--output",type=Path,default=Path(__file__).with_name("single_window_triples.json"))
    args = cli.parse_args()
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    flags = sieve(1_300_000)
    records = [run(flags,t,cut,is_prime,family)
               for family in ("three-factors","near-square")
               for t,cut,is_prime in ((328777,1207429,True),(29210,30808,False))]
    args.output.write_text(dumps(records,indent=2)+"\n",encoding="utf8")
    print(dumps(records))


if __name__=="__main__":
    main()
