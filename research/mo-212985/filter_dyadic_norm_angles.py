"""Find the possible small coordinates by binary searches on two sets of units."""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
import json
from math import prod
from pathlib import Path

from enumerate_dyadic_interval_norms import multiply, norm, permits_prime_sum, reduce_unit, split_options


def half_products(groups):
    result = [(1,0)]
    for group in groups:
        result = [reduce_unit(multiply(x,y)) for x in result for y in group]
    return result


def representations_in_band(k,factors):
    target = 2**k+1
    assert k%4 == 0 and k >= 92 and prod(factors) == target
    v = 2**(k//4)
    left,right = [],[]
    sizes = [1,1]
    for q,e in sorted(Counter(factors).items(),key=lambda item:-item[1]):
        side = int(sizes[0] > sizes[1])
        (left,right)[side].append(split_options(q,e,v))
        sizes[side] *= e+1
    second = sorted((Fraction(z,u),u,z) for u,z in half_products(right))
    slopes = [record[0] for record in second]
    found = 0
    candidates = []
    for first in half_products(left):
        for unit in ((3,-2),(1,0),(3,2)):
            u1,z1 = multiply(first,unit)
            # Invert lambda=(z1+u1*beta)/(u1+2*z1*beta) at lambda=1/k,2/k.
            low = Fraction(u1-k*z1,k*u1-2*z1)
            high = Fraction(2*u1-k*z1,k*u1-4*z1)
            begin,end = bisect_left(slopes,low),bisect_right(slopes,high)
            for _,u2,z2 in second[begin:end]:
                u,z = multiply((u1,z1),(u2,z2))
                assert 0 < z and u <= k*z <= 2*u and norm((u,z)) == target
                found += 1
                assert u%2 == 1 and z%2 == 0
                b,t = (u+2*z-1)//2,(u+z-1)//2
                if b > 36*10**12 and permits_prime_sum(b,t):
                    candidates.append([b,t])
    return dict(exponent=k-3, classes=prod(sizes), in_angular_band=found,candidates=candidates)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("factors",type=Path)
    parser.add_argument("--first",type=int,default=89)
    parser.add_argument("--last",type=int,required=True)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    table=json.loads(args.factors.read_bytes())
    records=[representations_in_band(k,table[str(k)]) for k in range(args.first+3,args.last+4,4)
             if str(k) in table]
    args.output.write_text(json.dumps(records,indent=2)+"\n",encoding="utf8")
    print(len(records),"exponents,",sum(r["classes"] for r in records),"total classes,",
          sum(r["in_angular_band"] for r in records),"representatives in the angular band,",
          sum(len(r["candidates"]) for r in records),"candidates.")
    for r in records:
        if r["candidates"]:
            print(r)


if __name__=="__main__":
    main()
