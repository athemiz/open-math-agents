"""Compare the two summary tests with actual prefixes around the 13 exact overlaps."""

from argparse import ArgumentParser
from bisect import bisect_left
from itertools import accumulate
from json import dumps, loads
from math import isqrt
from pathlib import Path

from check_prefix_envelopes import lower_witness, nonprime_block, prime_block, triangle


HERE = Path(__file__).resolve().parent


def base_primes(limit):
    flags = bytearray([1])*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if flags[p]]


def actual_window(center, count, total, base):
    lo,hi = max(2,center-8192),center+8192
    flags = bytearray([1])*(hi-lo)
    for p in base:
        if p*p>hi:
            break
        first = max(p*p,((lo+p)//p)*p)
        if first<=hi:
            flags[first-lo-1::p] = bytes((hi-first)//p+1)
    increments = [n if prime else 0 for n,prime in enumerate(flags,lo+1)]
    prefix = list(accumulate(increments,initial=0))
    counts = list(accumulate(flags,initial=0))
    start_sum,start_pi = total-prefix[center-lo],count-counts[center-lo]
    return [[n,start_pi+counts[n-lo],start_sum+prefix[n-lo]] for n in range(lo,hi+1)]


def partition(rows,center,width):
    left = rows[0][0]
    positions = sorted({0,len(rows)-1,center-left,*range(0,len(rows),width)})
    return [rows[i] for i in positions]


def triangular_index(y):
    t = (isqrt(8*y+1)-1)//2
    return t if triangle(t)==y else None


def case(row,base):
    p,b,y = (row[key] for key in ("p","B","Y"))
    upper = actual_window(p,row["pi_p"],y,base)
    lower = actual_window(b,row["pi_B"],triangle(b)-y,base)
    c = [triangle(n)-s for n,_,s in lower]
    minimum, maximum = max(upper[0][2],c[0]),min(upper[-1][2],c[-1])
    uvalues = {s for _,_,s in upper if minimum<s<=maximum}
    both_actual = sorted(s for s in uvalues.intersection(c) if triangular_index(s) is not None)
    runs = []
    for width in (256,16):
        up = partition(upper,p,width)
        low = partition(lower,b,width)
        pairs = [(a,b) for a,b in zip(low,low[1:]) if b[0]-a[0]>b[1]-a[1]]
        bands = [nonprime_block(a,b) for a,b in pairs]
        ends = [block.end for block in bands]
        upper_candidates = 0
        values = set()
        for a,e in zip(up,up[1:]):
            if e[1]==a[1]:
                continue
            for t,_ in prime_block(a,e).triangular_pairs():
                value = triangle(t)
                if not minimum<value<=maximum:
                    continue
                upper_candidates += 1
                i = bisect_left(ends,value)
                for j in bands[i].ranks_for(value):
                    if lower_witness(*pairs[i],j,value) is not None:
                        values.add(value)
                        break
        assert set(both_actual) <= values
        runs.append({"block_width":width,"upper_candidate_occurrences":upper_candidates,
                     "joint_candidate_values":sorted(values)})
    return {"B":b,"p":p,"anchor_sum":y,"start_value_exclusive":minimum,"end_value_inclusive":maximum,
            "direct_triple_values":both_actual,"models":runs}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input",type=Path,default=HERE/"prime_nonprime_overlap_levels.json")
    parser.add_argument("--output",type=Path,default=HERE/"envelopes_at_overlaps.json")
    args = parser.parse_args()
    rows = loads(args.input.read_bytes())["known"]["points"]
    base = base_primes(isqrt(max(row["p"] for row in rows)+8192))
    results = [case(row,base) for row in rows]
    args.output.write_text(dumps(results,indent=2)+"\n",encoding="utf8")
    print([(r["B"],r["direct_triple_values"],
            [(s["upper_candidate_occurrences"],len(s["joint_candidate_values"])) for s in r["models"]])
           for r in results])


if __name__ == "__main__":
    main()
