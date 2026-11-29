"""Compare physical-offset sieving against trial division, a wheel and primecount."""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
from subprocess import check_output
import json


def run(exe,base,limit,rank,span):
    return json.loads(check_output([str(exe),"-base",str(base),"-limit",str(limit),
                                    "-rank",str(rank),"-span",str(span)]))


def trial(base,limit,rank):
    small=[i for i in range(2,limit+1) if all(i%d!=0 for d in range(2,isqrt(i)+1))]
    d=0
    survivors=[]
    while d-len(survivors)<rank:
        d+=1
        if all((base+d)%p!=0 for p in small):
            survivors.append(d)
    return d,len(survivors),sum(survivors),len(small)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cli=ArgumentParser(description=__doc__)
    for name in ("sieve","primecount","wheel_json","large_json"):
        cli.add_argument(name,type=Path)
    args=cli.parse_args()
    keys=("last_certified_composite_offset","surviving_offsets","surviving_offset_sum","small_prime_count")
    for b,z,r in ((1000000,113,30000),(10**26+108,113,30000),(2**100+130,547,128),(10**25,2,77)):
        result=run(args.sieve,b,z,r,2*r)
        assert tuple(result[k] for k in keys)==trial(b,z,r)
    ref=json.loads(args.wheel_json.read_bytes())
    check=run(args.sieve,ref["base"],ref["prime_limit"],ref["target_rank"],ref["last_certified_composite_offset"]+10)
    assert check["small_prime_count"]==ref["prime_count_at_limit"]
    assert all(ref[k]==check[k] for k in (*keys[:3],"upper_omission_pair_moment"))
    large=json.loads(args.large_json.read_bytes())
    r,d,c,total=map(large.__getitem__,("target_rank",*keys[:3]))
    assert large["small_prime_count"]==int(check_output([str(args.primecount),str(large["prime_limit"]),"-t1"]))
    assert d-c==r and (d*(d+1)-r*(r+1))//2-total==large["upper_omission_pair_moment"]
    print("Passed four direct trial-division tests, the two-wheel reference, the primecount total and the moment identity.")
