"""Extend two decimal exclusions using exact moment tests on surviving ranks."""
from argparse import ArgumentParser
from math import isqrt
from pathlib import Path
import json

from pivot_sieve244_decimal_horizons import pair_moment_bound, triangle
from remote248_verify_moments import RefinedTube, bt_partition_bound, load_pair, lower_moment_from_witness


HERE=Path(__file__).resolve().parent


def certify(prior, both, wide, mode):
    exponent=prior["exponent"]
    base=10**exponent
    prime_sum=prior["published_prime_sum"]
    c0=triangle(base)-prime_sum
    old=prior[mode+"_horizon"]["certified_empty_ranks"]
    src=load_pair("remote248_25_partial" if exponent==25 else "remote248_26_partial_963")
    tube=RefinedTube(base,prime_sum,src)
    details=[]
    skips=[]
    def first_possible(a,b):
        if tube.refined_empty(a,b,mode):
            skips.append([a,b])
            return None
        if a<b:
            middle=(a+b)//2
            left=first_possible(a,middle)
            return left if left is not None else first_possible(middle+1,b)
        r=a
        first=c0+r*base+triangle(r)
        # Every rank has an omitted-prime moment between zero and T(r).
        # Use the exact integer endpoints to find every possible triangular.
        t=(isqrt(8*first+1)-1)//2
        if triangle(t)<first:
            t+=1
        assert triangle(t+1)>first+triangle(r)
        required=triangle(t)-first
        lower=0
        cap=tube.moment_bound(r,mode)
        if exponent==25:
            assert both["anchor"]==base and r>both["blocks"][-1]["end_inclusive"]
            k=both["proven_primes"]
            lower=k*r-both["offset_sum"]+triangle(k)
        assert int(wide["base"])==base
        if r>=wide["target_rank"]:
            def tail(k):
                ew=pair_moment_bound(k,"elementary_wheel")
                return min(ew,bt_partition_bound(k)) if mode=="analytic" else ew
            cap=min(cap,lower_moment_from_witness(wide,r,tail))
        else:
            cap=min(cap,wide["upper_omission_pair_moment"])
        top=min(triangle(r),int(cap))
        assert 0<=lower<=top
        details.append(dict(rank=r,triangle_index=t,required=required,lower=lower,upper=top))
        return r if lower<=required<=top else None
    lo,hi=old+1,2*old
    while True:
        first=first_possible(lo,hi)
        if first is not None:
            intervals=sorted(skips+[[r["rank"],r["rank"]] for r in details])
            prev=old
            for x,y in intervals:
                assert x==prev+1 and y>=x
                prev=y
            assert prev==first
            return dict(exponent=exponent,method=mode,initial_certified_ranks=old,
                        certified_empty_ranks=first-1,first_undecided_rank=first,
                        skipped_intervals=skips,exact_moment_checks=details)
        lo,hi=hi+1,2*hi


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--prime-witness",type=Path)
    cli.add_argument("--output",type=Path,required=True)
    cli.add_argument("--exponents",nargs="+",type=int,choices=(25,26),default=[25,26])
    args=cli.parse_args()
    if 25 in args.exponents and args.prime_witness is None:
        cli.error("Supply the certified prime witness for exponent 25")
    source=json.loads((HERE/"remote248_results.json").read_bytes())["rows"]
    primes=json.loads(args.prime_witness.read_bytes()) if args.prime_witness else None
    results=[]
    for original in source:
        if original["exponent"] in args.exponents:
            wide=json.loads((HERE/("wide_decimal_"+str(original["exponent"])+".json")).read_bytes())
            for method in ("analytic","elementary"):
                rec=certify(original,primes,wide,method)
                print(rec["exponent"],method,rec["certified_empty_ranks"],rec["exact_moment_checks"][-1],flush=True)
                results.append(rec)
    args.output.write_text(json.dumps(results,indent=2)+"\n",encoding="utf8")
