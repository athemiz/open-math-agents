"""Look for a consecutive triangular interval excluded by the two gap conditions together."""
from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
import json

from joint248_brackets import nearby, tri


def run(sieve, upper, lower):
    primes=nearby(sieve,*upper["physical_prime_interval"])
    values=list(accumulate(primes, initial=int(upper["prime_sum_before_interval"])))[1:]
    assert values[-1]==int(upper["prime_sum_at_end"])
    base=int(lower["base"])
    end=int(lower["end"])
    omitted=set(nearby(sieve,base+1,end))
    nonprimes=[x for x in range(base+1,end+1) if x not in omitted]
    c0=tri(base)-int(lower["prime_sum_at_end"])+sum(omitted)
    cs=list(accumulate(nonprimes,initial=c0))[1:]
    assert cs[-1]==int(lower["nonprime_sum_at_end"])
    start=upper["triangular_indices"][0]+100
    d,m=1,11
    rows=[]
    best=[]
    for t in range(start,start+8192):
        y=tri(t)
        j=bisect_left(cs,y)
        k=bisect_left(values,y)
        b,p=nonprimes[j],primes[k]
        ec,ep=cs[j]-y,values[k]-y
        weight=d*Fraction(ep,p)+m*Fraction(ec,b)
        phase=weight%1
        threshold=d*Fraction(t+1,p)+m*Fraction(b-t,b)
        actual_lower=cs[j-1]<tri(t-1)
        actual_upper=values[k]<tri(t+1)
        assert actual_lower==(ec<b-t) and actual_upper==(ep<t+1)
        if Fraction(2,5)<=phase<=Fraction(9,10):
            assert phase>threshold and not (actual_lower and actual_upper)
            rows.append((t,phase,threshold,actual_lower,actual_upper))
        else:
            if len(rows)>len(best):
                best=rows
            rows=[]
    if len(rows)>len(best):
        best=rows
    assert len(best)>100 and any(v[3] for v in best) and any(v[4] for v in best)
    full_lo,full_hi=upper["triangular_indices"]
    lower_count=upper_count=both_count=0
    denominators=[2,4,8,16,32,64,128,256]
    counts=[0]*len(denominators)
    minimum=None
    for t in range(full_lo,full_hi+1):
        y=tri(t)
        j=bisect_left(cs,y)
        k=bisect_left(values,y)
        b,p=nonprimes[j],primes[k]
        ec,ep=cs[j]-y,values[k]-y
        marked_c,marked_p=ec<b-t,ep<t+1
        lower_count+=marked_c
        upper_count+=marked_p
        if marked_c and marked_p:
            both_count+=1
            assert ec>0 and ep>0 and ec+ep<b
            z=Fraction(ec+ep,b)
            if minimum is None or z<minimum[0]:
                minimum=(z,t,ec,ep,b,p)
            for ix,den in enumerate(denominators):
                counts[ix]+=den*(ec+ep)<=b
    assert minimum is not None
    return dict(d=d,m=m,searched=[start,start+8191],indices=[best[0][0],best[-1][0]],
                length=len(best),min_fraction=str(min(v[1] for v in best)),
                max_gap_threshold=str(max(v[2] for v in best)),
                lower_gap_count=sum(v[3] for v in best),upper_gap_count=sum(v[4] for v in best),
                joint_gap_count=sum(v[3] and v[4] for v in best),
                full_interval=dict(triangular_indices=[full_lo,full_hi],lower_count=lower_count,
                    upper_count=upper_count,both_count=both_count,tolerance_denominators=denominators,
                    counts=counts,smallest_fraction=str(minimum[0]),smallest_at=minimum[1],
                    lower_excess=minimum[2],upper_excess=minimum[3],
                    nonprime_cutoff=minimum[4],prime_cutoff=minimum[5]))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cli=ArgumentParser(description=__doc__)
    for key in ("sieve","upper","lower","output"):
        cli.add_argument(key,type=Path)
    args=cli.parse_args()
    result=run(args.sieve,json.loads(args.upper.read_bytes())["decimal_interval"],
               json.loads(args.lower.read_bytes())[0])
    args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(result)
