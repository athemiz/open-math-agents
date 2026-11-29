"""Verify a four-block exclusion certificate at an actual prime gap."""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
import json

from joint248_brackets import floor_tri, nearby, tri


def check(primes, totals, anchor, sieve):
    lo,hi=map(int,(anchor["base"],anchor["end"]))
    omitted=set(nearby(sieve,lo+1,hi))
    c0=tri(lo)-int(anchor["prime_sum_at_end"])+sum(omitted)
    c1=int(anchor["nonprime_sum_at_end"])
    a=bisect_right(totals,c0)+100
    b=bisect_left(totals,c1)-100
    i=max(range(a,b),key=lambda j:primes[j+1]-primes[j])
    g=primes[i+1]-primes[i]
    t0=floor_tri(totals[i])
    k=max(1,5*g*t0*t0//(31*primes[i]**2))
    assert k>=1 and 4*k<=100
    delta=max(1,(g*t0**2-6*k*primes[i]**2)*k//(8*t0**2))
    left,right=i-4*k,i+4*k-1
    least=floor_tri(totals[left]-delta)
    greatest=floor_tri(totals[right]+delta)+1
    low=Fraction(2*(primes[left]-2*delta),2*greatest+1)
    high=Fraction(2*(primes[right]+2*delta),2*least+1)
    assert low>0 and (high-low)*(8*k)**2<1
    assert 6*k*high**2+Fraction(4*delta,k)<g
    # Each potential common slope has denominator at most 8k. Distinct
    # fractions in this range differ by at least (8k)^(-2).
    cells=[]
    for shift in (-4,-2,1,3):
        start=i+shift*k
        end=start+k-1
        tlo=floor_tri((totals[start-1]+totals[start])//2)+1
        thi=floor_tri((totals[end]+totals[end+1])//2)
        dprime=min(min(y-tri(floor_tri(y)),tri(floor_tri(y)+1)-y) for y in totals[start:end+1])
        cells.append(dict(rank_offsets=[start-i,end-i],triangular_indices=[tlo,thi],
                          min_distance_of_prime_prefix_to_a_triangle=dprime))
    assert any(c["min_distance_of_prime_prefix_to_a_triangle"]>delta for c in cells)
    lower=[c0]
    for x in range(lo+1,hi+1):
        if x not in omitted:
            lower.append(lower[-1]+x)
    assert lower[-1]==c1
    for cell in cells:
        tlo,thi=cell["triangular_indices"]
        assert tlo<=thi and c0<tri(tlo)<=tri(thi)<c1
        ds=[]
        us=[]
        for t in range(tlo,thi+1):
            y=tri(t)
            jl=bisect_left(lower,y)
            jp=bisect_left(totals,y)
            ds.append(min(y-lower[jl-1],lower[jl]-y))
            us.append(min(y-totals[jp-1],totals[jp]-y))
        cell["min_distance_of_triangle_to_any_nonprime_prefix"]=min(ds)
        cell["min_distance_of_triangle_to_any_prime_prefix"]=min(us)
        assert min(ds)>0 and min(us)>=cell["min_distance_of_prime_prefix_to_a_triangle"]
    return dict(adjacent_primes=primes[i:i+2],gap=g,cell_size=k,threshold=delta,
                slope_lower=str(low),slope_upper=str(high),cells=cells)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cli=ArgumentParser(description=__doc__)
    for name in ("sieve","brackets","decimal","output"):
        cli.add_argument(name,type=Path)
    args=cli.parse_args()
    src=json.loads(args.brackets.read_bytes())["decimal_interval"]
    primes=nearby(args.sieve,*src["physical_prime_interval"])
    values=list(accumulate(primes,initial=int(src["prime_sum_before_interval"])))[1:]
    assert values[-1]==int(src["prime_sum_at_end"])
    result=check(primes,values,json.loads(args.decimal.read_bytes())[0],args.sieve)
    args.output.write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print(result)
