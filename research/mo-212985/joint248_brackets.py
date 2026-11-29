"""Enclose triangular targets between true prime and nonprime prefix sums."""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from math import isqrt, log, sqrt
from pathlib import Path
from subprocess import check_output
import json


def tri(n):
    return n*(n+1)//2


def floor_tri(y):
    return (isqrt(8*y+1)-1)//2


def exact(exe, n, method):
    return int(check_output([str(exe),str(n),"-t4",method]))


def nearby(exe, lo, hi):
    return [int(v) for v in check_output([str(exe),str(lo),str(hi),"-p1","-q"]).split()]


def upper(ps, sieve, first, last):
    start, end = tri(first),tri(last)
    center = (start+end)//2
    x = int(sqrt(2*center)*sqrt(log(first)))
    # The approximate inverse only chooses where to count. All output uses
    # genuine prime sums and integer comparisons at the two endpoints.
    for _ in range(12):
        s = exact(ps,x,"--deleglise_rivat")
        dx = int((center-s)*log(x)/x)
        if abs(dx)<50000:
            break
        x+=dx
    else:
        raise ArithmeticError("Prime-sum inverse did not approach the target")
    width = max(100000, int((end-start)*log(x)/x)+100000)
    while True:
        primes = nearby(sieve,x-width,x+width)
        split = bisect_right(primes,x)
        lower_anchor=s-sum(primes[:split])
        if lower_anchor+primes[0] < start and lower_anchor+sum(primes) > end:
            break
        width*=2
    total=lower_anchor
    values=[]
    hits=[]
    for p in primes:
        total+=p
        values.append(total)
        if start<=total<=end:
            t=floor_tri(total)
            if tri(t)==total:
                hits.append([t,p])
    assert values[split-1]==s if split else lower_anchor==s
    assert exact(ps,x+width,"--lmo")==values[-1]
    first_inside=bisect_left(values,start)
    last_inside=bisect_right(values,end)
    def bracket(t):
        target=tri(t)
        i=bisect_left(values,target)
        return dict(t=t,prev=primes[i-1],p=primes[i],below=target-values[i-1],above=values[i]-target)
    return (dict(triangular_indices=[first,last],physical_prime_interval=[x-width,x+width],
                 prime_sum_before_interval=str(lower_anchor),prime_sum_at_end=str(total),
                 prime_prefixes_between_targets=last_inside-first_inside,upper_hits=hits),bracket)


def run(ps,sieve,short,decimal):
    a,b=short["excluded_physical_interval"]
    omitted=set(nearby(sieve,a-1,b+1))
    c=tri(a-1)-exact(ps,a-1,"--deleglise_rivat")
    sums=[c]
    for n in range(a,b+1):
        if n not in omitted:
            c+=n
        sums.append(c)
    assert sums[-1]==tri(b)-exact(ps,b,"--lmo")
    lo,hi=floor_tri(sums[1])+1,floor_tri(sums[-1])
    first,bracket=upper(ps,sieve,lo,hi)
    samples=[]
    for t in range(lo,hi+1):
        y=tri(t)
        j=bisect_left(sums,y)
        assert 1<=j<len(sums)
        row=bracket(t)
        row["lower_distance"]=min(y-sums[j-1],sums[j]-y)
        assert row["lower_distance"]>=short["minimum_distance_to_a_triangular"]
        samples.append(row)
    first["joint_samples"]=samples
    first["upper_middle_half_count"]=sum(4*min(row["below"],row["above"])>=row["p"] for row in samples)
    first["minimum_lower_distance"]=min(row["lower_distance"] for row in samples)
    base,stop=int(decimal["base"]),int(decimal["end"])
    c0=tri(base)-int(decimal["prime_sum_at_end"])+sum(nearby(sieve,base+1,stop))
    c1=int(decimal["nonprime_sum_at_end"])
    lo,hi=floor_tri(c0)+1,floor_tri(c1)
    second,bracket=upper(ps,sieve,lo,hi)
    rows=[]
    for candidate in decimal["possible_ranks"]:
        t=candidate["index"]
        assert lo<=t<=hi
        row=bracket(t)
        row.update(rank=candidate["rank"],lower_signed_distance=candidate["signed_distance"])
        rows.append(row)
    second["lower_candidates"]=rows
    return dict(short_interval=first,decimal_interval=second)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cli=ArgumentParser(description=__doc__)
    for key in ("primesum","primesieve","short_file","decimal_file","output"):
        cli.add_argument(key,type=Path)
    a=cli.parse_args()
    obj=run(a.primesum,a.primesieve,json.loads(a.short_file.read_bytes()),json.loads(a.decimal_file.read_bytes())[0])
    a.output.write_text(json.dumps(obj,indent=2)+"\n",encoding="utf8")
    for name, row in obj.items():
        print(name,row["triangular_indices"],row["prime_prefixes_between_targets"],row["upper_hits"])
