"""Certify integer exclusions for the square classes when the odd part of p+1 is prescribed."""
from argparse import ArgumentParser
from functools import cache
from math import isqrt
from cofator_binario_do_prefixo import integer_log_bounds, SCALE as LOG_GRID


S = 10**36
PAD = S // 10**13
ONE = (S,S)


@cache
def log_integer(n):
    lo,hi=integer_log_bounds(n)
    return lo*(S//LOG_GRID),hi*(S//LOG_GRID)


LOG_TWO = log_integer(2)
LOG_SCALE = log_integer(S)


def up(a,b):
    return -((-a)//b)


def mul(x,y):
    assert min(x+y)>=0
    return x[0]*y[0]//S, up(x[1]*y[1],S)


def div(x,y):
    assert x[0]>=0 and y[0]>0
    return x[0]*S//y[1], up(x[1]*S,y[0])


def sqrt_i(x):
    assert x[0]>=0
    return isqrt(x[0]*S), isqrt(x[1]*S)+1


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def sub(x,y):
    return x[0]-y[1],x[1]-y[0]


def log_i(x):
    return (log_integer(x[0])[0]-LOG_SCALE[1],log_integer(x[1])[1]-LOG_SCALE[0])


def prime_sum_ratio(log_x):
    """Axler bounds for 2P(x)/x² in the range used here."""
    v = div(ONE,log_x)
    half = (S//2,S//2)
    cubic = add(half,mul(v,(3*S//10,53*S//40)))
    return mul(v,add(ONE,mul(v,add(half,mul(v,cubic)))))


@cache
def geometry(m,j0,j1):
    log_m = log_integer(m)
    log_L = log_m[0]+j0*LOG_TWO[0],log_m[1]+j1*LOG_TWO[1]
    inv_L = up(S,m*(1<<min(j0,128)))
    ep = mul((S-2*inv_L,S),prime_sum_ratio((log_L[0]-2*inv_L,log_L[1])))
    root = sqrt_i(ep)
    alpha = root[0]-inv_L,root[1]+inv_L
    beta = alpha[0],S//5
    for _ in range(3):
        log_b=add(log_L,log_i(beta))
        ratio=prime_sum_ratio(log_b)
        inv_b=min(PAD,up(inv_L*S,beta[0]))
        improved=sqrt_i(div(ep,sub((S,S+inv_b),ratio)))
        beta=max(beta[0],improved[0]),min(beta[1],improved[1])
        if beta[0]>beta[1]:
            return None
    return alpha,(beta[0],beta[1]+inv_L)


def enclosure(m,sign,j0,j1):
    pair=geometry(m,j0,j1)
    if pair is None:
        return None
    a,c=pair
    op=sub if sign==1 else add
    v=add(sqrt_i(mul(a,op(ONE,c))),sqrt_i(mul(c,op(ONE,a))))
    lo,hi=mul(v,v)
    return m*m*lo,m*m*hi


def v2(n):
    return (n & -n).bit_length()-1


def small_primes(top):
    flags=bytearray([1])*(top+1)
    flags[:2]=bytes(2)
    for p in range(2,isqrt(top)+1):
        if flags[p]:
            flags[p*p::p] = bytes((top-p*p)//p+1)
    return [i for i in range(3,top+1,2) if flags[i]]


def scan(m,primes):
    assert m%2 and 1<=m<=80
    jmin = 1
    while m*2**jmin-1<=180_000_000_000_000:
        jmin+=1
    visited = 0
    candidates=[]
    def visit(sign,lo,hi):
        nonlocal visited
        visited+=1
        bounds=enclosure(m,sign,lo,hi)
        if bounds is None:
            return
        targets=[w for w in range(max(1,up(bounds[0],S)),bounds[1]//S+1) if v2(w)%2==0]
        if not targets:
            return
        if hi>lo:
            mid=(lo+hi)//2
            visit(sign,lo,mid)
            visit(sign,mid+1,hi)
            return
        factor=next((r for r in primes if (m*pow(2,lo,r)-1)%r==0),None)
        if factor is None and lo<=12000:
            p=m*2**lo-1
            if pow(2,p-1,p)!=1:
                factor="Fermat base 2"
        for w in targets:
            candidates.append((lo,sign,w,factor))
    for sign in (-1,1):
        visit(sign,jmin,64*m**4)
    return visited,candidates


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("odd_parts",type=int,nargs="*",default=[3,5,7])
    parser.add_argument("--factor-bound",type=int,default=10000)
    parser.add_argument("--json",help="write all singleton candidates and their exclusion witnesses")
    options=parser.parse_args()
    primes=small_primes(options.factor_bound)
    results=[]
    for m in options.odd_parts:
        count,candidates=scan(m,primes)
        remaining=[(j,e,w) for j,e,w,r in candidates if r is None]
        print(m,count,len(candidates),remaining,flush=True)
        results.append({"odd_part":m,"intervals":count,"singleton_candidates":candidates})
        geometry.cache_clear()
        log_integer.cache_clear()
    if options.json:
        import json
        from pathlib import Path
        Path(options.json).write_text(json.dumps(results,indent=2)+"\n",encoding="utf8")
