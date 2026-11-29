"""Verify the last-prime exception and factor checks at the known lower triangular sums."""

from argparse import ArgumentParser
from json import dumps,loads
from math import isqrt,prod
from pathlib import Path
from subprocess import check_output

from isolated_arithmetic_checks import factors,prime,sieve,triangle


HERE = Path(__file__).resolve().parent
LIMIT = 6_034_256


def complete_small_gaps():
    primes = sieve(LIMIT+4096)
    flags = bytearray(primes[-1]+1)
    for q in primes:
        flags[q] = 1
    stop = next(q for q in primes if q>=LIMIT)
    lower,upper,last = 0,0,None
    records = []
    for b in range(1,stop):
        if flags[b]:
            upper += b
            last = b
            continue
        lower += b
        if b<4:
            continue
        if isqrt(8*lower+1)**2==8*lower+1:
            records.append({"B":b,"Y":lower,"last_prime":last,"Y_mod_q":lower%last,"P_mod_q":upper%last})
    assert [r["Y"] for r in records if r["Y_mod_q"]==0]==[28]
    assert all(r["P_mod_q"] for r in records)
    return {"B_scanned_inclusive":stop-1,"first_prime_at_or_above_threshold":stop,
            "triangular_nonprime_prefixes_for_B_at_least_4":records}


def double_count(exe,n):
    values = [int(check_output([str(exe),str(n),algo,"-t1"],text=True).strip())
              for algo in ("--gourdon","--deleglise-rivat")]
    assert values[0]==values[1]
    return values[0]


def strip(row,primes,exe):
    b,t,y = row["Endpoint"],row["Index"],int(row["Sum"])
    h,j = b-t,b+t+1
    u = triangle(b)-y
    assert h*j==2*u and 2*t>=b and y==triangle(t)
    found = {}
    for label,values in (("U",(h,j)),("Y",(t,t+1)),("T_B",(b,b+1))):
        large = []
        for n in values:
            decomposition = factors(n,primes)
            assert prod(p**e for p,e in decomposition)==n
            large.extend(p for p,e in decomposition for _ in range(e) if t+1<p<=b)
        found[label] = large
    midpoint = j//2
    expected = [midpoint] if j%2==0 and t+1<midpoint<=b and prime(midpoint,primes) else []
    assert found=={"U":expected,"Y":[],"T_B":[]}
    count = double_count(exe,b)-double_count(exe,t+1)
    return {"B":b,"t":t,"Y":y,"number_of_primes_in_strip":count,"divisors_in_strip":found}


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--coverage",type=Path,default=HERE/"cobertura_36t.json")
    cli.add_argument("--primecount",required=True,type=Path)
    cli.add_argument("--output",type=Path,default=HERE/"terminal_prime_strip.json")
    args = cli.parse_args()
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    rows = [r for r in loads(args.coverage.read_bytes())["all_triangular_nonprime_pairs"] if r["Endpoint"]>=4]
    primes = sieve(isqrt(max(2*r["Endpoint"]+1 for r in rows))+1)
    data = {"threshold":LIMIT,"complete_small_gaps":complete_small_gaps(),
            "strips":[strip(row,primes,args.primecount.resolve()) for row in rows]}
    args.output.write_text(dumps(data,indent=2)+"\n",encoding="utf8")
    print("Small gaps through",data["complete_small_gaps"]["B_scanned_inclusive"],
          "strips",len(rows),"largest",data["strips"][-1])


if __name__=="__main__":
    main()
