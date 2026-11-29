"""Construct and verify a triangular coincidence in an explicitly modified set."""

from argparse import ArgumentParser
from json import dumps, loads
from math import isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve().parent


def triangle(n):
    return n*(n+1)//2


def factors(n):
    result = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d = 3 if d == 2 else d+2
    if n>1:
        result.append(n)
    return result


def prime_sums_at(cuts):
    """Independent odd Eratosthenes sieve, accumulating only at the two cutoffs."""
    limit = max(cuts)
    sieve = bytearray([1]) * ((limit+1)//2)
    sieve[0] = 0
    for p in range(3,isqrt(limit)+1,2):
        if sieve[p//2]:
            first = p*p//2
            sieve[first::p] = bytes(len(range(first,len(sieve),p)))
    sums, total, start = {}, 2, 1
    for cut in sorted(cuts):
        end = (cut+1)//2
        total += sum(2*i+1 for i in range(start,end) if sieve[i])
        sums[cut] = total
        start = end
    return sums


def exchange(center,side,change):
    for radius in range(abs(change)+1,abs(change)+100_000):
        near = center+side*(radius-abs(change))
        far = center+side*radius
        old,new = (near,far) if far-near==change else (far,near)
        if new%2==0 or factors(old)!=[old]:
            continue
        fs = factors(new)
        if len(fs)==2 and fs[0]>1000:
            assert new-old==change and prod(fs)==new
            return {"old_prime":old,"new_composite":new,"factors":fs,"radius":radius}
    raise ArithmeticError("no exchange in the search range")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--data",type=Path,default=HERE/"prime_nonprime_overlap_levels.json")
    cli.add_argument("--output",type=Path,default=HERE/"four_balanced_exchanges.json")
    args = cli.parse_args()
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    anchor = next(r for r in loads(args.data.read_bytes())["known"]["points"] if r["B"]==14_793_444)
    b,p,y = (anchor[k] for k in ("B","p","Y"))
    sums = prime_sums_at([b,p])
    assert factors(p)==[p] and factors(b)!=[b]
    assert triangle(b)-sums[b]==sums[p]==y
    floor = (isqrt(8*y+1)-1)//2
    distance,t = min((abs(triangle(t)-y),t) for t in range(floor-3,floor+4)
                     if (triangle(t)-y)%2==0)
    diff = triangle(t)-y
    assert distance>0 and triangle(t)==y+diff
    edits = [exchange(x,s,n) for x,n0 in ((b,-diff),(p,diff))
             for s,n in ((-1,n0),(1,-n0))]
    old = [e["old_prime"] for e in edits]
    new = [e["new_composite"] for e in edits]
    assert len(set(old+new))==8
    assert (b not in old+new) and (p not in old+new)
    for indices,center in (((0,1),b),((2,3),p)):
        assert sum(old[i] for i in indices)==sum(new[i] for i in indices)
        assert old[indices[0]] < center < old[indices[1]]
        assert new[indices[0]] < center < new[indices[1]]
    lo_end = max(old[:2]+new[:2])
    hi_start = min(old[2:]+new[2:])
    assert lo_end<hi_start
    def adjustment(n):
        return sum(v for v in new if v<=n)-sum(v for v in old if v<=n)
    def count_change(n):
        return sum(v<=n for v in new)-sum(v<=n for v in old)
    assert count_change(b)==count_change(p)==0 and adjustment(b)==-diff and adjustment(p)==diff
    assert y-adjustment(b)==y+adjustment(p)==triangle(t)
    record = {"B":b,"p":p,"original_overlap":y,"triangular_index":t,"modified_common_value":triangle(t),
              "true_prime_sums":sums,"value_change":diff,"exchanges":edits,
              "original_triple":False,"modified_triple":True}
    args.output.write_text(dumps(record,indent=2)+"\n",encoding="utf8")
    print(dumps(record))


if __name__ == "__main__":
    main()
