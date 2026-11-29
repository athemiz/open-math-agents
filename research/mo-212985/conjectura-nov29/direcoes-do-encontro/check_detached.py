"""Resolve every integral strip candidate with genuine nonprime summands."""

import argparse
import json
from math import isqrt
from pathlib import Path

from check_anchor import HERE, WORK, bounds, tool_value, triangle


def prime_flags(start,end):
    top = isqrt(end)
    small = bytearray([1])*(top+1)
    small[:2] = bytes(2)
    for q in range(2,isqrt(top)+1):
        if small[q]:
            small[q*q::q] = bytes((top-q*q)//q+1)
    flags = bytearray([1])*(end-start+1)
    for q in range(2,top+1):
        if small[q]:
            first = max(q*q,(start+q-1)//q*q)
            if first <= end:
                flags[first-start::q] = bytes((end-first)//q+1)
    return flags


def check(inputs, end):
    points = []
    band = bounds(inputs,end,points)
    assert len(points) == band["integral_strip_points"]
    j0, b, c = (inputs[key] for key in ("lower_rank","B","C"))
    targets = {j for _,_,j in points}
    assert targets and min(targets) >= j0
    hi = b+2*(max(targets)-j0)
    matches = {j0:(b,c)} if j0 in targets else {}
    rank = j0
    for cutoff,prime in enumerate(prime_flags(b+1,hi),b+1):
        if prime:
            continue
        c += cutoff
        rank += 1
        if rank in targets:
            matches[rank] = (cutoff,c)
    rows = []
    for h,t,j in points:
        cutoff,total = matches[j]
        rows.append(dict(prime_rank_offset=h,t=t,j=j,B=cutoff,difference=total-triangle(t)))
    return dict(start=inputs["start"],end=end,prime_ranks_added=band["prime_ranks_added"],
                lower_end=hi,lower_end_rank=rank,lower_end_sum=c,
                smallest_absolute_difference=min(abs(row["difference"]) for row in rows),
                lower_matches=[row for row in rows if row["difference"] == 0],
                candidate_count=len(rows),candidates=rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchor",type=Path,default=HERE/"joint-bands.json")
    parser.add_argument("--end",type=int,default=10**15+10**7)
    parser.add_argument("--oracle",action="store_true")
    parser.add_argument("--sums",type=Path,default=WORK/"primesum-1.8/primesum.exe")
    parser.add_argument("--counts",type=Path,default=WORK/"primecount-9.1/primecount.exe")
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    doc = json.loads(args.anchor.read_text(encoding="utf8"))
    record = check(doc.get("inputs",doc),args.end)
    if args.oracle:
        hi = record["lower_end"]
        assert triangle(hi)-tool_value(args.sums,hi,"-d") == record["lower_end_sum"]
        assert hi-tool_value(args.counts,hi,"--gourdon") == record["lower_end_rank"]
    if args.output:
        args.output.write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    print(json.dumps({key:v for key,v in record.items() if key != "candidates"}))
