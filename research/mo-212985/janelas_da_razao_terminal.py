"""Check second hits with fixed (2p+1)/(2t+1), using nonprime endpoints."""
import argparse
from decimal import Decimal
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from reduced_counts import Interval, ONE, TWO
from razoes_dos_extremos import exp_interval, prime_share_reciprocal


def endpoint_windows(ratio):
    n, d = ratio.numerator, ratio.denominator
    r = Interval(n)/Interval(d)
    rr = r*r
    center = rr+Interval("0.5")
    if not (32 < center.lo and center.hi < 43):
        raise ValueError("this verifier supports 32 < R²+1/2 < 43")
    # z_p = R²+(R²-1)/(4t(t+1)), where t>3e13 for a second hit.
    required = rr+Interval(0,"1e-13")
    coarse = center+Interval(0,"0.021")
    boxes = [coarse]
    kept = []
    while boxes:
        box = boxes.pop()
        z = prime_share_reciprocal(box)
        if z.lo > required.hi or z.hi < required.lo:
            continue
        if box.hi-box.lo <= Decimal("0.00002"):
            kept.append(box)
        else:
            mid = (box.lo+box.hi)/2
            boxes.extend((Interval(box.lo,mid),Interval(mid,box.hi)))
    if not kept:
        return None
    w = Interval(min(x.lo for x in kept),max(x.hi for x in kept))
    p = exp_interval(w)
    t = ((TWO*p+ONE)/r-ONE)/TWO
    # t<b<2t for the second hit. C(b)=T(b)*(1-1/z_b)=T(t).
    b = Interval(t.lo,(TWO*t).hi)
    for _ in range(8):
        zb = prime_share_reciprocal(b.log())
        product = t*(t+ONE)/(ONE-ONE/zb)
        b = b.intersection(((ONE+Interval(4)*product).sqrt()-ONE)/TWO)
    return dict(p_window=p.integers(),t_window=t.integers(),b_window=b.integers())


def check(args):
    reports = []
    with TemporaryDirectory() as scratch:
        target = Path(scratch)/"scan.json"
        for value in args.ratios:
            r = Fraction(value)
            entry = dict(ratio=str(r),windows=endpoint_windows(r))
            print(json.dumps(entry),flush=True)
            if args.primesum and entry["windows"]:
                lo,hi = entry["windows"]["b_window"]
                cmd = [sys.executable,str(Path(__file__).with_name("busca_em_blocos.py")),
                       str(lo-1),str(hi),"--jobs",str(args.jobs),"--width",str(args.width),
                       "--library",str(args.library),"--primesum",str(args.primesum),
                       "--output",str(target)]
                subprocess.run(cmd,check=True)
                scan = json.loads(target.read_text(encoding="utf8"))
                assert (scan["start_exclusive"],scan["end_inclusive"]) == (lo-1,hi)
                entry["scan"] = scan
            reports.append(entry)
            if args.output:
                args.output.write_text(json.dumps(reports,indent=2)+"\n",encoding="utf8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ratios",nargs="+")
    parser.add_argument("--library",type=Path)
    parser.add_argument("--primesum",type=Path)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--jobs",type=int,default=2)
    parser.add_argument("--width",type=int,default=256)
    args = parser.parse_args()
    if bool(args.library) != bool(args.primesum):
        parser.error("pass both --library and --primesum to scan")
    check(args)
