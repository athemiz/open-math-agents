"""Verify the signed-ratio certificates against the two genuine prime-sum envelopes."""

import argparse
import json
import sys
from fractions import Fraction
from math import ceil, floor, gcd, isqrt
from pathlib import Path

from scan_ratios import LOWER, classify, triangular


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/"raios-32-34"))
from locate import li_bounds, log_bounds


def small_controls(archive, limit):
    catalog = json.loads((archive/"cobertura_36t.json").read_bytes())
    extension = json.loads((archive/"coverage_to_36200b.json").read_bytes())
    assert extension["continuous_lower_cut"] == LOWER and extension["lower_pairs"] == 21
    assert not any(item["triangular_hits"] for item in extension["intervals"])
    prev = Fraction(0)
    result = []
    small = catalog["all_triangular_nonprime_pairs"]
    assert len(small) == 21 and small[0]["Endpoint"] == 1
    for row in small[1:]:
        b, t = row["Endpoint"], row["Index"]
        y = triangular(t)
        u = triangular(b)-y
        assert u > 0 and y == int(row["Sum"])
        lo, hi = Fraction(y-1,u), Fraction(y+1,u)
        assert prev < lo <= hi < Fraction(59,2)
        prev = hi
        count = sum(gcd(a,d) == 1 for d in range(1,limit+1)
                    for a in range(ceil(d*lo), floor(d*hi)+1))
        if count:
            result.append(dict(B=b,t=t,Y=y,U=u,slopes=count,upper_hit=row['Above']==0))
    return result


def certify(raw, archive):
    assert (raw['first_denominator'],raw['last_denominator'],raw['max_ratio']) == (1,128,232)
    assert raw['stats']['reduced_fractions'] == sum(gcd(a,d) == 1 for d in range(1,129)
                                                    for a in range(29*d+1,232*d+1))
    corners = []
    counts = {'above':0,'below':0,'open':0}
    for row in raw['rows']:
        b, t, a, d = (row[k] for k in ('B','t','a','d'))
        u = triangular(b)-triangular(t)
        assert abs(d*triangular(t)-a*u) <= d and gcd(a,d) == 1
        assert row == classify(b,t,a,d)
        counts[row['status']] += 1
        if row['status'] != 'open':
            continue
        w, _ = log_bounds(b)
        lo, hi = li_bounds(b)
        if b <= 10**19:
            error = Fraction(39, 5*isqrt(b))/w
            theorem = 'Büthe'
        else:
            error = Fraction(8, 10**8)/w
            theorem = 'Büthe and Broadbent et al.'
        error += Fraction(20_000_000,b*b)
        actual = Fraction(2*u,b*b)
        margin = max(actual-hi-error, lo-error-actual)
        assert margin > 0
        corners.append(dict(B=b,t=t,a=a,d=d,A=row['A'],source=theorem,
                            result='above' if actual > hi+error else 'below',
                            normalized_margin_floor_1e18=floor(margin*10**18)))
    assert all(counts[k] == raw['stats'][k] for k in counts)
    return dict(scan=raw['stats'],refined=corners,small=small_controls(archive,128))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan',type=Path)
    parser.add_argument('--research-root',type=Path,default=HERE.parents[1])
    parser.add_argument('--build',action='store_true')
    options = parser.parse_args()
    result = certify(json.loads(options.scan.read_bytes()),options.research_root)
    output = HERE/'signed_128.json'
    if options.build:
        output.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n',encoding='utf-8',newline='\n')
    else:
        assert result == json.loads(output.read_bytes())
    print('Classified', sum(result['scan'][k] for k in ('above','below','open')), 'models.')
    print('Small cutoffs with positive denominator sum:', [r['B'] for r in result['small']])
