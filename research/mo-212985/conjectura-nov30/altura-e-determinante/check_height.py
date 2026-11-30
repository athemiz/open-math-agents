#!/usr/bin/env python3
"""Enclose the exceptional height, prepare integer cells, and replay PA points."""

import argparse
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd, isqrt
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("norm", HERE.parent / "norma-excepcional/check_exceptional_norm.py")
norm = module_from_spec(spec)
spec.loader.exec_module(norm)
K, ceil = norm.K, norm.ceil
RHO_LO, RHO_HI = Q("63.94541367"), Q("63.94541379")
B_ERROR, M_ERROR = Q("645e-12"), Q("543e-12")
TINY = Q("1e-20")
LOG_CENTER = Q("65.44932405")
RHO_CENTER = (RHO_LO + RHO_HI)/2
SCALE = 10**17
PAIRS = [(31, 4401, 278189), (31, 5285, 334067), (62, 7697, 973061), (62, 8139, 1028939)]


def exp_bounds(z):
    total = term = Q(1)
    for i in range(1, 226):
        term *= z/i
        total += term
    assert 0 < z < 227
    return total, total + term*z/226/(1-z/227)


EXP_CENTER = exp_bounds(LOG_CENTER)
EXP_CENTER = int(EXP_CENTER[0]), ceil(EXP_CENTER[1])


def exponentiate(lo, hi):
    left, right = lo-LOG_CENTER, hi-LOG_CENTER
    assert -Q(1, 1000) < left <= right < Q(1, 1000)
    lower = ceil(EXP_CENTER[0]*(1+left))
    upper = int(EXP_CENTER[1]*(1+right+right*right))
    return lower, upper


def logarithmic_window(rlo, rhi, b_error=B_ERROR, m_error=M_ERROR):
    dlo = norm.log_bounds(K*rlo)[0]/2
    dhi = norm.log_bounds(K*rhi)[1]/2
    blo = norm.inverse(rlo+1-b_error-TINY)[0]
    bhi = norm.inverse(rhi+1+b_error+TINY)[1]
    mlo = norm.inverse(K*(rlo+1)-m_error-2*TINY)[0]
    mhi = norm.inverse(K*(rhi+1)+m_error+2*TINY)[1]
    return max(blo, mlo-dhi-TINY), min(bhi, mhi-dlo+TINY)


def height(rlo, rhi, b_error=B_ERROR, m_error=M_ERROR):
    lo, hi = logarithmic_window(rlo, rhi, b_error, m_error)
    if lo > hi:
        return None
    return exponentiate(lo, hi)


def check_pair(c, a0, b0, b_error=B_ERROR, m_error=M_ERROR):
    g, r, s = a0*b0, c*a0*a0, (62//c)*b0*b0
    assert gcd(r,s) == 1
    rho = Q((s-r)**2, 4*r*s)
    interval = height(rho,rho,b_error,m_error)
    row = dict(c=c, a0=a0, b0=b0, g=g, rho=str(rho), height=interval, progressions=[])
    if interval is None:
        return row
    bmin, bmax = interval
    for sign in (-1,1):
        p0 = (-16*sign*pow(s,-1,r)) % r
        q0 = (16*sign+s*p0)//r
        start = ceil(Q(2*bmin+1-g*(p0+q0),g*(r+s)))
        end = (2*bmax+1-g*(p0+q0))//(g*(r+s))
        points = []
        for index in range(start, end+1):
            p, q = p0+r*index, q0+s*index
            raw_m = s*q-r*p
            failures = []
            if (p+q)%2 == 0:
                failures.append("parity")
            if raw_m%31:
                failures.append("terminal_divisibility")
            if not failures:
                if p*q%62 or p*q//62%8 != 1 or gcd(p*q//62,g) != 1:
                    failures.append("common_divisor")
            points.append(dict(index=index,p=p,q=q,raw_m_mod_31=raw_m%31,failures=failures))
        row["progressions"].append(dict(sign=sign,first_index=start,last_index=end,points=points))
    return row


def ratio_rho(w):
    z = 62*w*w
    return (z-1)**2/(4*z)


def floor_sum(n, denominator, slope, offset):
    total = 0
    while True:
        div, slope = divmod(slope,denominator)
        total += div*n*(n-1)//2
        div, offset = divmod(offset,denominator)
        total += div*n
        end = n*slope+offset
        if end < denominator:
            return total
        n, offset = divmod(end,denominator)
        denominator, slope = slope, denominator


def odd_pairs(bound,c,wlo,whi):
    n = (bound+1)//2
    top = floor_sum(n,2*SCALE,2*c*whi,c*whi-SCALE)
    bottom = floor_sum(n,2*SCALE,2*c*wlo,c*wlo-SCALE-1)
    return top-bottom


def verify_input_errors():
    norm.check_analytic_margins()
    refinement = HERE.parent / "intervalo-da-excecao/intervalo_da_excecao.py"
    source = spec_from_file_location("refinement",refinement)
    finer = module_from_spec(source)
    source.loader.exec_module(finer)
    lo_b, hi_b = Q("65.44932"), Q("65.44933")
    lo_m, hi_m = Q("67.54"), Q("67.56")
    old_low, old_high = logarithmic_window(norm.RHO_LO,norm.RHO_HI,Q("2.65e-9"),Q("2.65e-9"))
    assert lo_b < old_low < old_high < hi_b
    d0 = norm.log_bounds(K*norm.RHO_LO)[0]/2
    d1 = norm.log_bounds(K*norm.RHO_HI)[1]/2
    assert lo_m < lo_b+d0-TINY and hi_b+d1+TINY < hi_m
    assert finer.reciprocal_error(lo_b,hi_b) < B_ERROR
    assert finer.reciprocal_error(lo_m,hi_m) < M_ERROR
    slack = (B_ERROR+M_ERROR+3*TINY)/Q(".999") + TINY
    assert norm.residual_bounds(RHO_LO)[1] < -slack
    assert norm.residual_bounds(RHO_HI)[0] > slack


def cell_config(cells, min_p):
    root_lo, root_hi = norm.sqrt_bounds(62)
    sqrt_lo = norm.sqrt_bounds(RHO_LO)[0] + norm.sqrt_bounds(RHO_LO+1)[0]
    sqrt_hi = norm.sqrt_bounds(RHO_HI)[1] + norm.sqrt_bounds(RHO_HI+1)[1]
    w0 = int((sqrt_lo/root_hi)*SCALE)
    w1 = ceil((sqrt_hi/root_lo)*SCALE)
    width = ceil(Q(w1-w0,cells))
    table = []
    for i in range(cells):
        low, high = Q(w0+i*width,SCALE), Q(min(w1,w0+(i+1)*width),SCALE)
        assert low <= high
        rlo, rhi = max(RHO_LO,ratio_rho(low)), min(RHO_HI,ratio_rho(high))
        heights = height(rlo,rhi) if rlo <= rhi else None
        if heights is None:
            table.append(None)
            continue
        blo, bhi = heights
        hlo = ceil(Q(2*blo+1)/(1+62*high*high+5*TINY))
        hhi = int(Q(2*bhi+1)/(1+62*low*low-5*TINY))
        table.append([str(hlo),str(hhi)])
    max_h = max(int(row[1]) for row in table if row)
    coefficients = (1,2,31,62)
    limits = [isqrt(max_h*SCALE//(min_p*c*w0)) for c in coefficients]
    counts = [odd_pairs(n,c,w0,w1) for n,c in zip(limits,coefficients)]
    return dict(scale=SCALE, w_low=w0, w_high=w1, cell_width=width,
                min_p=min_p, h_intervals=table, limits=limits, full_odd_pair_counts=counts)


def check_scan_point(point):
    c, a0, b0, sign = (int(point[key]) for key in ("c","a0","b0","sign"))
    p, q, m = (int(point[key]) for key in ("p","q","m"))
    g = a0*b0
    r, s = c*a0*a0, (62//c)*b0*b0
    assert p>0 and q>p and sign in {-1,1}
    assert r*q-s*p == 16*sign and s*q-r*p == 31*m
    assert (p+q)%2 == 1 and gcd(p,q) == 1 and m%2 == 1 and m>0
    assert p*q%62 == 0 and (p*q//62)%8 == 1 and gcd(g,p*q//62) == 1
    b = (g*(p+q)-1)//2
    t = (g*(q-p)-1)//2
    assert m>b>t>0
    u = g*g*p*q//2
    y = t*(t+1)//2
    assert y+u == b*(b+1)//2
    rho = Q((s-r)**2,4*r*s)
    if not RHO_LO < rho < RHO_HI:
        return {"reason":"rho_outside"}
    enclosure = height(rho,rho)
    if enclosure is None or not enclosure[0] <= b <= enclosure[1]:
        return {"reason":"height_outside"}
    for cutoff, mass, error in ((b,u,B_ERROR),(m,y+(m if sign<0 else 0),M_ERROR)):
        low,high = norm.log_bounds(cutoff)
        assert 64 < low <= high < 70
        value = Q(cutoff*(cutoff+1),2*mass)
        if not norm.reciprocal_model(low)-error < value < norm.reciprocal_model(high)+error:
            return {"reason":"mass_enclosure", "cutoff":cutoff}
    for base in (2,3,5,7,11,13,17,19,23,29):
        if pow(base,m-1,m)!=1:
            return {"reason":"composite_terminal", "fermat_witness":base, "m":m}
    return {"reason":"unresolved", "B":b,"t":t,"m":m}


def audit_scan(config, scan):
    assert config == cell_config(len(config['h_intervals']),config['min_p'])
    assert scan["denominators"] == sum((n+1)//2 for n in config['limits'])
    assert scan["odd_pairs"] == sum(config['full_odd_pair_counts'])
    assert scan["progression_points"] == len(scan["candidates"]) + len(scan["rejected_progression_points"])
    slow = [check_pair(*pair) for pair in scan["needs_big_integer_replay"]]
    assert all(point["failures"] for row in slow for branch in row["progressions"] for point in branch["points"])
    rejected = scan["rejected_progression_points"]
    for point in rejected:
        c,a,b,p,q,sign = (int(point[key]) for key in ("c","a0","b0","p","q","sign"))
        r,s = c*a*a,(62//c)*b*b
        assert r*q-s*p == 16*sign
        assert rejection(p,q,s*q-r*p,a*b) == point["reason"]
    checked = [{**point, **check_scan_point(point)} for point in scan["candidates"]]
    return {"min_p":config["min_p"],"checked_candidates":checked,"checked_rejections":rejected,
            "unresolved":[row for row in checked if row["reason"]=="unresolved"]}


def rejection(p,q,raw_m,g):
    if (p+q)%2 == 0:
        return "parity"
    m,remainder = divmod(raw_m,31)
    if remainder or m<=0 or m%2==0:
        return "terminal_divisibility"
    d,remainder = divmod(p*q,62)
    if remainder or d%8!=1:
        return "common_divisor_mod_8"
    if gcd(d,g)!=1:
        return "common_divisor_coprimality"
    return None


def pilot_reference(config, low, high):
    """Independent integer replay using unbounded arithmetic and built-in inversion."""
    counts = {key:0 for key in ("denominators","odd_pairs","nonempty_integer_height",
                                "coprime_after_height","progression_points")}
    records,rejected = [],[]
    for c,limit in zip((1,2,31,62),config["limits"]):
        for a0 in range(low|1,min(high,limit)+1,2):
            counts["denominators"] += 1
            start = ceil(Q(c*a0*config["w_low"],config["scale"]))
            end = c*a0*config["w_high"]//config["scale"]
            for b0 in range(start|1,end+1,2):
                counts["odd_pairs"] += 1
                w = Q(b0,c*a0)*config["scale"]
                cell = int((w-config["w_low"])/config["cell_width"])
                cell = min(cell,len(config["h_intervals"])-1)
                interval = config["h_intervals"][cell]
                if not interval:
                    continue
                g = a0*b0
                low_p = max(config["min_p"],ceil(Q(int(interval[0]),g)))
                high_p = int(interval[1])//g
                assert high_p < 2**64
                if high_p < low_p:
                    continue
                counts["nonempty_integer_height"] += 1
                r,s = c*a0*a0,(62//c)*b0*b0
                if gcd(r,s)!=1:
                    continue
                counts["coprime_after_height"] += 1
                for sign in (-1,1):
                    first = low_p + (-16*sign*pow(s,-1,r)-low_p)%r
                    for p in range(first,high_p+1,r):
                        counts["progression_points"] += 1
                        q,remainder = divmod(s*p+16*sign,r)
                        assert remainder == 0
                        record = dict(c=c,a0=a0,b0=b0,sign=sign,p=p,q=str(q))
                        reason = rejection(p,q,s*q-r*p,g)
                        if reason:
                            rejected.append({**record,"reason":reason})
                        else:
                            records.append({**record,"m":str((s*q-r*p)//31)})
    return {**counts,"needs_big_integer_replay":[],"candidates":records,
            "rejected_progression_points":rejected}


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int)
    parser.add_argument("--min-p", type=int, default=50000001)
    parser.add_argument("--audit-scan", nargs=2, type=Path, metavar=("CELLS","SCAN"))
    parser.add_argument("--reference", nargs=2, type=int, metavar=("FIRST_A0","LAST_A0"))
    parser.add_argument("--input-cells", type=Path, default=HERE / "cells.json")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--check", type=Path)
    options = parser.parse_args()
    verify_input_errors()
    if options.reference:
        config = json.loads(options.input_cells.read_text(encoding="utf-8-sig"))
        result = pilot_reference(config,*options.reference)
    elif options.audit_scan:
        config, scan = (json.loads(path.read_text(encoding="utf-8-sig")) for path in options.audit_scan)
        result = audit_scan(config,scan)
    elif options.cells:
        result = cell_config(options.cells, options.min_p)
    else:
        refined = [check_pair(*pair) for pair in PAIRS]
        assert all(row["height"] is None for row in refined)
        broad_error = Q("2.65e-9")
        previous = [check_pair(*pair,broad_error,broad_error) for pair in PAIRS]
        assert all(point["failures"] for row in previous for data in row["progressions"] for point in data["points"])
        result = {"refined":refined,"broadbent":previous}
    if options.check:
        assert json.loads(options.check.read_text(encoding="utf-8")) == json.loads(json.dumps(result))
    raw = json.dumps(result, indent=2)+"\n"
    if options.output:
        options.output.write_text(raw,encoding="utf-8")
    print(raw,end="")


if __name__ == "__main__":
    main()
