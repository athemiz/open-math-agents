#!/usr/bin/env python3
"""Reproduce the explicit cubic obstruction in the archived two-way overlap."""

import argparse
from fractions import Fraction as Q
import json
from math import gcd, isqrt
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
CATALOG = HERE.parents[1] / "auditoria_normas_a154587.json"
B, P, TARGET, U = 83_961_758, 357_198_967, 3_325_997_869_054_417, 198_790_576_151_744
Q1, Q2 = 56_533, 470_662_800_397
D = Q1*Q2
SECOND_PRIME = 2_169_100_361_850_581
POINT = (3_045_254_562_641, 13_435, 79_108_878)
F = [-43_568_239_712, -27_843_060, -1, 1]
INDEX = 1148
LOCAL_WITNESSES = {4:17, 414:67, 423:7, 142511:610633, 164637:10999092337,
                   4031808:341339, 4878612:3, 14793444:20982733,
                   77569266495:37, 310800308114:691, 499848655087:193}


def prime(n):
    return n==2 or (n>2 and n%2==1 and all(n%k for k in range(3,isqrt(n)+1,2)))


def symbol(n,l):
    residue=pow(n%l,(l-1)//2,l)
    assert residue in (0,1,l-1)
    return -1 if residue==l-1 else residue


def trim(poly):
    while poly and poly[-1]==0:
        poly.pop()
    return poly


def remainder(poly, divisor, modulus):
    poly=trim([a%modulus for a in poly])
    divisor=trim([a%modulus for a in divisor])
    leading=pow(divisor[-1],-1,modulus)
    while len(poly)>=len(divisor):
        offset=len(poly)-len(divisor)
        q=poly[-1]*leading % modulus
        for i,a in enumerate(divisor):
            poly[offset+i]=(poly[offset+i]-q*a)%modulus
        trim(poly)
    return poly


def polynomial_gcd(poly, divisor, modulus):
    while divisor:
        poly,divisor=divisor,remainder(poly,divisor,modulus)
    leading=pow(poly[-1],-1,modulus)
    return [a*leading%modulus for a in poly]


def multiply(left,right):
    terms=[0]*(len(left)+len(right)-1)
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            terms[i+j]+=a*b
    return terms


def frobenius_x(modulus):
    power,result=[0,1],[1]
    exponent=modulus
    while exponent:
        if exponent%2:
            result=remainder(multiply(result,power),F,modulus)
        power=remainder(multiply(power,power),F,modulus)
        exponent//=2
    result.extend([0]*(3-len(result)))
    return result


def cubic_data():
    c,b,a,_=F
    discriminant=a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
    assert discriminant==D*INDEX**2
    assert gcd(INDEX,P*D)==1
    # Coordinates in the power basis of the order generator omega.
    x=[Q(0),Q(1)]
    omega=[Q(-18_561_152,INDEX),Q(-2665,INDEX),Q(1,INDEX)]
    expected=[(18_561_152,2665,1148),(-5_120_792,1901,-2664),(54_506_490,-8872,-1901)]
    for (left,right),answer in zip(((x,x),(x,omega),(omega,omega)),expected):
        product=multiply(left,right)
        while len(product)>3:
            leading=product.pop()
            offset=len(product)-3
            for i in range(3):
                product[offset+i]-=leading*F[i]
        i,j,k=product
        assert (i+k*18_561_152,j+k*2665,k*INDEX)==answer
    assert [tuple(value%2 for value in row) for row in expected]==[(0,1,0),(0,1,0),(0,0,1)]

    power=frobenius_x(P)
    assert polynomial_gcd(F,[power[0],power[1]-1,power[2]],P)==[1]
    derivative=[F[1],2*F[2],3]
    ramified_gcds=[]
    for ell in (Q1,Q2):
        repeated=polynomial_gcd(F,derivative,ell)
        assert len(repeated)==2
        ramified_gcds.append(repeated)
    return {"polynomial":list(reversed(F)),"polynomial_discriminant":discriminant,"order_index":INDEX,
            "x_to_p_mod_f":power,"ramified_gcds":ramified_gcds}


def read_catalog(primesum):
    entries=json.loads(CATALOG.read_text(encoding="utf-8-sig"))["rows"]
    assert len(entries)==13
    survivors=[]
    for row in entries:
        lower,p,y,u=(int(row[key]) for key in ("B","p","Y","U"))
        assert prime(p) and y==lower*(lower+1)//2-u
        first=8*(y-p)+1
        if lower in LOCAL_WITNESSES:
            ell=LOCAL_WITNESSES[lower]
            assert prime(ell) and ell!=p and first%ell==0 and first%ell**2!=0
            assert symbol(2*p,ell)==-1
            continue
        survivors.append(lower)
        if lower==9:
            assert (p,y)==(11,28) and 15**2-first==8*p
            continue
        assert (lower,p,y,u,first)==(B,P,TARGET,U,D)
    assert survivors==[9,B]

    assert B%2==0 and B>2 and prime(Q1) and prime(Q2) and len({2,P,Q1,Q2})==4
    assert D%8==1 and symbol(D,P)==1 and all(symbol(2*P,ell)==1 for ell in (Q1,Q2))
    assert all(symbol(-(D//ell),ell)==-1 for ell in (Q1,Q2))
    assert isqrt(8*TARGET+1)**2 != 8*TARGET+1
    a2=8*(TARGET-P+U)+1
    assert a2>0 and a2%8==1 and a2==(2*B+1)**2-8*P
    assert a2==13*SECOND_PRIME and prime(SECOND_PRIME) and gcd(D,a2)==1
    assert symbol(a2,P)==1 and all(symbol(2*P,ell)==1 for ell in (13,SECOND_PRIME))
    x,y,z=POINT
    assert x*x-D*y*y==2*P*z*z and gcd(gcd(x,y),z)==1
    if primesum:
        for cutoff,expected in ((B,U),(P-1,TARGET-P)):
            for algorithm in ("--lmo","--deleglise_rivat"):
                output=subprocess.check_output([str(primesum.resolve()),str(cutoff),algorithm,"--threads=2"],text=True)
                assert int(output.strip())==expected
    return {"catalog_size":len(entries),"locally_soluble_first_field":survivors,"B":B,"p":P,"first_discriminant":D,
            "second_discriminant":a2,"rational_point":POINT,"recomputed_prime_sums":bool(primesum)}


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--primesum",type=Path)
    args=parser.parse_args()
    print(json.dumps({**read_catalog(args.primesum),**cubic_data()},indent=2))
