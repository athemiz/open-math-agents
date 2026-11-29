"""Independently inspect the Binet windows using correctly rounded decimal logs."""

import argparse
from decimal import Decimal as D, getcontext
from hashlib import sha256
import json
from pathlib import Path


getcontext().prec = 50
BASE = 45_500_000_000_000
PAD = D("1e-32")
GCD_LOGS = [(g, D(g).ln()) for g in range(1, 12, 2)]


def quartic(w, a):
    v = 1/w
    return v*(1+v*(D("0.5")+v*(D("0.5")+a*v)))


def scan(stop):
    near, models = 0, []
    digest = sha256()
    for n in range(122, stop+1):
        root = D(n*n-4).sqrt()
        lam = (n+root)/2
        log_lam = lam.ln()
        log_coeff = ((1+lam)/(2*root)).ln()
        z = D(n+2)/4
        delta = D(2)**(-max(45, min(100,n//4)))
        lower = z+D("0.50")-PAD
        upper = z+D("0.52")+min(31*delta,D(31)/BASE)+PAD
        for g, log_g in GCD_LOGS:
            offset = log_g+log_coeff
            # The interval has width < 0.021. One extra integer on either side
            # protects both endpoints even at a rounded integral quotient.
            m = int((lower-offset)/log_lam)
            for idx in (m,m+1):
                w0 = offset+idx*log_lam
                if not lower <= w0 <= upper or (n%2 and idx%3 == 1):
                    continue
                near += 1
                digest.update(f"{n},{g},{idx}\n".encode("ascii"))
                if (quartic(w0+PAD,D("0.3"))-PAD <= (1+delta)/z and
                    quartic(w0-delta-PAD,D("1.325"))+PAD >= 1/(z+30*delta)):
                    models.append([n,g,idx])
    return near, digest.hexdigest(), models


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path, required=True)
    reference = json.loads(parser.parse_args().check.read_bytes())
    near, digest, models = scan(reference["max_n"])
    expected = [[r["n"],r["g"],r["m"]] for r in reference["quartic"]]
    if (near != reference["refined_models"] or digest != reference["refined_sha256"] or
            models != expected):
        raise ArithmeticError((near,models))
    print(f"Independent Binet sweep recovered {near} near models and {len(models)} quartic survivors.")
