"""Audit the finite list of reduced rank directions above the three-way frontier."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import json
from math import gcd
from pathlib import Path

import rays


HERE = Path(__file__).resolve().parent
LOWER = Fraction(508175602622, 99625495641)
OLD = {Fraction(6), Fraction(17, 3)}


def directions():
    return sorted(Fraction(a, b) for b in range(1, 11) for a in range(1, 6*b+1)
                  if gcd(a, b)==1 and LOWER < Fraction(a, b))


def file_for(r):
    a, b = r.as_integer_ratio()
    if r in OLD:
        suffix = str(a) if b == 1 else f"{a}-{b}"
        return HERE.parent / "ranks-proporcionais" / f"bracket-{suffix}.json"
    return HERE / f"ray-{a}-{b}.json"


def validate(r, data):
    a, b = r.as_integer_ratio()
    assert (data["a"], data["b"]) == (a, b)
    left, right = data["rows"]
    for z in (left, right):
        assert z["i"] == b*z["g"] and z["j"] == a*z["g"]
        assert z["C"] == z["B"]*(z["B"]+1)//2-z["PB"]
        assert z["P_minus_C"] == z["P"]-z["C"]
        assert rays.anchor.prime(z["p"]) and not rays.anchor.prime(z["B"])
    assert left["g"]+1 == right["g"] and left["P_minus_C"]<0<right["P_minus_C"]
    upper = [n for n in range(left["p"]+1, right["p"]+1) if rays.anchor.prime(n)]
    lower = [n for n in range(left["B"]+1, right["B"]+1) if not rays.anchor.prime(n)]
    assert len(upper)==b and left["P"]+sum(upper)==right["P"]
    assert len(lower)==a and left["C"]+sum(lower)==right["C"]


def short_catalog():
    catalog = json.loads((HERE.parent/"intersecoes-distantes/certificate.json").read_bytes())
    pairs = [(r["i"],r["j"],r["y"]) for r in catalog["baseline"]["hits"]]
    for key in ("low_chunks","bridge_chunks","tail_chunks"):
        pairs.extend((r["i"],r["j"],r["P"]) for part in catalog[key] for r in part["matches"])
    pairs = sorted(set(pairs))
    assert len(pairs)==13 and [y for _,_,y in pairs]==catalog["oeis_positive_terms"]
    winners = [y for i,j,y in pairs if Fraction(j,i).denominator<=10]
    assert winners==[5,28]
    return winners


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="Generate missing new certificates.")
    parser.add_argument("--collect", action="store_true", help="Bundle the generated new certificates.")
    parser.add_argument("--audit", action="store_true", help="Recompute the counts and sums.")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--band", choices=("all", "lower"), default="all")
    parser.add_argument("--primecount", type=Path)
    parser.add_argument("--primesum", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run the verifier with assertions enabled.")
    if (args.search or args.audit) and not (args.primecount and args.primesum):
        parser.error("Supply both executable paths for search or audit.")

    bundle = {}
    if not (args.collect or args.search):
        saved = json.loads((HERE/"directions.json").read_bytes())
        bundle = {Fraction(record["a"],record["b"]):record for record in saved}
        assert len(bundle)==len(saved)==29 and set(bundle)==set(directions())-OLD

    def check(r):
        path = file_for(r)
        if args.search and r not in OLD and not path.exists():
            rays.exact(r.numerator,r.denominator,args.primecount,args.primesum,path)
        data = bundle[r] if r in bundle else json.loads(path.read_bytes())
        validate(r,data)
        if args.audit:
            rays.bracket.certify(r.numerator,r.denominator,data["rows"],
                                 args.primecount,args.primesum,"-d")
        print(f"{r}: {data['rows'][0]['P_minus_C']} < 0 < {data['rows'][1]['P_minus_C']}",
              flush=True)
        return data

    ratios = directions()
    assert len(ratios)==31
    if args.band == "lower":
        ratios = [r for r in ratios if r <= Fraction(5529, 1000)]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        records = list(pool.map(check,ratios))
    if args.collect:
        assert args.band=="all"
        new = [data for r,data in zip(ratios,records) if r not in OLD]
        (HERE/"directions.json").write_text(json.dumps(new,indent=2)+"\n",encoding="utf8")
    print("Qualifying catalog values:",short_catalog())
