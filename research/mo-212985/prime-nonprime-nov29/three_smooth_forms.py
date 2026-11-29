"""Allow any one of m,n,m-n,m+n to have unrestricted prime divisors."""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from sys import argv
import json
from math import gcd, prod

from smooth_outer_shapes import PRIMES, TABLE_HASH


def solve(table, base):
    allowed = prod(p for p in PRIMES if p <= base)
    digest, shapes = sha256(), set()
    for line in table.open("rb"):
        digest.update(line)
        if line.startswith(b"#") or not line.strip():
            continue
        rad, rest = line.split(b":",1)
        if allowed % int(rad):
            continue
        left, _, right, _, total, _ = rest.split()
        a,b,c = map(int, (left,right,total))
        assert a+b == c and gcd(a,b) == 1
        # Missing m+n, m-n, m, or n, respectively.
        choices = [(c,a),(c,b),(b,a)]
        for two_n, odd in ((a,b),(b,a)):
            if two_n%2 == 0:
                n = two_n//2
                choices.append((n+odd,n))
        if a%2 and b%2:
            choices.append((c//2,(b-a)//2))
        for m,n in choices:
            if 0<n<m and gcd(m,n)==1 and (m-n)%2:
                shapes.add((m,n))
    assert digest.hexdigest() == TABLE_HASH
    surviving = []
    lower = []
    for m,n in sorted(shapes):
        # At an ordinary triangular nonprime prefix take (m,n)=(B+t+1,B-t)/g.
        # The exact mass ratio is 4mn/(m+n)^2; no third square enters here.
        if 7200*m*n < 59*(m+n)**2:
            lower.append([m,n])
        v=m*n*(m-n)*(m+n)//2
        s=m*m-n*n+2*m*n
        if Fraction(8*v,s*s) < Fraction(59,1800):
            surviving.append({"m":m,"n":n,"difference_over_eight":v,"largest_root":s})
    m,n = max(shapes, key=lambda z: Fraction(*z))
    return {"base":base,"shapes":len(shapes),"maximum_ratio":[m,n],
            "ordinary_lower_survivors":lower,"surviving":surviving}


if __name__ == "__main__":
    result=[solve(Path(argv[1]), k) for k in (3,5,7,11,13)]
    Path(argv[2]).write_text(json.dumps(result,indent=2)+"\n",encoding="ascii")
    for row in result:
        print(row["base"],row["shapes"],len(row["surviving"]),row["surviving"][:2])
