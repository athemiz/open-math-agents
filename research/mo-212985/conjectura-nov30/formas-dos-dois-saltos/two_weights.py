"""Enumerate odd representations for both independent prefix probes."""

from math import gcd, isqrt

from mixed_forms import inputs, roots


def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % k for k in range(3, isqrt(n) + 1, 2))


def successor(p):
    candidate = p + 2
    while not prime(candidate):
        candidate += 2
    return candidate


def odd_representations(N, Q, p):
    assert gcd(p, Q) == 1
    pairs = []
    for residue in roots(N * pow(Q, -1, p), p):
        first = residue if residue % 2 else residue + p
        for a in range(first, isqrt(N // Q) + 1, 2*p):
            b2, rem = divmod(N - Q*a*a, p)
            b = isqrt(b2)
            if not rem and b*b == b2 and b % 2:
                pairs.append((a, b))
    return sorted(pairs)


def probes(row, neighbor):
    B, t, p, U = (int(row[k]) for k in ("B", "t", "p", "P_B"))
    W = int(row["preceding_prime_sum"])
    q = int(neighbor["q"])
    assert prime(p) and q == successor(p)
    r = successor(q)
    assert 8*(W+p)+1 == (2*t+1)**2 + 8*int(row["E"])
    A, D = 8*(W+p)+1, 8*(W+p+U)+1
    out = []
    for Q in (q, q+r):
        past, future = 8*W+1, 8*(W+p+Q)+1
        for label, first, second in (("A", past, future+8*U), ("D", past+8*U, future)):
            N = Q*first + p*second
            assert N == (Q*A+p*D if label == "A" else Q*D+p*A)
            pairs = odd_representations(N, Q, p)
            out.append((label, Q, N, pairs))
    return B,p,q,r,out


if __name__ == "__main__":
    hits = {"A": [], "D": []}
    for row, neighbor in inputs():
        B,p,q,r,out = probes(row,neighbor)
        for label in hits:
            if all(pairs for side,Q,N,pairs in out if side == label):
                hits[label].append(B)
        print(B, p, q, r, [(side,Q,pairs) for side,Q,N,pairs in out])
    assert hits == {"A":[9], "D":[9]}
    for p,Q in ((3,5),(5,12),(7,24),(11,30)):
        for N in range(1,1800):
            brute = [(a,b) for a in range(1,isqrt(N//Q)+1,2)
                     for b in range(1,isqrt(N//p)+1,2) if Q*a*a+p*b*b == N]
            assert odd_representations(N,Q,p) == brute
