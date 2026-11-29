"""Compute exact anchors for one ray (i,j)=(bg,ag)."""

import argparse
import json
import math
from pathlib import Path
import subprocess


def tool(executable, x, mode):
    process = subprocess.run(
        [str(executable.resolve()), str(x), mode, "-t4"],
        check=True, capture_output=True, text=True, timeout=170,
    )
    return int(process.stdout.strip())


def prime(n):
    # Sorenson--Webster bound for the first 12 prime bases:
    # 318665857834031151167461 > 2**64.
    assert n < 2**64
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for base in bases:
        if n % base == 0:
            return n == base
    if n < 2:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for base in bases:
        value = pow(base, d, n)
        if value in (1, n - 1):
            continue
        for _ in range(s - 1):
            value = value * value % n
            if value == n - 1:
                break
        else:
            return False
    return True


def nonprime(endpoint, rank, primecount):
    x = endpoint
    for _ in range(12):
        count = tool(primecount, x, "-g")
        error = rank - (x - count)
        if abs(error) < 200:
            current = x - count
            while current < rank:
                x += 1
                current += not prime(x)
            while current > rank:
                current -= not prime(x)
                x -= 1
            if prime(x):
                x -= 1
            assert x - tool(primecount, x, "-g") == rank and not prime(x)
            return x
        x += round(error / (1 - 1 / math.log(x)))
    raise ValueError("nonprime inverse did not converge in 12 steps")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("a", type=int)
    p.add_argument("b", type=int)
    p.add_argument("g", type=int)
    p.add_argument("lower_guess", type=int)
    p.add_argument("--primesum", type=Path, required=True)
    p.add_argument("--primecount", type=Path, required=True)
    p.add_argument("--upper-sum", type=Path)
    p.add_argument("--out", type=Path, required=True)
    opt = p.parse_args()
    i, j = opt.b * opt.g, opt.a * opt.g
    p = tool(opt.primecount, i, "-n")
    assert prime(p) and tool(opt.primecount, p, "-g") == i
    B = nonprime(opt.lower_guess, j, opt.primecount)
    P = int(opt.upper_sum.read_text()) if opt.upper_sum else tool(opt.primesum, p, "-d")
    PB = tool(opt.primesum, B, "-d")
    C = B * (B + 1) // 2 - PB
    payload = {
        "a": opt.a, "b": opt.b, "g": opt.g,
        "i": i, "j": j, "p": p, "B": B, "P": P, "PB": PB, "C": C, "P_minus_C": P - C,
        "approximate_step": -(P - C) // (opt.b * p - opt.a * B),
    }
    opt.out.write_text(json.dumps(payload, indent=2) + "\n")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
