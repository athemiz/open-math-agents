"""Check all input products and prove primality of every distinct factor in PARI/GP."""
import argparse
import json
from math import prod
from pathlib import Path
from subprocess import run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    parser.add_argument("--gp", required=True)
    args = parser.parse_args()
    table = json.loads(args.table.read_bytes())
    assert all(prod(factors) == 2**int(index)+1 for index,factors in table.items())
    primes = sorted({p for row in table.values() for p in row})
    program = (
        'default(parisizemax,1500000000);\n'
        f'P={primes};\n'
        'if(vector(#P,i,isprime(P[i]))==vector(#P,i,1),print("CERTIFIED ",#P),error("composite factor"));\n'
        'quit\n'
    )
    checked = run([args.gp,"-q","-f"],input=program,text=True,capture_output=True,check=True)
    if f'CERTIFIED {len(primes)}' not in checked.stdout.splitlines():
        raise ValueError(checked.stderr[-500:] or checked.stdout[-500:])
    print(f"Verified {len(table)} products and proved primality of {len(primes)} distinct factors.")


if __name__ == "__main__":
    main()
