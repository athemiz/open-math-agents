"""Build expected page data by an independent Eratosthenes sieve."""

from argparse import ArgumentParser
from pathlib import Path
from math import isqrt


DIRECTORY = Path(__file__).resolve().parent
WIDTH = 128
PAGES = 288
LIMIT = WIDTH * PAGES
NAMESPACE = 'OMA.S_mo_212985.FourthRough.FastPages'
HEADER = f'''set_option maxHeartbeats 0
set_option maxRecDepth 160000
namespace {NAMESPACE}
open BitSieve RoughRecursion
'''


def sieve():
    composite = bytearray(LIMIT + 1)
    composite[:2] = b'\x01\x01'
    for prime in range(2, isqrt(LIMIT) + 1):
        if not composite[prime]:
            start = prime * prime
            composite[start::prime] = b'\x01' * ((LIMIT - start) // prime + 1)
    prefix = [0]
    for number in range(1, LIMIT + 1):
        prefix.append(prefix[-1] + (0 if composite[number] else number))
    return composite, prefix


def bits(values):
    return sum(value << index for index, value in enumerate(values))


def declare_page(j, composite, prefix):
    base = j * WIDTH
    mask = bits(composite[base + 1:base + WIDTH + 1])
    packed = sum(prefix[base + i] << (32 * i) for i in range(WIDTH))
    s, t = prefix[base], prefix[base + WIDTH]
    return f'''private def packed{j:03d} : ℕ := {packed:#x}
private def mask{j:03d} : ℕ := {mask:#x}
private theorem page{j:03d} : SpanProof {j} 1 {s} {t} :=
  one (certify (mask := mask{j:03d}) (packed := packed{j:03d})
    (by fourth_kernel_rfl) (by fourth_kernel_rfl) (by fourth_kernel_rfl)
    (slice_ok master_eq (by fourth_kernel_rfl) (by decide)))
'''


def composition(lo, hi, prefix, leaf):
    if hi - lo == 1:
        return leaf(lo)
    mid = lo + (hi - lo) // 2
    return (f'(@append {lo} {mid-lo} {hi-mid} {prefix[lo*WIDTH]} '
            f'{prefix[mid*WIDTH]} {prefix[hi*WIDTH]}\n    '
            f'{composition(lo, mid, prefix, leaf)}\n    '
            f'{composition(mid, hi, prefix, leaf)})')


def write(name, content):
    (DIRECTORY / f'{name}.lean').write_text(content, encoding='utf-8', newline='\n')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--pages', type=int, default=PAGES)
    args = parser.parse_args()
    if not 1 <= args.pages <= PAGES:
        parser.error(f'--pages must be in [1,{PAGES}]')
    composite, prefix = sieve()
    name = 'FastFourthRead' if args.pages == PAGES else 'FastFourthPilot'
    master = bits(composite[1:])
    page_source = '\n'.join(declare_page(j, composite, prefix) for j in range(args.pages))
    proof = composition(0, args.pages, prefix, lambda j: f'page{j:03d}')
    read_name = 'read_correct' if args.pages == PAGES else 'read_pilot_correct'
    write(name, f'''import FastFourthKernel

{HEADER}
private def master : ℕ := {master:#x}
private theorem master_eq : master = allBits := by fourth_kernel_rfl

{page_source}
private theorem whole : SpanProof 0 {args.pages} 0 {prefix[args.pages*WIDTH]} :=
  {proof}

theorem {read_name} {{x : ℕ}} (hx : x < {args.pages*WIDTH}) :
    read x = primePrefix x := span_sound whole hx

#print axioms {read_name}

end {NAMESPACE}
''')
    print(f'{name}.lean covers {args.pages} pages')


if __name__ == '__main__':
    main()
