"""Build one hexadecimal square-divisor mask and its Lean certificate."""

from argparse import ArgumentParser
from math import isqrt
from pathlib import Path


def square_mask(first, width):
    packed = bytearray((width + 7) // 8)
    for d in range(2, isqrt(first + width - 1) + 1):
        step = d * d
        for i in range((-first) % step, width, step):
            packed[i // 8] |= 1 << (i % 8)
    return int.from_bytes(packed, "little")


def source(width):
    radius = isqrt(width)
    return f"""import MascaraDosQuadrados

namespace OMA.S_mo_212985.TerminalParity

def squareMask{width} : ℕ := 0x{square_mask(1, width):x}

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold {width} in
theorem squareMask{width}_eq : squareMask{width} = squareCompositeMask 1 {width} {radius} := rfl

end OMA.S_mo_212985.TerminalParity

#print axioms OMA.S_mo_212985.TerminalParity.squareMask{width}_eq
"""


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.width <= 0:
        parser.error("width must be positive")
    args.output.write_text(source(args.width), encoding="utf-8")
