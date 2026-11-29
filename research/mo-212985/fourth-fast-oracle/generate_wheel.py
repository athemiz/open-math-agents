"""Print the packed 210-residue lookup used in FastRoughWheel.lean."""

from math import gcd


def packed_lookup():
    count = total = packed = 0
    for residue in range(210):
        if gcd(residue, 210) == 1:
            count += 1
            total += residue
        assert count < 2**6 and total < 2**13
        packed |= (count + (total << 6)) << (19 * residue)
    assert (count, total) == (48, 5040)
    return packed


if __name__ == '__main__':
    print(f'{packed_lookup():#x}')
