"""Check exact root-displacement intervals in the 303,607,101-prime band."""

import json
from functools import lru_cache
from math import gcd
from pathlib import Path

WHEEL = 2310
coprime_count = [0]
for residue in range(2*WHEEL):
    coprime_count.append(coprime_count[-1] + (gcd(residue, WHEEL) == 1))


@lru_cache(maxsize=None)
def prime_capacity(width):
    periods, extra = divmod(width, WHEEL)
    return periods*coprime_count[WHEEL] + max(
        coprime_count[j+extra]-coprime_count[j] for j in range(WHEEL)
    )


def eligible_displacement(n, number_of_prime_terms):
    if n <= 0:
        return False
    twos = (n & -n).bit_length()-1
    odd = n >> twos
    if twos % 2 or odd % 8 != 1:
        return False
    if not twos:
        return True
    return (twos == 2) == (number_of_prime_terms % 2 == 1)


def possible_displacements(k, dynamic, p_min, p_max, y_min, y_max, b_min, b_max):
    m_max = 1 + k*p_max//b_min if dynamic else 0
    d_min, d_max = ((2*b_min-1)**2, (2*b_max+1)**2) if dynamic else (8*y_min+1, 8*y_max+1)
    for m in range(m_max+1):
        # The nonprimes strictly between the two cutoffs sum to less
        # than k*p_max. Both endpoints are themselves nonprime.
        width = -(-k*p_max//b_min)+m
        if m and prime_capacity(width) < m:
            continue
        sum_min = k*p_min + m*b_min
        sum_max = k*p_max + m*b_max
        first = -(-(4*sum_min**2)//d_max)
        last = 4*sum_max**2//d_min
        for n in range(first, last+1):
            if eligible_displacement(n, k+m):
                yield m, n


def main():
    data = json.loads(Path(__file__).with_name("ciclos_e_fronteira_36001.json").read_bytes())
    upper = data["independent_upper_prime_scan"]
    p_min, p_max = upper["start_exclusive"]+1, upper["end_inclusive"]
    assert p_min == data["upper_prime_scan"]["first_prime_in_interval"]
    y_min = int(upper["sum_at_start"])+p_min
    y_max = int(upper["sum_at_end"])
    b_min, c_base = data["end_inclusive"], int(data["nonprime_sum_at_end"])
    assert c_base < y_min
    # Every pair of new integers contains an even nonprime above b_min.
    b_max = b_min+2*((y_max-c_base)//b_min+2)
    bounds = p_min, p_max, y_min, y_max, b_min, b_max
    for dynamic, last_safe, next_candidate in [(False,12,(0,5481)),(True,5,(7,1649))]:
        for k in range(1,last_safe+1):
            assert not list(possible_displacements(k, dynamic, *bounds)), (dynamic,k)
        assert next_candidate in possible_displacements(last_safe+1, dynamic, *bounds)
    print(upper["primes_examined"], "consecutive primes")
    print("Distinct squareclasses in every 13 first discriminants and every 6 second discriminants.")


if __name__ == "__main__":
    main()
