"""Check J supported on the smaller odd prime and both upper factors on the larger one."""

from collections import Counter
import argparse
import json
from pathlib import Path

from check_large_bases import D_window, floor_root
from check_small_base import cutoffs


J_MIN = 1 << 24


def strip_power(value, base):
    while value % base == 0:
        value //= base
    return value


def replay(exceptions=None):
    histograms = {1: Counter(), 2: Counter()}
    statistics = {h: dict(bases=0, lower_parts=0, root_intervals=0, bases_in_roots=0,
                          divisible=0, survivors=[]) for h in (1, 2)}
    for a, h, cutoff in cutoffs():
        histograms[h][cutoff] += 1
        if cutoff <= 24:
            continue
        if exceptions is not None:
            exceptions[h].append((a, cutoff))
        stats = statistics[h]
        stats["bases"] += 1
        J = (3 - h) * a
        ceiling = 1 << cutoff
        while J < J_MIN:
            J *= a
        while J < ceiling:
            stats["lower_parts"] += 1
            shift = J - h
            lower_D, upper_D = D_window(h, J)
            if lower_D <= upper_D:
                for placement in (0, 1):
                    lower_W = lower_D + placement * shift
                    upper_W = upper_D + placement * shift
                    for coefficient in (1, 2):
                        lo = (lower_W + coefficient - 1) // coefficient
                        hi = upper_W // coefficient
                        b_min = a + 2
                        minimum_power = b_min * b_min
                        exponent = 2
                        while minimum_power <= hi:
                            stats["root_intervals"] += 1
                            lo_b = max(b_min, floor_root(lo - 1, exponent) + 1)
                            hi_b = floor_root(hi, exponent)
                            for b in range(lo_b | 1, hi_b + 1, 2):
                                stats["bases_in_roots"] += 1
                                if shift % b:
                                    continue
                                stats["divisible"] += 1
                                W = coefficient * b**exponent
                                D = W - placement * shift
                                E = D + shift
                                L = E if placement == 0 else D
                                L_coeff = 3 - coefficient
                                if L % L_coeff or (L // L_coeff) % 2 == 0:
                                    continue
                                residual = L // L_coeff
                                if residual % a or residual % b:
                                    continue
                                if strip_power(strip_power(residual, a), b) == 1:
                                    stats["survivors"].append((a, b, h, J, D, E))
                            exponent += 1
                            minimum_power *= b_min
            J *= a
    return {"cutoffs": {h: dict(sorted(hist.items())) for h, hist in histograms.items()},
            "pure_lower": statistics}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write-exceptions", type=Path)
    args = parser.parse_args()
    exceptions = {1: [], 2: []} if args.write_exceptions else None
    result = replay(exceptions)
    if exceptions is not None:
        args.write_exceptions.write_text(json.dumps(exceptions, separators=(",", ":")) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
