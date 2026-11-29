"""Verify every generated numeric branch against an independent 210-wheel sum."""

from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from itertools import accumulate
import json
from math import gcd, isqrt
from pathlib import Path
import re


def run():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path)
    parser.add_argument('--check-lean', action='store_true')
    args = parser.parse_args()
    folder = Path(__file__).resolve().parent
    n, r, large = 1343338849, 1103, 1216847
    prime = bytearray([1]) * (large + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(large) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((large-p*p)//p + 1)
    prefix = list(accumulate(i * mark for i, mark in enumerate(prime)))
    levels = [p for p in range(11, r+1) if prime[p]]
    coprime = [int(gcd(i, 210) == 1) for i in range(1, 211)]
    counts = [0, *accumulate(coprime)]
    weights = [0, *accumulate(i*b for i, b in enumerate(coprime, 1))]
    assert counts[-1] == 48 and weights[-1] == 5040

    @cache
    def rough(v, j):
        if not j:
            q, rem = divmod(v, 210)
            return 5040*q*q + 210*q*counts[rem] + weights[rem]
        p = levels[j-1]
        if v < p*p:
            return (1 + prefix[v] - prefix[min(v, p)]) if v else 0
        return rough(v, j-1) - p * rough(v//p, j-1)

    expected = {}
    for j, p in enumerate(levels):
        q = n//p
        # At the preceding stage all primes through the preceding level remain;
        # the rough sum includes 1 and only the integers coprime to those primes.
        cut = levels[j-1] if j else 7
        stage = rough(q, j) + prefix[min(q, cut)] - int(q > 0)
        expected[j+1] = (j, q, stage)
    actual = {}
    for file in sorted(folder.glob('ParcelasDiretasDoQuarto[0-9][0-9].lean')):
        for k, j, q, result in re.findall(r'private theorem leaf(\d+) : q(\d+) fastWheel (\d+) = (\d+) :=', file.read_text(encoding='utf8')):
            assert int(k) not in actual
            actual[int(k)] = tuple(map(int, (j, q, result)))
    assert expected == actual and len(actual) == 181
    sifted = rough(n, len(levels)) + prefix[r] - 1
    pair_sum = sum(p*(prefix[n//p]-prefix[p-1]) for p in range(r+1, isqrt(n)+1) if prime[p])
    above = sifted - pair_sum
    below = above - n
    t = 296651209
    triangle = t*(t+1)//2
    assert (sifted, pair_sum) == (72398750852640833, 28397779524081127)
    assert (below, triangle, above) == (44000969985220857, 44000970048906445, 44000971328559706)
    assert all(n%d for d in range(2, isqrt(n)+1)) and below < triangle < above
    report = dict(cutoff=n, radius=r, branches=len(actual), sifted=sifted, semiprime_correction=pair_sum,
                  lower_prime_sum=below, triangular_index=t, triangle=triangle, upper_prime_sum=above,
                  lower_gap=triangle-below, upper_gap=above-triangle)
    if args.check_lean:
        names = ['DescidaLegendrePorPrimos', 'DadosPequenosDoQuarto', 'PequenaTabelaDePrimos',
                 'ListasDoQuarto', 'AvancarNivelDoQuarto', 'IndicesPrimosDoQuarto', 'PaginasRoteadasDoQuarto',
                 'OraculoRoteadoDoQuarto', 'OraculoCertificadoDoQuarto', 'QuartoNiveisDiretos',
                 'CorrecaoDosNiveisDiretos', 'PassosNumericosDoQuarto', 'SomaNumericaDiretaDoQuarto',
                 'SomaCrivadaDoQuarto', 'SaltoDoQuartoPorMeissel', 'SaltoPrimoDoQuarto']
        names += [f'NiveisDoQuarto{i:02}' for i in range(9)] + [f'ParcelasDiretasDoQuarto{i:02}' for i in range(8)]
        report['lean_sources'] = {}
        for name in names:
            raw = (folder/(name+'.lean')).read_bytes()
            assert (folder/(name+'.olean')).stat().st_size > 0
            report['lean_sources'][name] = sha256(raw).hexdigest()
        queries = ['SomaNumericaDiretaDoQuarto', 'SomaCrivadaDoQuarto', 'SaltoPrimoDoQuarto']
        for name in queries:
            log = (folder/(name+'.log')).read_bytes().decode('utf8')
            axioms = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log)
            assert axioms and 'error:' not in log and 'sorryAx' not in log
            assert all({v.strip() for v in block.split(',')} <= {'propext','Classical.choice','Quot.sound'} for block in axioms)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2)+'\n', encoding='utf8')
    print(f'{len(actual)} branches match; {below} < {triangle} < {above}')


if __name__ == '__main__':
    run()
