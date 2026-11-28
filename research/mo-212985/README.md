# Verified range for MathOverflow 212985

Lean proves that **28 is the only value at most 2,280,311,678,414** shared by the three prefix sums. The bound includes the final value. The witness is the sum of the integers through 7, the positive nonprimes through 9, and the primes through 11. Uniqueness above the bound remains open. [Problem statement](https://lefttosolve.com/p/mo-212985)

The earlier theorem `OMA.S_mo_212985.BitSieve.Certified.closed_range` uses the three sets from the accepted problem statement. The kernel checks the prime sums through 4,194,304. Between the previous bound of 37,551,402,026 and 596,946,687,124, the only triangular prime-prefix sum is 54,047,322,253. The nonprime-prefix sums through 343,100 and 343,101 lie strictly on either side of it.

`VerifiedRange.lean` contains the earlier bounded proof, the witness, and the reduction `OMA.S_mo_212985.Progress.remaining_after_window`. The bit-sieve modules reuse these results.

The extended theorem `OMA.S_mo_212985.BitSieve.Certified.Eight.closed_range` checks a further 2,048 blocks, through the prime prefix at 8,388,608. Its endpoint sum is 2,280,311,678,414. The extension contains 268,216 primes and no new triangular prime-prefix sums. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`. A separate import checked the equality of the bounded three-way intersection with the singleton containing 28.

## Reproduce

From this repository checkout, with the project's Lean 4.33.1 environment and Mathlib cache installed, run the following in Bash.

```bash
repo=$PWD
study="$repo/research/mo-212985"
cd "$repo/.oma/formal-conjectures"
lib="$PWD/.lake/build/lib/lean"
mkdir -p OMAStatements "$lib/OMAStatements"
cp "$repo/statements/mo-212985.lean" OMAStatements/S_mo_212985.lean
lake env lean -o "$lib/OMAStatements/S_mo_212985.olean" OMAStatements/S_mo_212985.lean

# Compile the original contribution under the module name used by the certificate.
stage=$(mktemp -d)
cp "$study/VerifiedRange.lean" "$stage/BaseDaProva.lean"
lake env lean -j 4 -R "$stage" -o "$lib/BaseDaProva.olean" "$stage/BaseDaProva.lean"
for module in MascaraDeMultiplos CrivoPorBits PrefixosPorBits JanelaPorBits \
              UnicidadeDaJanela SegmentosDaMascara PrimosDaMascara CertificadoQuatro CertificadoOito
do
    lake env lean -j 4 -R "$study" -o "$lib/$module.olean" "$study/$module.lean" || exit 1
done
```

The axiom report for `closed_range` lists `propext`, `Classical.choice`, and `Quot.sound`. The upstream statement file also declares the open conjecture with a placeholder. The bounded theorem uses the set definitions and carries the axiom report above.

To regenerate the numerical certificate, run

```bash
python3 "$study/gerar_janela_lean.py" "$stage/CertificadoQuatro.lean" --end 4194304 --block 2048 --reverse
cmp "$stage/CertificadoQuatro.lean" "$study/CertificadoQuatro.lean"
python3 "$study/gerar_janela_lean.py" "$stage/CertificadoOito.lean" --end 8388608 --block 2048 --reverse --extend-quatro
cmp "$stage/CertificadoOito.lean" "$study/CertificadoOito.lean"
```

## Divisibility at the last prime

Let P(p) be the sum of primes through p. Choose A and B as the first endpoints where the triangular sum and the positive nonprime sum, respectively, reach or exceed P(p). Denote their combined excess by R. The theorem `terminal_test_at_prime` proves for every prime p that p divides R exactly when R is zero, p is 2, or p is 13. At 2, 11 and 13 the excess is respectively 4, 0 and 13. The theorem `exact_iff_hits` shows that a zero excess gives an exact match in both other sequences.

The theorem `terminal_primes` proves that the original conjecture is equivalent to 2, 11 and 13 being the only primes dividing their own excess. Excluding another zero in the unverified range remains open. These two terminal-prime theorems are in the namespace `OMA.S_mo_212985.TerminalRemainder`.

For p greater than 2000, the two excesses sum to less than p. To prove this bound, a wheel modulo 2310 bounds the prime sum by 27n²/250 for n at least 1000. For smaller p the kernel checks a finite certificate. Each terminal-prime theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

There is also an exact test when P(p) is already known to equal the triangular number T(t). For the same B above, the nonprime sum equals P(p) exactly when 2P(B) is congruent to (B−t)² modulo 2t+1. The proof uses B at most 2t and checks the specific residue given by B−t. See `OMA.S_mo_212985.PrescribedRoot.prescribed_root_at_prime`.

To reproduce, run the following after the environment setup and compilation of `BaseDaProva` above.

```bash
for module in DoisQuadradosPorPrimo CorteDoFatorMaior CotaFinaDaRoda \
              RestoNoUltimoPrimo RestosPequenos PrimosDoResto RaizPrescrita
do
    lake env lean -j 4 -R "$study" -o "$lib/$module.olean" "$study/$module.lean" || exit 1
done
```


## Multiplicative independence of four prefix sums

Suppose the three sums coincide, p is the last prime, and b is the last nonprime. Write P(n) for the sum of the primes through n and T(n) for the nth triangular number. If p is at least 2000 and the reduced fraction P(p)/P(b) has denominator greater than one, the four integers P(b), P(p), T(b), and T(p) are multiplicatively independent. An equality of products of powers of those four integers forces the exponent of each to agree on both sides.

The theorem is `OMA.S_mo_212985.PrefixRank.prefix_sums_independent_large`. The Lean proof derives the required endpoint inequality and uses the valuation at the last prime. The axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. Whether any prime produces a second coincidence remains open.

After building `CotaFinaDaRoda` in the preceding instructions, run

```bash
lake env lean -j 4 -R "$study" -o "$lib/PostoDosPrefixos.olean" "$study/PostoDosPrefixos.lean"
```
