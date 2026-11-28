# Verified range for MathOverflow 212985

Lean proves that **28 is the only value at most 596,946,687,124** shared by the three prefix sums. The bound includes the final value. The witness is the sum of the integers through 7, the positive nonprimes through 9, and the primes through 11. Uniqueness above the bound remains open. [Problem statement](https://lefttosolve.com/p/mo-212985)

The theorem `OMA.S_mo_212985.BitSieve.Certified.closed_range` uses the three sets from the accepted problem statement. The kernel checks the prime sums through 4,194,304. Between the previous bound of 37,551,402,026 and the new bound, the only triangular prime-prefix sum is 54,047,322,253. The nonprime-prefix sums through 343,100 and 343,101 lie strictly on either side of it.

`VerifiedRange.lean` contains the earlier bounded proof, the witness, and the reduction `OMA.S_mo_212985.Progress.remaining_after_window`. The bit-sieve modules reuse these results.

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
              UnicidadeDaJanela SegmentosDaMascara PrimosDaMascara CertificadoQuatro
do
    lake env lean -j 4 -R "$study" -o "$lib/$module.olean" "$study/$module.lean" || exit 1
done
```

The axiom report for `closed_range` lists `propext`, `Classical.choice`, and `Quot.sound`. The upstream statement file also declares the open conjecture with a placeholder. The bounded theorem uses the set definitions and carries the axiom report above.

To regenerate the numerical certificate, run

```bash
python3 "$study/gerar_janela_lean.py" "$stage/CertificadoQuatro.lean" --end 4194304 --block 2048 --reverse
cmp "$stage/CertificadoQuatro.lean" "$study/CertificadoQuatro.lean"
```
