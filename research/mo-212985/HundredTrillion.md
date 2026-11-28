# The three prefix sums through the original search range

The original MathOverflow question reports a search below $10^{14}$. This certificate proves the equality of sets through the inclusive value **103,572,246,995,362** in Lean 4.33.1, using the definitions in the merged Left to Solve statement. [Original question](https://mathoverflow.net/q/212985) · [Merged Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/12158).

The interval contains exactly five triangular prime-prefix sums. The adjacent nonprime-prefix sums locate every one of them.

| Last prime | Triangular index | Value | Previous nonprime sum | First nonprime sum at or above the value |
|---:|---:|---:|---:|---:|
| 5 | 4 | 10 | 5 | 11 |
| 11 | 7 | **28** | 19 | **28** |
| 1,327 | 516 | 133,386 | 132,966 | 133,530 |
| 8,539 | 2,904 | 4,218,060 | 4,216,563 | 4,219,678 |
| 1,207,429 | 328,777 | 54,047,322,253 | 54,047,069,472 | 54,047,412,573 |

The table is an independent enumeration by segmented sieve. Two prime-counting algorithms and two prime-summation algorithms agreed on the endpoint. There are 3,563,837 primes through 60,030,976, with sum 103,572,246,995,362. The Lean proof of uniqueness uses its own verified sieve and the earlier certified bounds on the nonprime prefixes. [Independent results](auditoria_cem_trilhoes.json).

## Reproducing the Lean proof

Use a Mathlib v4.33.1 project with the official statement and the earlier research modules through `CertificadoDezesseis` on the Lean import path. Set `study` to this research directory and `lib` to an empty or existing build directory on that path. From the Mathlib project root run the following commands.

```bash
mkdir -p "$lib"
export LEAN_PATH="$lib${LEAN_PATH:+:$LEAN_PATH}"
python "$study/gerar_faixa_cem_trilhoes.py" "$lib"
(cd "$lib" && sha256sum -c "$study/cem_trilhoes_sha256.txt")
lake env lean -j 2 -R "$study" -o "$lib/TabelaParaCemTrilhoes.olean" "$study/TabelaParaCemTrilhoes.lean"
for i in 1 2 3 4 5 6; do
  m="CemTrilhoesParte$i"
  lake env lean -j 2 -R "$lib" -o "$lib/$m.olean" "$lib/$m.lean" || exit 1
done
lake env lean -j 2 -R "$lib" -o "$lib/CertificadoCemTrilhoes.olean" "$lib/CertificadoCemTrilhoes.lean"
lake env lean -j 2 -R "$study" "$study/VerificarCemTrilhoes.lean"
```

The six interval proofs can also be compiled independently after the shared divisor table is built. The generator writes normal Lean source for each one. It checks 165 masks of 262,144 positions each. The kernel recomputes the masks from 1,028 certified primes through 8,192 and verifies the prime gaps and the prime-prefix square tests in segments of 8,192 positions. The six implications cover 2,485,966 additional primes after the earlier endpoint $2^{24}$. The source hashes cover the six generated parts and the final theorem. [Generator](gerar_faixa_cem_trilhoes.py) · [Certified divisor table](TabelaParaCemTrilhoes.lean) · [Generated source hashes](cem_trilhoes_sha256.txt).

The final import verifies both singleton equalities using the witness 28. The two declarations are `OMA.S_mo_212985.BitSieve.Certified.HundredTrillion.original_interval` and `certified_interval`. [Final source](CertificadoCemTrilhoes.lean) · [Independent import with the two interval statements](VerificarCemTrilhoes.lean).
