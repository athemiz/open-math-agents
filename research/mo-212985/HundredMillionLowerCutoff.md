# Formal uniqueness through 4,720,790,338,332,705

Lean 4.33.1 checks the following equality for the project's official three sets. The sets represent the sums of the first positive integers, the first positive nonprimes including 1, and the first primes.

```lean
(integerSums ∩ nonprimeSums ∩ primeSums) ∩ Set.Iic (4720790338332705 : ℤ) = {28}
```

At the first value beyond the previous formal interval, **3,603,538,956,517,305** is triangular and is a nonprime-prefix sum. The new kernel certificate puts it strictly between the prime sums 3,603,538,803,839,620 and 3,603,539,176,047,851. Their difference is the single prime 372,208,231. The certificate starts at the previously proved prime sum through 245,648,639 and covers the next 126,559,592 positions in 483 blocks. [Prime jump](legendre244_third_endpoint/Legendre244ThirdBracket.lean) · [Third candidate](legendre244_third_endpoint/Legendre244ThirdCertifiedInterval.lean) · [Prime certificate build record](legendre244_third_endpoint/build_record.json)

| Lower part of the proof | Verified value |
| --- | ---: |
| Exclusive initial cutoff | 87,388,600 |
| Final cutoff checked by factor intervals | 99,999,999 |
| Nonprime cutoffs checked in that interval | 11,924,374 |
| Potential factors checked | 328,621 |
| $C(100,000,000)$ | 4,720,790,259,612,724 |
| Greatest triangular value below it, $T(97,167,795)$ | 4,720,790,241,164,910 |
| Next triangular value, $T(97,167,796)$ | 4,720,790,338,332,706 |

Between consecutive primes the prime sum is constant. For every intervening run of nonprimes, the seven generated proof modules check the possible factors in $(b-t)(b+t+1)=2P(b)$ and exclude a triangular nonprime prefix. The next lower cutoff is the composite 100,000,000. Its exact prefix lies strictly between the two displayed triangular numbers. There are no further possible integer-sum values before the upper triangular number. A fresh Lean module imports the singleton theorem directly. [Boundary argument](lean-after-third/FronteiraCemMilhoes.lean) · [Combined theorem](lean-after-third/CertificadoCemMilhoes.lean) · [Independent import](lean-after-third/ConferirCemMilhoes.lean)

The source hashes of all seven generated modules reproduce from the manifest. A separate Go sieve started at 1, tested each nonprime prefix by an integer square check through 100 million, and independently recovered the same final bound. The kernel's axiom report for the new singleton theorem contains only the three standard axioms used in the preceding certificates. [Manifest](lean-after-third/lower_factor_manifest.json) · [Independent enumeration](lean-after-third/direct_nonprime_scan.json) · [Import log](lean-after-third/ConferirCemMilhoes.log)

## Reproduction

Start from the [previous formal interval](ThirdLowerInterval.md) with its compiled modules retained. Compile the eleven upper modules in dependency order, retaining their objects. Compile the lower modules from the regenerated sources, then compile the boundary lemma, combined theorem and independent import. The following bash commands assume a Lean/Mathlib 4.33.1 checkout, an absolute path to this research directory in the variable study and the object directory of the earlier build in prevlib.

~~~bash
set -e
build="$(mktemp -d)"
upper="$study/legendre244_third_endpoint"
lower="$study/lean-after-third"
export LEAN_PATH="$build:$prevlib:$study:$LEAN_PATH"
compile() { lake env lean -j 1 --root="$1" -o "$build/$2.olean" "$1/$2.lean"; }
compile "$upper" Legendre244ThirdRows
for i in 001 002 003 004 005 006 007; do compile "$upper" "Legendre244ThirdPart$i"; done
for m in Legendre244ThirdEndpoint Legendre244ThirdBracket Legendre244ThirdCertifiedInterval; do compile "$upper" "$m"; done
python3 -B "$study/generate_lower_factor_certificate.py" "$build/generated" \
  --after-third-hit --verify-manifest "$lower/lower_factor_manifest.json"
for i in 1 2 3 4 5 6 7; do compile "$build/generated" "FaixaAposTerceiroParte$i"; done
for m in FronteiraCemMilhoes CertificadoCemMilhoes ConferirCemMilhoes; do compile "$lower" "$m"; done
go run "$study/verify_lower_factor_range.go" -after-third-hit
~~~

A second algorithm computes the summatory prime function by a quotient-table recurrence, proved correct for all natural inputs. It supplies independently executed checks of the large prime sums. The segmented proof above is what certifies the prime jump in this singleton theorem. [Quotient algorithm](legendre244_note.md) · [Segmented construction](legendre244_segments.md)
