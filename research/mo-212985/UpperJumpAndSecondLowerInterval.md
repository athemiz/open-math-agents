# Official uniqueness through 1,604,393,353,172,780

Lean verifies that the three original sets intersect only at **28** through the inclusive value **1,604,393,353,172,780**. The previous certificate stopped immediately before 813,577,626,225,078, a value attained by both a triangular sum and a nonprime prefix. The new proof excludes that value using the actual prime sums on each side, then checks all nonprime cutoffs through the next triangular nonprime prefix. [Official set equality](lean-after-first/CertificadoDepoisDoEncontro.lean) · [Independent import](lean-after-first/ConferirDepoisDoEncontro.lean) · [Previous bound](LowerFactorCertificate.md)

## The prime jump that excludes the first pair

| Last integer cutoff | Sum of primes through that cutoff |
| ---: | ---: |
| 173,297,086 | 813,577,554,245,256 |
| 173,297,087 | 813,577,727,542,343 |

The lower sum misses the triangular value by 71,979,822. The upper sum exceeds it by 101,317,265. Since these are consecutive integer cutoffs and the prime sum is monotone, every prime prefix misses the value. Lean also checks the primality of 173,297,087 and the exact jump by that prime. [Kernel-checked endpoint](aggregate234_first_endpoint/Aggregate234FirstEndpoint.lean) · [Both sides of the jump](aggregate234_first_endpoint/Aggregate234FirstBracket.lean) · [Connection to the official prime sums](lean-after-first/ContinuarDepoisDoEncontro.lean)

The upper endpoint is computed from the previously certified sum at \(2^{26}\). For each block of up to 262,144 positions, the verified sieve identifies the primes. A binary merge sums both the number of prime positions and the sum of their offsets. When two adjacent blocks of length \(w\) are joined, every prime of the upper block gains an offset \(w\). Lean checks that the packed counts and weights have sufficient room for each merge. Eight independent parts cover 406 blocks. The final composition discharges every starting-sum hypothesis from the preceding part. The record reports the source hashes and the axioms returned by Lean. [Weighted mask proof](SomaDaMascaraPrima.lean) · [Sieve table](TabelaParaSomasAgregadas.lean) · [Manifest](aggregate234_first_endpoint/manifest.json) · [Build record](aggregate234_first_endpoint/build_record.json)

## The next lower intersection

Starting at \(b=41,577,291\), the proof checks 16,773,536 further integer positions through \(b=58,350,827\). There are 946,349 primes and 15,827,187 nonprimes. Between successive primes the equality \(C(b)=T(t)\) would require a divisor \(h=b-t\) with \(h(2b+1-h)=2P(b)\). The kernel checks the complete range of possible factors in each gap, then rejects all 452,315 candidates. Monotonicity connects this interval and the skipped value to the previous official set equality. An independent program enumerated each nonprime prefix from 1. [Lower interval manifest](lean-after-first/lower_factor_manifest.json) · [Direct scan](lean-after-first/direct_nonprime_scan.json)

At the next integer cutoff the kernel proves \(C(58,350,828)=T(56,646,153)=1,604,393,353,172,781\), which explains the new formal endpoint. An independent weighted Legendre computation also places this next value strictly between the prime sums at 245,648,638 and 245,648,639. [Numerical check of both prime brackets](legendre235_note.md)

## Reproduction

Use Lean and Mathlib 4.33.1 with the [preceding certificate](LowerFactorCertificate.md) already built. In the following commands, run from the Mathlib project. Set `study` to the absolute research directory, and set `prevlib` to the directories of the previously built objects, separated by colons, including those of the preceding certificate, the certificate through \(2^{26}\), and their dependencies.

```bash
set -e
build="$(mktemp -d)"
upper="$study/aggregate234_first_endpoint"
lower="$study/lean-after-first"
export LEAN_PATH="$build:$prevlib${LEAN_PATH:+:$LEAN_PATH}"
build_module() {
  dir="$1"
  mod="$2"
  lake env lean -j 1 -R "$dir" -o "$build/$mod.olean" "$dir/$mod.lean"
}
build_module "$study" SomaDaMascaraPrima
build_module "$study" TabelaParaSomasAgregadas
python3 -B "$study/aggregate234_manifest.py" "$build/upper-src" --primesum "$(command -v primesum)"
cmp "$build/upper-src/manifest.json" "$upper/manifest.json"
for i in 001 002 003 004 005 006 007 008; do
  build_module "$build/upper-src" "Aggregate234FirstPart$i"
done
build_module "$build/upper-src" Aggregate234FirstEndpoint
build_module "$upper" Aggregate234FirstBracket
python3 -B "$study/generate_lower_factor_certificate.py" "$build/lower-src" \
  --after-first-hit --verify-manifest "$lower/lower_factor_manifest.json"
for i in $(seq 1 8); do
  build_module "$build/lower-src" "FaixaAposEncontroParte$i"
done
for mod in ContinuarDepoisDoEncontro CertificadoDepoisDoEncontro ConferirDepoisDoEncontro; do
  build_module "$lower" "$mod"
done
go run "$study/verify_lower_factor_range.go" -after-first-hit
```

The eight upper part modules are independent of one another, as are the eight lower parts. Both generating programs produce candidate data. The final equality is accepted by the Lean kernel using only `propext`, `Classical.choice` and `Quot.sound`.
