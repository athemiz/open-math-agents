# Kernel-checked uniqueness through 813,577,626,225,077

For every integer value through **813,577,626,225,077**, the intersection of the three sets in the official statement contains exactly **28**. Lean checks the set equality in `OMA.S_mo_212985.LowerFactors.Range.certified_interval`. At the very next value two of the three sequences meet. Their indices and their common value are also kernel-checked. [Theorem](lean-lower-factors/CertificadoInferiorQuarentaMilhoes.lean) · [Independent import of the official set equality](lean-lower-factors/ConferirFaixaInferior.lean)

Let \(P(b)\) be the sum of primes through \(b\), let \(T(t)=t(t+1)/2\), and put \(C(b)=T(b)-P(b)\). At a nonprime cutoff \(b\), the equality \(C(b)=T(t)\) would imply

\[
h(2b+1-h)=2P(b),\qquad h=b-t.
\]

Between consecutive primes the right side is constant. The left side increases with \(h\) for \(0\le h\le b\), and is nondecreasing with \(b\) for fixed \(h\). Checking inequalities at the endpoints of a gap bounds every possible \(h\) in that gap. Each surviving \(h\) must divide \(2P(b)\); the sum of the two factors must be odd and must equal \(2b+1\) inside the gap. The certificate verifies these requirements and its proposed range of divisors against the actual prime masks. [Bounding lemma](IntervalosDeFatoresInferiores.lean) · [Prime-gap verifier](CrivoDosFatoresInferiores.lean)

The new range starts at \(b=16,515,072\), where \(C(b)=127,907,256,643,726\) lies inside the preceding uniqueness theorem. From there through \(b=41,577,290\) there are 1,461,520 primes and 23,600,698 nonprimes. The certificate tests 697,359 possible small factors and excludes every triangular nonprime prefix in this interval. Its final prime sum is 50,757,958,012,908. The next nonprime gives \(C(41,577,291)=T(40,338,012)=813,577,626,225,078\). Monotonicity of \(C\) yields the inclusive theorem through the preceding integer. [Connection to the previous theorem](lean-lower-factors/UnicidadePeloCorteInferior.lean) · [Counts and SHA-256 hashes](lean-lower-factors/lower_factor_manifest.json)

A separate Go program sieves all integers from 1 and tests each actual nonprime prefix using an integer square test. It finds the same endpoint sums and the same next triangular prefix. The prime-prefix neighbors of that next value, computed separately, are 813,577,554,245,256 and 813,577,727,542,343. The upper neighbor ends at prime 173,297,087. The formal interval above stops immediately before this triangular prefix. [Go verifier](verify_lower_factor_range.go) · [Direct enumeration](lean-lower-factors/direct_nonprime_scan.json)

## Reproduction

Use Lean and Mathlib 4.33.1. Build the preceding certificate through \(2^{26}\) and its dependencies first. In the following commands, run from the Mathlib project, set `study` to the absolute research directory, and set `prevlib` to the directory containing the earlier checked objects, including `PrefixosPorLacunas` and `TabelaParaCemTrilhoes`. Keep the earlier `lean-ate-2a26` objects in that directory or on `LEAN_PATH`. [Earlier build instructions](lean-ate-2a26/SixtySevenMillion.md)

```bash
set -e
cert="$study/lean-lower-factors"
generated="$(mktemp -d)"
python3 -B "$study/generate_lower_factor_certificate.py" "$generated" \
  --verify-manifest "$cert/lower_factor_manifest.json"
export LEAN_PATH="$generated:$cert:$study/lean-ate-2a26:$prevlib:$study${LEAN_PATH:+:$LEAN_PATH}"
for part in IntervalosDeFatoresInferiores CrivoDosFatoresInferiores; do
  lake env lean -j 1 -R "$study" -o "$generated/$part.olean" "$study/$part.lean"
done
for i in $(seq 1 12); do
  part="FaixaInferiorParte$i"
  lake env lean -j 1 -R "$generated" -o "$generated/$part.olean" "$generated/$part.lean"
done
for part in UnicidadePeloCorteInferior CertificadoInferiorQuarentaMilhoes ConferirFaixaInferior; do
  lake env lean -j 1 -R "$cert" -o "$generated/$part.olean" "$cert/$part.lean"
done
go run "$study/verify_lower_factor_range.go"
```

The twelve numbered modules can compile in parallel. Their complete Lean sources are regenerated from the published generator and compared byte for byte by SHA-256. The generator proposes data and reflexivity proofs. Each module must pass the Lean kernel before the assembly and independent import can succeed. [Deterministic generator](generate_lower_factor_certificate.py)
