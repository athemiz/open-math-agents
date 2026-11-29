# Kernel-checked prefix uniqueness through 128,615,914,639,624

Lean 4.33.1 verifies the official three-sequence intersection through the inclusive value **128,615,914,639,624**. The only common value in this range is **28**. This raises the former formal bound of 103,572,246,995,362 by 24.18%. The new theorem is `OMA.S_mo_212985.BitSieve.Certified.SixtySevenMillion.certified_interval`. An independent import checks its exact statement and the new prime sum. [Final theorem](CertificadoAteDois26.lean) · [Independent import](VerificarAteDois26.lean)

The existing endpoint supplies the state through 60,030,976. The continuation checks the 7,077,888 integer indices in \(60{,}030{,}976<p\le67{,}108{,}864=2^{26}\) and uses the existing certified row table through 8,192. There are 393,972 primes in the new range. Deléglise–Rivat and Lagarias–Miller–Odlyzko agree on the two endpoint sums, and Gourdon and Deléglise–Rivat agree on the two endpoint counts. These independent computations check the reported endpoints. The proof of the singleton equality derives the endpoint sums inside Lean from the kernel-certified sieve. [Generated source hashes and intermediate sums](generated_manifest.json) · [Independent numerical endpoints](endpoint_counts_and_sums.json)

The certificate splits the new interval into four independently compiled implications containing four, seven, eight and eight masks of 262,144 bits. Each mask is checked against the existing prime rows. In each consecutive slice of 8,192 positions, Lean checks that the packed prime gaps reproduce the prime mask and checks every new prime prefix for the allowed values or failure of the triangular square test. The generator sieves only the new interval and forms the proposed masks and sums. The kernel checks the propositions attached to its output. The final theorem composes the four implications with the public preceding endpoint and uniqueness theorems. [Logical connection to the official statement](ExtensaoDaUnicidadeOficial.lean) · [Generator](../gerar_prefixos_ate_dois26.py)

The four module builds took 82, 103, 110 and 109 seconds while running concurrently, and the assembly took 39 seconds. The largest new part contains eight masks. The source generator stores flags for 7,077,888 indices and sieves a small base through 8,192. The kernel reports only `propext`, `Classical.choice` and `Quot.sound` for the exact endpoint and the official interval theorem.

## Reproduction

Use the Mathlib and Lean 4.33.1 environment from the earlier hundred-trillion certificate. The old library directory must contain the checked `CertificadoCemTrilhoes`, `TabelaParaCemTrilhoes`, `PrefixosPorLacunas` and `QuadradosPorRestos` objects and their transitive imports, including the official statement. The generator reuses the three earlier generators in the research directory. Set `study` to the absolute path to the checked-out `research/mo-212985` directory, and `prevlib` to the prior object directory. Run these commands from the Mathlib project. [Earlier certificate and build instructions](../HundredTrillion.md) The four numbered parts may be built independently.

```bash
cert="$study/lean-ate-2a26"
python -B "$study/gerar_prefixos_ate_dois26.py" "$cert"
export LEAN_PATH="$cert:$prevlib${LEAN_PATH:+:$LEAN_PATH}"
for i in 1 2 3 4; do
  part="PrefixosAteDois26Parte$i"
  lake env lean -j 2 -R "$cert" -o "$cert/$part.olean" "$cert/$part.lean" || exit 1
done
for part in ExtensaoDaUnicidadeOficial CertificadoAteDois26 VerificarAteDois26; do
  lake env lean -j 1 -R "$cert" -o "$cert/$part.olean" "$cert/$part.lean" || exit 1
done
```

