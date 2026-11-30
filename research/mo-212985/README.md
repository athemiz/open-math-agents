# Verified range for MathOverflow 212985

Lean proves that **28 is the only common value through 210,306,232,365,867,099**. It also proves uniqueness at every height when there are at most four times as many nonprime terms as prime terms. Exhaustive computations extend the inclusive bound for arbitrary ranks to **1,106,092,896,006,675,464,630,259,440**. An elliptic Chabauty argument proves that 28 is the only solution at any height in its own squareclass. The unrestricted conjecture remains open. [Proof for that squareclass](conjectura-nov30/descida-da-classe-28/ChabautyDaClasseDe28.md). [Unbounded four-to-one theorem](conjectura-nov29/quatro-ranks/README.md) · [Finite Lean certificate](excesso-zero-nov29/lean/Reproduction.md) · [Latest computational certificate](conjectura-nov30/fronteira-333/FronteiraContinua.md).

The earlier theorem `OMA.S_mo_212985.BitSieve.Certified.closed_range` uses the three sets from the accepted problem statement. The kernel checks the prime sums through 4,194,304. Between the previous bound of 37,551,402,026 and 596,946,687,124, the only triangular prime-prefix sum is 54,047,322,253. The nonprime-prefix sums through 343,100 and 343,101 lie strictly on either side of it.

`VerifiedRange.lean` contains the earlier bounded proof, the witness, and the reduction `OMA.S_mo_212985.Progress.remaining_after_window`. The bit-sieve modules reuse these results.

The extended theorem `OMA.S_mo_212985.BitSieve.Certified.Eight.closed_range` checks a further 2,048 blocks, through the prime prefix at 8,388,608. Its endpoint sum is 2,280,311,678,414. The extension contains 268,216 primes and no new triangular prime-prefix sums. The kernel reports only `propext`, `Classical.choice`, and `Quot.sound`. A separate import checked the equality of the bounded three-way intersection with the singleton containing 28.

The theorem `OMA.S_mo_212985.BitSieve.Certified.Sixteen.closed_range` checks the prime prefix through 16,777,216. Its extension from 8,388,608 adds 513,708 primes. The kernel checks the packed prime gaps against the segmented sieve and checks the square-residue filters against exact square testing. A separate import proves that the intersection of the three official sets with this closed range is precisely the singleton containing 28.

The earlier [direct search](ContinuousCoverage.md) covers all common values through 626,896,719,621,498,971,437,630,595. Its combined record includes all 21 triangular nonprime-prefix candidates, with the prime prefixes bracketing each value.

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


## Prime powers at the last prime

Write T for triangular sums, P for prime-prefix sums, and C for positive nonprime-prefix sums including 1. Suppose P(p) = T(t) with t positive. If 5t+3 ≤ p, the complementary sum C(p) cannot be a power of a prime. Every such triangular prime prefix automatically satisfies the separation when p ≥ 2^201. These statements concern an infinite range of indices.

The factorization 2C(p) = (p−t)(p+t+1) is the central step. The factors have opposite parity. Under the separation hypothesis their ratio lies strictly between 1 and 3/2, an interval that rules out a prime power for half their product. The large-index theorem derives the separation from Mathlib's explicit Chebyshev bound for the prime-counting function.

The theorem is `OMA.S_mo_212985.TerminalPrimePower.nonprime_prefix_not_isPrimePow_large`. After compiling `BaseDaProva` above, run

```bash
lake env lean -j 4 -R "$study" -o "$lib/PotenciaPrimaNoUltimoPrimo.olean" "$study/PotenciaPrimaNoUltimoPrimo.lean"
```

The axiom report for this theorem lists `propext`, `Classical.choice`, and `Quot.sound`. The remaining cases of the three-way uniqueness conjecture are open.


For indices p ≥ 1000, the theorem `OMA.S_mo_212985.TerminalPrimePower.terminal_prime_power_index_trichotomy` restricts all prime-power cases to three explicit index relations. If P(p) = T(t) and C(p) = r^k for a prime r, then either r = 3 and p = 5t+2, or p = 3t+1, or r = 5 and 3p = 7t+2. The same three axioms suffice. After compiling both `PotenciaPrimaNoUltimoPrimo` and `CotaFinaDaRoda`, run

```bash
lake env lean -j 4 -R "$study" -o "$lib/RazoesDaPotenciaPrima.olean" "$study/RazoesDaPotenciaPrima.lean"
```


## Classification of triangular prime sums with a prime-power complement

The only prime endpoint with both properties is 5, where P(5) = T(4) = 10 and C(5) = 5. Consecutive nonprime prefixes at 4 and 6 rule out 10 in the original conjecture. The proof combines an explicit bound due to Axler with a short reproducible sieve. [Proof and finite certificate](TriangularPrimePowers.md)

Lean independently restricts every prime endpoint above 2^23 satisfying these properties to 35,872,267 and 235,357,947,067, with prime base 3 and p = 5t + 2. The exact classification in the linked note covers these two endpoints as well. To reproduce this formal reduction, compile the previously listed certificates including CertificadoQuatro, CotaFinaDaRoda and RazoesDaPotenciaPrima, then run

```bash
for module in CotaPonderadaDosPrimos DiscrepanciaDaRoda MajoranteDosPrimos PesosDeSelberg CotaDiadicaDosPrimos RamosFinitosDaPotenciaPrima DoisExtremosDaPotenciaPrima; do
  lake env lean -j 4 -R "$study" -o "$lib/$module.olean" "$study/$module.lean" || exit 1
done
```

The final theorem is `OMA.S_mo_212985.TerminalPrimePower.terminal_prime_power_two_endpoints`. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`. The table of 221 integer Selberg weights can be reproduced with `python3 gerar_pesos_de_selberg.py --check`.

## An unconditional classification checked by Lean

`OMA.S_mo_212985.TerminalPrimePower.triangular_prime_power_iff` proves for every prime p and natural t that P(p) = T(t) and C(p) is a prime power if and only if p = 5 and t = 4. The corollary `triple_excludes_prime_power` rules out this entire class in the original three-way intersection. Lean uses no analytic estimate from Axler. It verifies a Selberg bound, a triangular-prefix sieve and the two remaining prime-count parities. The final axiom checks list only `propext`, `Classical.choice` and `Quot.sound`. [Short independent proof](TriangularPrimePowers.md)

After building the previously listed modules including CertificadoOito and DoisExtremosDaPotenciaPrima, run

```bash
for module in PotenciasPrimasNaJanela ParidadeDosParesCoprimos ParidadeDaContagemPrima ReindexacaoDeDivisores MascaraDosQuadrados CertificadoDaMascaraQuadrada SomaDosParesEmBlocos AvaliacaoDosParesEmBlocos ContagemDosParesCertificada ParidadeDasPotenciasPrimas ParidadeDosExtremos ClassificacaoDaPotenciaPrima PotenciasDoisPrimoNoExtremo; do
  lake env lean -j 4 -R "$study" -o "$lib/$module.olean" "$study/$module.lean" || exit 1
done
```

To reproduce the squarefree mask, run `python3 gerar_mascara_quadrados.py 485137 CertificadoDaMascaraQuadrada.lean`. To reproduce both block certificates, run `python3 gerar_contagem_dos_pares_certificada.py ContagemDosParesCertificada.lean` in the same directory.

## An arithmetic condition satisfied by 28

If a prime prefix is triangular, its nonprime complement has at most one distinct odd prime divisor, and the complement is not divisible by 2^21, the only possible prime endpoints are 5 and 11. Their prime sums are 10 and 28. Only 28 is a three-way intersection. This extension uses published explicit estimates and finite computation. Its proof and reproduction instructions are in [DyadicPrimePowers.md](DyadicPrimePowers.md).
The factorization and congruence reduction for every a ≥ 1 are checked in
`OMA.S_mo_212985.TerminalPrimePower.terminal_two_pow_odd_prime_structure`.

## A restriction on the sizes of the prime-power factors

For a triple at endpoints `(t,b,p)`, put `g=gcd(2t+1,2b+1,2p+1)` and `Q=P(b)C(p)/g^4`. At 28, Q is 646, and removing its largest prime-power divisor leaves 34. At any other coincidence, removing the entire power of any one prime must leave more than 100,000. Two independent finite enumerations verify this exclusion at all heights. They use explicit bounds for prime sums. [Proof and reproducible computations](PrimitiveCofactor.md)

The cofactor is also at least `Q^(5/12)/512` for every prime. The proof combines the spacing of rational numbers with the relative sizes of the four integer factors. [Uniform prime-power bound](PrimePowerShare.md)

A separate estimate shows how closely a fixed polynomial in the three endpoints can approach zero. For a polynomial of degree d, its absolute value is at least a positive constant times `(b/log b)^d` in every sufficiently large solution. The order is attained by `(b-t)^d`. [Proof with an explicit uniform threshold](PolynomialSeparation.md)

## Reproduce the larger kernel certificate

After compiling the preceding modules through CertificadoOito, SegmentosDaMascara and CotaPonderadaDosPrimos, compile the following modules in sequence. The final line verifies equality with the singleton in a separate import.

```bash
for module in PrefixosPorLacunas QuadradosPorRestos CertificadoDezesseis ConferirCertificadoDezesseis; do
  lake env lean -j 4 -R "$study" -o "$lib/$module.olean" "$study/$module.lean" || exit 1
done
python3 "$study/gerar_certificado_por_lacunas.py" "$stage/CertificadoDezesseis.lean"
cmp "$stage/CertificadoDezesseis.lean" "$study/CertificadoDezesseis.lean"
```

## The minimum cofactor checked in Lean

Lean classifies every common value whose normalized product leaves a cofactor at most 37 after division by any power of a prime. The endpoints are exactly t=7, b=9, p=11, and the factorization is 646 = 19 × 34. Thus the global minimum of the cofactor is exactly 34. The theorem uses the original three prefix-sum definitions. The kernel checks the small value range through 8,729,068,693,022, a weighted sieve for larger endpoints, the normalization by the gcd of the odd centers, and the finite set of surviving factor shapes. The proof requires no external numerical data or prime-sum estimates from the literature. [The formal classification](ClassificacaoDoCofatorMinimo.lean)

To reproduce after building the larger kernel certificate, compile the updated PesosDeSelberg module and then run

```bash
for module in FatoresPrimitivos ParteLivreDoProduto EnumeraCofatorMinimo GeometriaDoCofatorMinimo ClassificacaoDoCofatorMinimo VerificarMenorCofator; do
  lake env lean -j 4 -R "$study" -o "$lib/$module.olean" "$study/$module.lean" || exit 1
done
```

## A kernel proof through the original search range

Lean proves that 28 is the unique common value through 103,572,246,995,362 inclusive, covering the full range reported in the original MathOverflow post. Independent prime counting, summation and enumeration reproduce the endpoint and the five triangular prime-prefix sums in the interval. The generator reproduces seven sources byte for byte. [Proof, data and build instructions](HundredTrillion.md).

For the unrestricted problem there are two further results. If a triangular sum equals a nonprime prefix, subtracting the count of nonprime summands from the triangular index gives an integer. Eleven consecutive such integers cannot all occur. The argument uses exact prime increments, the previous continuous coverage and explicit estimates for prime sums. For primes where the two canonical excesses are close to zero as fractions of their final terms, all four pairs of parities still occur arbitrarily late. [Local spacing proof](ciclos_dos_zeros_exatos.txt) · [Parity and congruence results](CongruencesNearTheThreeSums.md).

A separate Lean module characterizes exact equality by the two residues inside a specified rectangle modulo the last prime. The denominator conditions hold for every prime at least 2^23. Across a single lower prime jump, the smaller factors at two exact triangular matches have greatest common divisor dividing two. [Modular test](DesviosNoUltimoPrimo.lean) · [Single prime jump](UmPrimoEntreExtremos.lean).

Two independent local scans found zero triangular nonprime-prefix sums among 1,000,000,001 consecutive lower endpoints centered on 55,691,042,365,834,801, a prime dividing its own prime-prefix sum. This is a separate interval well beyond the continuous coverage. [Exact endpoints, source hash and reproduction commands](janela_distante_55691042365834801.json).

## An obstruction shared by four square translates

At the actual endpoint 967, the prime prefix and nonprime prefix are both 71,208. Each triple of the four square conditions admits a rational translate with odd unit roots, as verified by explicit fractions. Eight binary equations show that no such translate works for all four. A second proof uses three factorizations and the places 2 and 23. The character test applies to infinitely many distinct spacing ratios. The signed half-sum of the first and last roots is exactly minus the terminal prime, providing another equation in the original problem. A real false positive at 832,747 shows the limit of the method. [Proof, data and reproduction](FourSquareDescent.md) · [Direct character argument](ThreeEdgeCharacters.md).

Two elliptic calculations give independent checks at triangular prime prefixes. At 1,327 a rank-one curve already excludes a rational unit translate. At 1,207,429 a rank-one quartic gives a contradiction modulo 271 even though all four target values are squares in that field. [The case at 1,327](auditoria_eliptica_1327.md) · [Quartic and finite-group check](cinco_curvas_dos_prefixos_triangulares.txt).

At any possible second solution, primes in a specified interval around the lower endpoint cannot divide either prefix. This excludes both adjacent prime gaps at every sufficiently large prime dividing its own prime sum. Shared powers in the three square roots constrain the denominators of two rational expressions in the actual prefix sums. If an odd prime congruent to 3 modulo 4 divides the terminal root, either its full prime power divides the difference of the lower indices, or an explicit prefix factor is a quadratic nonresidue. [Neighboring primes](primos_proximos_do_extremo_inferior.txt) · [Denominator bounds](fatores_e_levantamentos_dos_tres_centros.md) · [Nonresidue factors](fatores_nao_residuos_do_centro.txt).

If the largest odd divisor of the terminal prime plus one is at most 79, two explicit endpoint products must have independent positive square classes at every hypothetical second solution. Outward-rounded bounds on both actual prime sums reduce the forty unbounded families to eighteen composite candidates for equal square classes. The case with odd part three also has an independent JavaScript certificate. Lean proves the distinction directly for a power of two or twice an odd prime, and proves the entire rational obstruction at 1,327. [Unbounded odd-part theorem](OddPartsAtTheLastPrime.md) · [Geometric argument](SquareClassesAtTheLastPrime.md) · [Complete Lean result at 1,327](CasoEliptico1327.lean).

## Independent points and a formal four-square obstruction

At the prime endpoint 967, Lean verifies all four individually soluble triples and the impossibility of a common translate for the four rational squares with unit roots at 2. Denominators are unrestricted at 23. [Joint theorem with all four witnesses](QuatroTriplasDoPrimo967.lean) · [Full impossibility proof](CasoEliptico967.lean).

If a further coincidence exists with natural logarithm of its last prime at least 10^36, two explicitly constructed rational points on its quartic elliptic curve must be independent modulo torsion. The Jacobian of its genus-five curve must have rational rank at least six. The proof uses an unconditional height bound and the different rates at which the two points approach the origin on the real elliptic curve. [Mathematical proof](TwoIndependentQuarticPoints.md).

For any further coincidence, two adjacent prime prefix sums multiplied by the same nonprime prefix have distinct square classes. Two products formed by shifting the lower indices by one also have independent classes. The real angles of two primitive norm representations give a further necessary condition for products of complementary prefixes to have the same square class. [Adjacent prefixes](centros_separados_pelo_primo.md) · [Angle and divisor conditions](angulo_gaussiano_dos_produtos_dos_prefixos.txt). The individual nontriviality theorem for signed indices also has a [Lean proof](ClasseIndividualDosCentros.lean).

## Exact divisor tests and a further 303,607,101 prime prefixes

At the actual prime 34,059,983 the candidate index difference divides twice the lower prime sum, satisfies the parity and size requirements, and passes the quartic congruence modulo the terminal prime. Both original equalities fail. Lean verifies the two prefix sums, both strict brackets, and the failure modulo the square of the prime. [Exact test and counterexample](TerminalGapFilter.md).

For every prime at least 2^23, the divisor test modulo the square of the last prime is equivalent to a genuine coincidence. A first-power test also suffices when the reconstructed lower endpoint lies in a certified window. Both implications are checked in Lean. For unbounded primes there are constructed inputs with errors o(B) that preserve the two true cutoff indices while passing the first-power test one step outside its symmetric window. [Squared-modulus theorem](ExatidaoDaLacuna.lean) · [First-power window, its proof and limitations](FirstPowerWindow.md).

For an integral target, rationality of the difference of the two real inverse triangular indices is equivalent to both lower prefix conditions. In the next billion lower endpoints above 36 trillion, the corresponding increasing function crosses 16,157,498 integer levels, all at nonintegral heights. Starting at the first prime sum above this interval, two sieves checked another 303,607,101 prime sums and found none triangular. The common value 28 is unique through **626,992,790,417,932,180,626,012,992** inclusive by finite computation. The Lean certificate of bounded uniqueness reaches 103,572,246,995,362. [Derivation, data and reproduction](RationalCrossings.md) · [Lean rationality equivalence](FaseDosDoisRadicais.lean).

## Arithmetic restrictions at the genuine prime endpoints

For each of the 19 recorded triangular/nonprime crossings above 28, an odd prime divisor of one of the adjacent triangular indices detects the failure of the third equality. A separate Lean theorem proves that for a terminal prime greater than twice the larger triangular index, two triangular numbers with fixed difference admit no nonzero common translation by a multiple of that prime. At the actual prime 34,059,983, Lean determines the unique signed translation of the two prefix targets. [The 19 witnesses](testemunhas_nos_fatores_do_indice.md) · [Translation theorem and example](RigidityOfTranslatedTriangularPairs.md).

The two outer terms of a four-term arithmetic progression around the triangular targets give a squarefree parameter d and a rational point of infinite order on an elliptic curve. This yields a rank test by two representation counts. Among 923 initial parameter classes through 45,000, 181 admit a prime-factor allocation and have equal counts. At 28 the counts agree at 160. The genuine prime 61 passes the allocation test and fails the rank test by 4560 against 4368. [Formulas, verified examples and table](OuterTermsOfThePrimeSums.md) · [Small classes and their heights](QuadraticFieldsAtFourTerms.md).

There is an unconditional location bound for the first prime reaching an integer triangular/nonprime crossing. In each sufficiently large band [Z,2Z], put L=log Z and H=L^(3/5)/(log L)^(1/5). All such prime endpoints with d at most exp(0.10 H) lie in intervals of total length O(Z exp(-0.10 H)). The bound allows d to grow with height. Separately, for each fixed K, a positive lower proportion of upper primes belong to consecutive blocks where any coincidence would force both outside squareclasses to have only prime factors greater than K. The possibility of an isolated coincidence remains open. [Uniform location proof](PrimeWindowsForGrowingSquareclasses.md) · [Consecutive blocks and large prime factors](ResiduesAtTheLowerCutoff.md).

## At the preceding prime sum

The prime step from 501 to 568 supplies an integral obstruction which congruences alone cannot detect. Lean proves that the equation x² − 4009y² = 536 admits solutions modulo every positive integer and has no integer solution. The class-group condition for the general norm equation is explicit. For the 19 recorded triangular/nonprime crossings above 28 and all eight published triangular/prime crossings above 28, we verify a prime divisor of a preceding discriminant giving a quadratic nonresidue. [Results, code and Lean certificates](NormsAtThePreviousPrimeSum.md).

At a potential triple hit, if the preceding discriminants have the same squarefree part, their common part restricts the prime factors of the lower prime sum. In particular this sum cannot be a prime power in this case above the verified range. Two triple hits must be separated by at least (2−o(1))√log p prime indices. Two partitions of a 910,815,110-prime interval checked every pair of upper discriminants at distances through 100. All 91,081,505,950 pairs had different squarefree parts. [Equal classes at a single step](EqualClassesBeforeTheJump.md) · [Spacing and moving cutoffs](DistinctSquareclassesOfConsecutivePrefixes.md) · [Finite comparison](NearbyPrimePrefixPairs.md).

Two independent prime-prefix scans extend continuous uniqueness through 627,115,245,372,838,337,261,172,863 inclusive. Lean separately classifies the five positive triangular prime prefixes through 103,572,246,995,362. [Verified endpoints and reproduction](UpperPrimeSearchContinuation.md).

## Blocks of primes and changes of the lower cutoff

Among 910,815,110 successive primes, each series of discriminants has different squarefree parts in all 91,081,505,950 pairs within 100 steps. The second scanner follows the least nonprime cutoff at every step. It added 168,845,781 lower primes. [Lower scan, both partitions and controls](NearbyLowerCutoffPairs.md) · [Upper scan](NearbyPrimePrefixPairs.md).

For each fixed 0 < δ < 1/5, apart from a proportion O(X⁻ᶜ) of starting primes between X and 2X (for some c > 0), any two distinct upper prime indices among the next ⌊X^δ⌋ steps yield disjoint sets of squarefree parts, even when the two lower cutoffs can be chosen independently from the whole block. For the upper prime sum alone one may take any δ < 1/4. [Proof for polynomial-length blocks](PolynomialPrimeBlocks.md).

At a possible later match with canonical lower cutoff B, holding the upper prime sum fixed and moving the lower cutoff by at most 18,600,000 integers in either direction gives only one triangular value, T(B), with the possible additional value T(B+1) when B+1 is prime. A separate divisibility restriction excludes a lower prime sum that is a prime power dividing the preceding upper prime sum. [Fixed upper sum](NearbyMixedCutoffs.md) · [Cofactors and Lean certificate](AnteriorCofactors.md).

A uniform bound for the multiplicity of each squarefree part also gives lower bounds for the number of distinct classes in both sequences. [Multiplicity estimates and rational exponent checks](MultiplicityOfPrimePrefixSquareclasses.md).

## Minimum simultaneous distance in the last two search intervals

For every one of the 910,815,110 prime sums in the interval, at least one of its distances to the triangular and positive-nonprime prefix sums is at least 355,448,157. The unique minimum of the larger of the two distances occurs at prime 201,675,410,559,013. Its prime sum is 355,448,157 below the nearest triangular number and 312,874,821 above the nearest nonprime sum. [Exact minima, witnesses and reproduction](margem_inteira_da_fronteira.md).

## An unconditional counting bound for three-way coincidences

For a common positive value s, count its terminal prime once. In a dyadic range of terminal primes [X,2X], the count is O(X^(2/3) exp(−0.001 V)), where V=(log X)^(3/5)/(log log X)^(1/5). In particular, the sum of s^(−1/3) over all three-way coincidences converges. The argument applies even beyond every finite search interval; isolated coincidences are compatible with this estimate. [Proof and analytic inputs](ThreeWayCurvatureBound.md) · [Exact verification of the exponent choices](check_three_sequence_exponents.py).

## Changing both indices near an exact intersection

At any potential further intersection, none of the 118 adjacent triangular indices at distance 1 through 59 can give a triangular mixed sum at any lower cutoff within 2,300,000 integers. Two implementations independently enumerate the corresponding rectangles at ten known triangular prime sums. A separate proof shows why simultaneous proportional reduction of the three endpoints, including substitution of the ordinal of the terminal prime, cannot descend to a smaller positive coincidence. [The integer exclusion and its Lean proof](TwoIndexTriangularWindow.md) · [Proportional scaling of the actual prefixes](DescidaProporcionalDosPrefixos.md).

## Powers in the actual interval of prime summands

If the sum of primes between the lower nonprime cutoff and the upper prime endpoint is a power of two, its exponent is 1 modulo 4 and at least 9, by the official-prefix Lean theorem. For twice a fourth power, the associated quartic plus one has two nontrivial factors of controlled size. A separate comparison of the prime sums before and after the terminal prime gives cofactor restrictions on coincident square classes. [Power-of-two and cube cases](PowersOfTwoInThePrimeInterval.md) · [The quartic norm and its factors](QuartasPotenciasNaDiferenca.md) · [Crossed products at the last prime](ProdutosCruzadosDoSalto.md).

## A lower bound of 378 digits for a power-of-two interval sum

At a triple coincidence, a power-of-two sum of the primes between the two endpoints has exponent at least 1253. Two independent enumerations agreed at each of the 291 eligible exponents from 89 through 1249. A separate audit enumerates the norm solutions for each of the 13 positive prime-sum and nonprime-sum coincidences in the cited OEIS record. Only 28 attains its true lower endpoint among these entries. [Derivation and reproducible search](DyadicPrimeIntervalBound.md) · [Audit of the 13 known coincidences](auditoria_normas_a154587.md).

## Continuous coverage through the next forty billion upper endpoints

Two separate sieves checked all 1,214,441,666 prime sums in the next block. No additional sum was triangular. Both endpoint prime counts and both prime sums were independently verified, giving bounded uniqueness of 28 through 627,360,196,888,738,959,883,864,195 inclusive. [Proof and reproduction](upper_prime_40b/UpperPrimeFortyBillion.md) · [Combined continuous coverage](ContinuousCoverage.md).

## An arithmetic restriction at each individual endpoint

Reducing the two factorial series modulo a prime gives a quadratic bound on the first nonzero coefficient, certified in Lean for the reduced series. Together with the prime number theorem it improves the uniform growth bound for reduced endpoint denominators and gives a separation estimate for approximate hits. A related argument bounds the size of coefficients in any polynomial relation among the endpoint and its two indices, even for primitive data. [Denominator and near-hit estimates](ModularMultiplicityAtTheCutoff.md) · [Coefficient heights](PolynomialRelationsAtOneCutoff.md) · [Lean coefficient bound](SeriesFatoriaisModuloPrimo.lean).

## Multiplicity by the number of primes between the endpoints

Any further hit requires over five trillion intervening primes. For every sufficiently large number of intervening primes there can be at most two hits with that count. A separate Lean proof shows that the sum of those primes determines at most one genuine triple. [Count-level theorem and numerical bound](MultiplicityByPrimeIntervalLength.md) · [Uniqueness for a fixed interval sum and angular multiplicity](MultiplicidadeAngularDaNorma.md) · [Pairwise counting estimates](TwoSequenceLogarithmicSaving.md) · [Limit of using two norms and the terminal jump](ExactPrimeJumpAndTwoSmallNorms.md) · [Minimum linear-relation heights in 31 actual prefixes](AlturaMinimaDasRelacoesLineares.md).

## Kernel-checked uniqueness through 128,615,914,639,624

A further 393,972 prime prefixes extend the formal uniqueness interval by 24.18%. The proof reuses the preceding certificate and composes four checked implications through the endpoint 2^26. [Theorem, source hashes and reproduction](lean-ate-2a26/SixtySevenMillion.md).

## Triangular nonprime sums between two full coincidences

Two sufficiently large coincidences with a repeated or decreasing intervening prime count must be consecutive among all triangular nonprime sums. The proof gives a two-sided prime-density condition for three nearby triangular nonprime sums. [Theorems and finite determinant test](PrimeCountsBetweenUnrestrictedHits.md) · [58,020 exact interior checks](LowerChordControls.md) · [A companion restriction on upper prime prefixes](SlidingPrimeIntervalAtFixedCount.md).

## The prime mean and large divisors at one prospective coincidence

The interval mean exceeds the upper median by rank and lies below the midpoint of the two endpoint primes. At most one endpoint prime divides the product of the interval sum and its total midpoint deficit. If distinct primes in the block divide these two integers, the reduced denominator of the mean determines exactly which divisors of the prime count yield a representation of a multiple of the endpoint sum. [Effective bounds and reflections](MediaNoIntervaloPrimo.md) · [Rigidity theorem and controls](RigidezDaRepresentacaoDaMedia.md).

## Short and long spans between triangular nonprime sums

A finite Lean determinant test forces collinearity at short spans. For sufficiently long spans in a dyadic interval all intermediate real triangular indices lie above the chord, even one step from an endpoint. All 1,330 triples of the 21 recorded integral cutoffs have negative determinant. [Theorems, proof, and checks](ShortSpansForTriangularNonprimePrefixes.md).

## Opposite chord inequalities for the two prime-count coordinates

For three exact overlaps of the prime and nonprime sums the ratio of new prime to new nonprime terms strictly decreases across the split when the outer span exceeds the short-interval threshold. This includes nontriangular overlaps, arbitrarily unbalanced cuts and different octaves. A finite determinant test gives exact collinearity at short spans. [Proof and signed checks](OppositeCurvaturesAtPrimeNonprimeOverlaps.md).

## Sharp prefix ranges and a further 32,601,017 genuine prime prefixes

The only positive common value through 627,366,773,146,652,585,339,346,584 is 28. Every prime prefix in the new interval was checked directly. Independently, ordered subset bounds on 256 upper and 2,882 lower blocks excluded all 28,957 potential combinations of triangular value and upper rank. [Proof, controls and reproduction](ExactPrefixEnvelopes.md).

## Local changes that preserve prime counts and sums outside a window

Every sufficiently large triangular target can be reached by altering prime labels in two short windows with exact conservation outside. One window suffices whenever either true pair already exists. The changes can use semiprimes whose least factor approaches their square root or squarefree numbers with any fixed number of prime factors. [Proof and factor checks](BalancedSemiprimesAtTheCutoffs.md) · [Elementary argument](LocalPrimeLabelChanges.md) · [Linear sieve alternative](RoughCompositeSwapsInShortWindows.md) · [Shorter windows for three factors](ThreePrimeFactorChanges.md).

## The last lower prime distinguishes 28 and constrains every further candidate

Among all triangular nonprime prefixes at composite cutoffs, 28 is the only one divisible by the last prime below that cutoff. The lower prime sum is always coprime to the same prime. A larger interval of primes has at most one explicitly prescribed divisor of either triangular sum or the lower prime sum. [All-height proof and reproducible checks](LastPrimeOfATriangularNonprimeSum.md) · [Classification of exceptional translation primes](isolated_arithmetic_translation_primes.md).

## The upper terminal divisor and nearby triangular indices

Five is the sole prime dividing its own triangular prime prefix. Its prefix is 10 and the nonprime sums skip it, so a terminal upper prime never divides a triple overlap. Lean verifies this classification and a two-prime rigidity lemma. The associated notes establish quantitative constraints for translated genuine prefixes and identify the limits of the block-sum congruence. [Terminal prime and moving cutoffs](terminal_upper234_translated_prefixes.md) · [Minimal triangular indices](strip234_minimal_indices.md) · [Block-sum congruence](terminal_upper234_conic_barrier.md).

## Official finite uniqueness through 813,577,626,225,077

The Lean kernel now verifies the exact singleton equality through 813,577,626,225,077. Checking small divisors across actual prime gaps excludes 23,600,698 new nonprime prefixes. Lean also verifies the triangular nonprime prefix at the immediately following value. The checked assembly uses the original project sets. An independent Go program checks every lower prefix from 1. [Proof, source hashes and reproduction](LowerFactorCertificate.md).

## Continuous coverage through 630,386,234,177,496,617,696,922,238

Across 86,513,362,944 additional integer positions, both the block search and the consecutive-prime-gap search found zero triangular nonprime prefixes. Together with the previous overlap this raises the inclusive uniqueness bound to 630,386,234,177,496,617,696,922,238. Four endpoint counts and four endpoint sums verified the join and final value. [Records and reproduction](ContinuousCoverage36100.md) · [Continuous search history](ContinuousCoverage.md).

## The penultimate prime cannot divide a triple overlap

Among triangular nonprime prefixes, the penultimate lower prime divides the value only at 435, which lies strictly between consecutive prime sums. No second triple can have a divisor of the common value or the lower prime sum among the last sixteen lower primes. Large divisors farther down the interval have explicit classifications. A Lean-checked descent for x²−8h²=1 excludes a strip of divisors of the true lower difference when the triangular index is odd. [Proofs, effective estimates and finite checks](legendre235_rank_note.md) · [Independent prime-sum computation by weighted Legendre recurrence](legendre235_note.md).

## A certified prime jump extends official uniqueness through 1,604,393,353,172,780

A kernel computation of actual prime sums at consecutive integer cutoffs excludes the triangular nonprime value 813,577,626,225,078. Another eight lower certificates eliminate 15,827,187 nonprime prefixes up to the next pair. The exact singleton theorem now reaches 1,604,393,353,172,780, inclusive. [Proof and reproduction](UpperJumpAndSecondLowerInterval.md).

## The predecessor prime characterizes 28 without a height bound

If the prime prefix through p is triangular, the largest prime strictly below p divides that prefix precisely when p=11, giving q=t=7 and value 28. Lean checks the full classification. A separate factorization excludes any terminal prime divisor of the interval sum when 8(B−t)²+1 is square at a prospective further hit. [All-height predecessor theorem](PreviousPrimeOfATriangularPrimeSum.md) · [Interval sum and its preceding prime jump](legendre235_terminal_cofactor.md).

## Prime jump at 245,648,639 and the third certified lower interval

The new prime bracket excludes the triangular nonprime prefix at cutoff 58,350,828. Fourteen further lower certificates eliminate 27,433,311 nonprime cutoffs and identify the next triangular value at cutoff 87,388,600. [Proof, data and reproduction](ThirdLowerInterval.md).

## Prime divisors near the end of a prefix and neighborhoods of an exact triple

The second preceding prime divides a triangular prime prefix exactly at 2+3+5=10, which is skipped by the nonprime sums. Every hypothetical further triple has a certified upper cutoff above 254,683,531. A separate result gives bilateral approximate returns on a polynomial scale and lower bounds on the distance to the two lower sequences at intervening ranks. [Divisor classification](tail241_prime_divisors.md) · [Signed near and distant prefixes](SymmetricReturnsAroundAHit.md) · [Exact adjacent blocks](jump240_adjacent_nonprime_blocks.md) · [Changes of the two cutoffs](phase240_overshoot.md).

## Local lines through exact hits in all three rank coordinates

Any sufficiently high cluster inside a polynomial window of upper prime ranks must lie on one line in prime rank, triangular index and nonprime rank. The finite determinant, moment and parity tests have Lean proofs. At stride one, two matching triangular and nonprime blocks force four consecutive composites and leave a positive central discrepancy equal to the prime sum through the middle cutoff. [Local lines and exceptional windows](exact242_rank_lines.md) · [Complete stride-one classification](TwoPrimeJumpsInThreeProgressions.md).

## Prime-power differences with no upper cutoff on the later value

Lean proves that every later triangular prime prefix has at least two distinct prime divisors in its difference from 28 or from 10, when that difference is positive. For the 21 registered lower pairs, the only later triangular nonprime pair at a prime-power distance is (1,28). None of the ten listed upper pairs has a later triangular prime-prefix partner at such a distance. [Classification](difference243_prime_power_differences.md) · [One-sided search and independent brackets](UnboundedPartnersOfKnownPrefixes.md).

## All lower pairs through 36.2 trillion and ratios at one triangular pivot

A block scan and a prime-gap scan found zero new triangular nonprime sums in the additional 100 billion cutoff positions. The previously unexamined stretch in the lower-pair inventory has also been checked. Exactly 21 lower pairs occur through 36.2 trillion. For every lower pair above 28, in any range, each pair of the five specified growth and density ratios is multiplicatively independent. [Coverage record](ContinuousCoverage36200.md) · [All-height ratio theorem and proof](PrimeDensityAtThePivot.md).

## Formal interval through 4,720,790,338,332,705

Lean verifies the two prime prefixes around the candidate at 3,603,538,956,517,305. Seven lower proof modules extend uniqueness through the next 11,924,374 nonprime cutoffs and isolate the following triangular boundary. A separate quotient-table sieve is proved correct for all natural inputs. [Theorem and reproduction](HundredMillionLowerCutoff.md) · [Quotient-table sieve](legendre244_note.md).

## A necessary and sufficient residue test at one triangular value

For a genuine nonprime cut and prime cut above a triangular target, two neighboring inequalities and a single congruence modulo the lower cutoff are exactly equivalent to both sums hitting the target. Lean checks the equivalence on the official sets. At actual coincidences the combined tail length h+k and the weighted count 2h+k are strictly increasing. [Lean theorem and exact test](ExactPivotCut.md) · [Ordered labels](PivotCountLevels.md) · [Bounds on the true tail counts](pivot244_tail_count_forms.md).

## Empty blocks inside prescribed short intervals and beyond the continuous frontier

Every sufficiently large interval [X,X+H] with X^(17/30+epsilon) <= H <= X contains a run of order sqrt(H) cutoffs whose nonprime sums stay at least a constant times H/log X from every triangular number. Two exact modular methods also certify distant windows following twelve decimal anchors, including more than a billion physical positions each after 10^25 and 10^26. [Short-interval theorem and finite crossing](EmptyBlocksInShortIntervals.md) · [Twelve decimal windows and source verification](pivot_sieve244_decimal_horizons.md).

## Testing the first unresolved ranks with primes and certified composite offsets

Five exact local prime enumerations and a second factor test exclude triangular nonprime sums over 40,247,716 nonprime ranks altogether. At the two largest anchors, certified composite offsets and bounds for the remaining tail extend the separate empty windows to 1,739,706,141 ranks after 10^25 and 2,150,712,802 after 10^26. Each window uses its published starting prime sum. [Five local enumerations](ActualPrimesAtDecimalCandidates.md) · [Two partial sieves and elementary bounds](remote248_moments.md).

## Prime-prefix windows and adjacent divisors at a possible triple

A Lean certificate excludes triangular prime sums throughout twelve separate windows from the stated decimal prime-sum anchors. The largest covers 484,984,500 physical cutoffs, including 10^26. For unrestricted hypothetical triples, the two consecutive lower endpoints impose an explicit quadratic-residue condition involving the last prime and the preceding interval sum. Genuine false candidates show what the local test leaves open. [Formal windows](upper248_note.md) · [Adjacent divisors and the preceding prime sum](cross248_adjacent_moduli.md).

## Simultaneous gaps on the triangular index and the empty-prefix convention

A prescribed polynomial window of triangular indices contains a run across multiple prime-prefix steps with a growing lower bound on the distance to any prime sum. Combined with the lower-block theorem, the same triangles stay away from both prefix sums. The four-block arithmetic is verified in Lean. Direct prime-sum brackets also exclude both sequences on 903,014 consecutive triangular indices near the lower 10^15 anchor. [Proof and finite checks](GapsInBothPrefixSums.md). A separate Lean result relates the displayed MathOverflow formula to the zero-inclusive OEIS convention. [Empty-prefix equivalence](OeisEmptyPrefix.md).

## Two-sided omission bounds at the two largest decimal anchors

Definitive individual primality checks supply a lower bound on the rank moment after 10^25. A separate odd-offset sieve using 60,454,705 sieving primes supplies an upper bound after 10^26. Combined with exact integer-root tests, the elementary routes certify separate windows of 1,814,819,276 and 3,052,319,093 nonprime ranks. [Bounds, witnesses and reproduction](TwoSidedDecimalMoments.md).

## Where the two pivot gaps occur separately and how small their combined remainder gets

Every sufficiently large interval [X,8X] contains a consecutive run of order X^(19/40)(log X)^(19/80) triangular indices on which the two necessary gap tests never both succeed. Each test individually succeeds many times there. On whole octaves the combined tests have an asymptotic count, with a change of regime for the positive growing-modulus remainder at relative scale 1/log X. A finite control compares the true cutoffs at all 903,014 indices of a verified window. [Theorem, asymptotic counts and arithmetic check](NoSimultaneousPivotGaps.md).

## The semiprime correction and checked prefix tables at the fourth candidate

At cutoff 1,343,338,849, Lean proves the exact semiprime correction 28,397,779,524,081,127. The larger certified prime-prefix lookup covers 0 through 1,216,847 and the dense lookup covers 0 through 36,863. The endpoint theorem takes the remaining full sifted sum as an explicit hypothesis. [Proof, values and reproduction](SemiprimesAtTheFourthCut.md).

## A kernel-checked prime-prefix jump over 44,000,970,048,906,445

Lean certifies the sifted sum 72,398,750,852,640,833 and therefore the exact prime sums immediately below and above the fourth triangular nonprime prefix beyond 10^14. A separate import checks the exclusion in the original prime-prefix set. [Proof and reproducible computation](CubeRootSieveAtTheFourthEndpoint.md).

## Formal interval through 44,067,383,554,687,502

The lower certificate classifies all integer cutoffs from 100,000,000 through 305,000,000 and isolates one triangular nonprime prefix. The certified jump in the prime sums skips it. The resulting theorem on the official sets extends past the final nonprime prefix to the next triangular boundary. [Theorem and reproduction](SingletonThrough305Million.md).

## Translation-averaged coincidences and the estimate needed at zero shift

The predicted density follows for an average over shifts of the two complementary prime masses. For the unshifted sequences a signed correlation with auxiliary primes below the square-root scale counts exact intersections up to controlled error. A uniform bound strictly below one would give eventual absence; proving that bound and obtaining an effective threshold remain open. [Translation average](DensityHeuristicAtExactPrimePrefixes.md) · [Two-form criterion and finite controls](TwoFormsAtSquareRootModuli.md).

## A power saving away from the nearly tangent configurations

For each fixed K > 0, the number of exact intersections in an upper-prime octave outside the specified nearly tangent configurations is O_K(X^(2/3 − 0.00001)). The estimates for the remaining configurations still allow an isolated intersection at arbitrarily large height. The proof also gives an example of a smooth cumulative sum satisfying the available first-derivative estimates while its tangent expression vanishes on a long interval. [Argument and remaining case](SmallNormalTangencyAtThreeWayHits.md).

## Global exclusions for rational scalings of the prefix cutoffs

No two distinct triangular prime prefixes can be obtained from each other by multiplying both centered coordinates by an integer. The same holds for triangular nonprime prefixes. The Lean kernel also checks both directions belonging to 28 at every height. Among nonprime prefixes, all 21 previously recorded directions are excluded forever after the search, and any repetition of a new direction would require an odd reduced denominator of at least 1867. [Proof and Lean certificates](NoIntegerScalingOfTriangularPrimePrefixes.md) · [Rational scales at lower cuts](RationalScalingOfTriangularNonprimePrefixes.md) · [Rational scales at prime endpoints](SmallDenominatorScalingOfTriangularPrimePrefixes.md).

## Exact prime patterns at all three cutoffs

A genuine later prime prefix has the same primality pattern as 28 out to radius three at all three cutoffs, including both excess residues modulo three. At radius four the triangular cutoff alone identifies the known value. For almost every sufficiently large prime center, even three much longer complete patterns and two matching residue tests can coexist with many distinct exact excesses. Other patterns could still contain isolated coincidences. [Proof and kernel-checked example](PrimePatternsAtCanonicalCutoffs.md).

## One root for both terminal steps

At the true prime prefix through 401 and its canonical nonprime cutoff 188, both terminal norm equations have integral solutions. No two solutions share their first coordinate, as the two forced square residues modulo nine differ. Lean checks the witness, the general modular condition and the necessary common root for any triangular target. A separate verifier checks the norm obstructions for the 13 recorded exact prime and nonprime overlaps. [Proof and certificates](SharedTerminalNorms.md).

## Formal interval through 83,556,903,507,072,345

Lean excludes every triangular nonprime prefix from the preceding cutoff through 419,791,180. At the next cutoff the triangular value lies strictly between two certified prime-prefix sums. Together with the gap to the next triangular number, this extends the theorem on the original integer sets. [Proof and reproduction](SingletonThroughFifth.md).

## Distinct quartic isogeny classes at prefix hits

The quartic curves associated with distinct three-way hits have different prime divisors in their reduced j-denominators. Lean checks the separation from explicit prime-sum envelopes and rules out every bidirectionally monic polynomial path through any extension field. The written proof obtains the envelopes from Axler and applies the modular-polynomial theorem to exclude isogenies over the algebraic closure. A separate argument extends separation to triangular nonprime prefixes with the first prime sum reaching their value, including when that sum overshoots. [Exact hits](IsogenySupportAtTwoHits.md) · [Triangular nonprime prefixes](QuarticCurvesAtLowerPrefixes.md).

## Sixth crossing and formal interval through 83,568,312,562,891,379

Lean excludes the triangular nonprime prefix at 663,430,730 by an exact prime jump of 2,983,842,709. Kernel-checked prime windows extend the continuous singleton through 83,568,312,562,891,379 and exclude a separate interval containing the sixth target. [Theorems, endpoints and reproduction](SixthCrossingAndWindows.md).

## Recognizing a target from two earlier prime sums

For every terminal prime from 400,000,000 onward, Lean proves that two integer products computed with preceding prime sums are both squares exactly at the prime-prefix endpoint. The two square classes distinguish all integers within each jump. The possible remaining three-way coincidences are exactly the lower targets that pass both tests. [Proof, actual controls and small prime witnesses](TwoEarlierPrimeSums.md).

## Effective separation of lower coincidences within actual prime jumps

For every lower coincidence at a cutoff of at least 400,000,000, Lean bounds the distance to every larger lower coincidence. At most one can occur in the same prime jump. At the upper endpoint, two specified genuine sums are both triangular exactly when the lower candidate is hit. [Theorems, controls and proof](SpacingAtLowerCoincidences.md) · [Possible collisions of other square classes](lower-class-collision/LowerShiftSquareclasses.md).

## Two-sided grid levels and the nonprime jump at 600,605,016,143,706,003

Strictly adjacent grid levels around the true prime endpoint have label difference two exactly at a triple coincidence. All ten listed triangular prime prefixes have exact two-sided controls. Lean separately excludes the full open interval between two genuine consecutive nonprime sums around the listed value 600,605,016,143,706,003. [Two-sided proof and controls](upper-level-audit/BilateralLevelsAtPrimeEndpoints.md) · [Nonprime-prefix interval certificate](upper-triangle-lower-cut/Reproduction.md).

## One candidate per prime jump at all heights

For every prime, its entire half-open jump contains at most one value common to the official triangular and nonprime sum sets. Lean checks all cutoffs. A separate sieve gives the 17 small positive candidates and their distinct jumps. [Theorem, examples and proof](OneLowerValuePerPrimeJump.md).

## Continuous formal interval through 208,981,195,057,696,006

The lower certificate covers every nonprime cutoff strictly after 419,791,181 through 663,430,729. This joins the previous continuous interval to the sixth prime window. A second cutoff certificate extends the range beyond that window. [Combined theorems and reproduction](SingletonThroughSixth.md).

## Two distinct prime divisors at triangular nonprime prefixes

At every genuine triangular nonprime cutoff from 4 onward, two of four specified coprime factors each have a prime divisor greater than 5. Both separate sequences of triangular prefixes also satisfy a growing lower bound on two prime factors. At actual prime/nonprime overlaps with one further square, a Lean proof and S-unit computations exclude additional supports. [Unrestricted lower-prefix result](prime-nonprime-nov29/FourFactorsAtActualPrefixes.md) · [One-square branch](prime-nonprime-nov29/SmoothPrimeFactorsAtOneOuterSquare.md).

## Rational directions at genuine prime cutoffs

The first prime sum reaching a triangular nonprime prefix determines two rational ratios. In each octave of the upper ratio, only a subpolynomial number of pairs have both reduced denominators bounded by a fixed power of that ratio. The proof also counts actual exceptional indices in fixed Pell and exponential families. A separate Lean theorem gives an exact spacing inequality when two triangular nonprime prefixes cross exactly one prime. [Rational directions](centro-comum-nov29/RationalDirections.md) · [Uniform smooth expansion](centro-comum-nov29/FullExpansion.md) · [Spacing across primes](spacing-new-nov29/LowerHitsInPrimeGaps.md).

## Two further Pell candidates and the two separate prefix sequences

The 24th positive square triangular value and the 13th triangular value of the form 28 times a square both lie strictly between consecutive nonprime prefix sums. A second solution of the latter form must therefore reach at least 6929648328084336097937255424247420114800. Among all 67 positive triangular values through 10^30 with squarefree part at most 7, only 28 is a prime prefix, while 1 and 28 are nonprime prefixes. Lean proves the Pell enumeration, and the numerical prefix sums have separate audits. [Both classifications and reproduction](pell-values-nov29/PellPrefixValues.md) · [Index 13](perfect-61-nov29/pell13.md).

## Superpolynomial denominator thresholds at Pell and Mersenne indices

For each fixed eta between zero and one quarter, only N^{o(1)} indices in [N,2N) of an exponentially growing family of triangular indices can have the reduced upper-center denominator at most exp((log N)^(1+eta)). This applies to first prime crossings throughout each positive Pell family and to triangular indices of even perfect numbers. The same estimate counts distinct pairs of centered directions at triangular nonprime prefixes. The growing-degree determinant argument includes a proof of its uniform lower bound and an exact check through sixteen columns. [Proof and hypotheses](centro-comum-nov29/GrowingDegree.md).

## Counting distinct directions and repetitions at different prime cutoffs

For a fixed bound on both denominators, the number of distinct direction pairs realized up to prime cutoff X is O(sqrt(log log X)). This includes first crossings at genuine triangular nonprime prefixes. A four-row determinant bounds the number of repeated differences on the integer index grid. A shorter window forbids even two representations of the same difference. Separate exact prime-count identities restrict the spacing of multiple cutoffs on a single direction. [Square-root estimate](centro-comum-nov29/FourPairs.md) · [Short-window separation](centro-comum-nov29/HermiteWindows.md) · [Three-by-three grids](centro-comum-nov29/ThreeByThree.md) · [Counting repeated cutoffs](repeticao-direcoes-nov29/Indice.md) · [Spacing, means and examples](repeticao-direcoes-nov29/Integral.md) · [Even perfect numbers and the exponent 89](perfect-61-nov29/Extra.md).

## A continuous Lean certificate above 210 quadrillion

Two kernel-checked blocks rule out triangular nonprime prefixes over another 2,097,152 consecutive endpoints. The next triangular value then extends the official singleton theorem through 210,306,232,365,867,099 inclusive. A fresh Lean import audits the final axioms. [Reproduction and transfer from the earlier bound](excesso-zero-nov29/lean/Reproduction.md).

## Single-prime witnesses and the minimum number of omissions

At every sufficiently large nontriangular overlap of the prime and nonprime prefixes, a positive proportion of the primes in each terminal interval of length p^θ yield a local obstruction, for θ > 1/2 + 1/(2√e). At a triangular overlap there are no such witnesses. Fixed finite windows supply 27,413 witnessed primes. Among the 21 recorded triangular nonprime sums the exact minimum number of prime omissions is four for 415416, verified in Lean. A separate perturbation result explains which data can survive a change in the prime-prefix excess. [Terminal primes](excesso-zero-nov29/discriminante/TerminalWitnessDensity.md) · [Exact classification](excesso-zero-nov29/omissoes/Omissoes.md) · [Perturbations](excesso-zero-nov29/indice/AjusteDoSalto.md).

## Uniqueness when the lower prime sum is a prime power

When C(B) is triangular and P(B) is a prime power of exponent at most 10,000, the only possible cutoff is B=9, giving C(B)=28 and P(B)=17. The proof uses two independent enumerations with rigorous logarithm bounds. For arbitrary exponents, cutoffs with P(B) equal to a fixed multiple of a prime power grow more slowly in number than every positive power of log B. A separate Lean module checks modular exclusions on all thirteen archived prime/nonprime overlaps and proves an explicit sufficient condition for unrestricted uniqueness. [Prime-power exclusion](excesso-zero-nov29/sinal-exato/PotenciaPrimaInferior.md) · [All-exponent count](excesso-zero-nov29/sinal-exato/PowersAtOneLowerCut.md) · [Kernel-checked exclusions](excesso-zero-nov29/discriminante/LeanObstructions.md).

## Continuous computational coverage above ten to the twenty-seventh

Two exhaustive algorithms and independent boundary checks extend coverage by 9,003,241,481,202 nonprime endpoints, with no new triangular nonprime prefix. The complete lower-cutoff search through 45.5 trillion contains 21 triangular values, of which 28 alone is a prime prefix. The next prime sum raises the inclusive value bound to 1,001,669,529,049,152,996,526,375,106. [Proof of the finite bound, data, and reproduction](excesso-zero-nov29/cobertura/ThroughTenTo27.md).

## Signed remainders and prime factors at the genuine lower cutoff

Write U for the sum of primes through the nonprime cutoff B. Among triples whose common value differs from a multiple of U by a nontriangular integer of absolute value at most 5,000, 28 is the only solution at any height. Two verifiers agreed on all 599 candidate cutoffs and two exact prime-sum algorithms ruled out the last one. For any signed difference of absolute value at most 1,000, including triangular ones, the same uniqueness holds for B up to exp(500003/2). Independently, 28 is the sole triple at any height when U is at most 60 times a prime power of exponent at most 1,000. [All 599 cutoffs](excesso-zero-nov29/restos-finitos/RestosAteMil.md) · [Triangular classes](excesso-zero-nov29/ramos-vieta/RamosTriangulares.md) · [Prime factors](excesso-zero-nov29/cofatores/CofatoresDaSomaInferior.md) · [Lean descent and general results](excesso-zero-nov29/saltos-vieta/SignedRemainders.md).

## Exact separation of all three sums on a 200-billion-position interval

For every nonprime cutoff between 36.2 trillion (exclusive) and 36.4 trillion (inclusive), every triangular index and every prime prefix, the largest and smallest of the three values differ by at least 2,049. Among the 22 pairs whose triangular and nonprime sums differ by at most 2,048, the exact minimum span is 5,667,866,237,899. A segmented sum of 39,793,725,034 primes and two direct prime-sum algorithms independently check the prime brackets. [Audit and reproduction](excesso-zero-nov29/auditoria-segmentada/Reproducao.md).

## Restrictions linking the genuine sums at the lower and upper prime cutoffs

If the upper prime sum is semiprime at a second triple, the two prime sums at its cutoffs must be coprime. If the lower prime sum divides the upper one, the lower sum needs at least four distinct odd prime factors. A Lean descent for quarter multiples and two numerical verifiers also exclude all 7,894 models from the specified restricted height interval. Other results give residue obstructions at the terminal prime and a signed character formula for the exact count, whose final cancellation remains open. [Shared factors](excesso-zero-nov29/divisores-entre-somas/SharedPrimeFactors.md) · [Quarter multiples](excesso-zero-nov29/ramos-vieta/QuarterMultiples.md) · [Terminal prime](excesso-zero-nov29/primo-final/RazoesModuloPrimo.md) · [Signed criterion](excesso-zero-nov29/duas-somas/CaracteresDeCondutorComposto.md).

## An exact modular sieve for the next 250 million cutoff positions

Three searches agreed on the 242,050,070 nonprime cutoffs in the extension. A Euclidean algorithm identifies which nonprime ranks can reach a triangular number in each block. Two weighted prime-sum algorithms confirm the new upper bracket. [Derivation, exact endpoints and timings](conjectura-nov29/contraexemplo/README.md).

## Bounds at every scale for exact coincidences and growing error intervals

For terminal primes in [X,2X), the count of exact coincidences is at most a constant times X to the power 77/129 times a fixed power of log X. Even when both residuals may reach X to the power 3/5, the count is bounded by X to the power 3/5 times a fixed power of log X. The analytic arguments use Alpöge's verified Riemann hypothesis and have been checked mathematically. This repository does not yet contain a Lean formalization of these analytic deductions. [Exact count](conjectura-nov29/contagem/ExactCountParameters.md) · [Simultaneous near coincidences](conjectura-nov29/desvio-comum/NearTriples.md) · [Comparison of the two actual prime-sum errors](conjectura-nov29/desvio-comum/CortesNaMesmaEscala.md) · [Independent verification of the prime-number input](https://math.mit.edu/~drew/grh/).

## An all-height exclusion for lower cutoff denominators through 35

If t is the triangular index and B is the last nonprime, then 28 is the only triple for which B/gcd(B,2t+1) is at most 35. The explicit prime-sum bounds confine each of the last five possibilities to a finite interval. Two different enumeration methods found no match in any interval. The exact rigidity of small gaps on a fixed rational direction is also checked in Lean. [Denominator restriction and Lean derivation](conjectura-nov29/raio/RayConstraints.md) · [Case 31](conjectura-nov29/raio-31/Raio31.md) · [Cases 32 through 35](conjectura-nov29/raios-32-34/README.md) · [Counting repeated lower hits](conjectura-nov29/raio/ContagemPorRaios.md) · [Which near returns an isolated triple forces](conjectura-nov29/retornos/DenominatorReturns.md).

## How many prime and nonprime terms a second triple would require

Lean proves that prime and nonprime prefix sums with at most as many nonprime terms as prime terms meet exactly at 5 and 28. Adding triangularity leaves 28. A separate order argument and two exact pairs of opposite signs show that every second triple would need more than 5.5288 times as many nonprime terms as prime terms, and more than six times as many if the ratio in lowest terms has denominator at most three. [Classifications and Lean certificate](conjectura-nov29/ranks/BoundedRankRatios.md) · [Monotonicity in the prime and nonprime ranks](conjectura-nov29/ranks/RankMonotonicity.md) · [Exact certificates for ratios 6 and 17/3](conjectura-nov29/ranks-proporcionais/RaiosDeRanks.md).

## Restrictions involving all three numbers of summands

At a triple write t for the triangular rank, i and j for the prime and nonprime ranks, and d = 2t + 1 − 2j. At 28, jd = i². Every possible second triple has 1 < jd/i² < 16/15, so the reduced denominator exceeds 15. If d divides both ranks, a second triple requires a last nonprime summand greater than exp(exp(1024)). A separate certificate excludes 16d = 3i at every height. [Proof of the product inequality](conjectura-nov29/ranks/ThreeRankProduct.md) · [Divisibility family and its verifier](conjectura-nov29/ranks/PrimitiveUnitExcess.md) · [Exact exclusion of 3/16](conjectura-nov29/direcao-3-16/ThreeSixteenths.md) · [Spacing at fixed primitive numerator](conjectura-nov29/ranks/PrimitiveRankGaps.md).

## A gap after removing the common factor of all three ranks

Put d = 2t + 1 − 2j and g = gcd(i,j,d), where t, i and j count the triangular, prime and nonprime terms. At 28, jd − i² vanishes. Every possible second common value must have jd − i² ≥ 513g², i/g ≥ 88 and j/g ≥ 487. The proof covers all heights and all primitive numerators, using exact interval arithmetic and unconditional bounds for the Chebyshev function. [Proof, data and replay](conjectura-nov29/ranks/PrimitiveDeterminant.md) · [Lean algebra](conjectura-nov29/ranks/PrimitiveDeterminant.lean).

## A power saving for repeated primitive ranks and four exact denominator exclusions

At fixed positive primitive numerator k, the number of triples through last nonprime cutoff X is O_k(Y^(39/40) (log Y)^(1/40)), with Y = log log X. Integer differences and a quantitative estimate for exponential expressions exclude additive cubes of four steps in the primitive determinants. Independent summatory calculations also show that 28 is unique when the reduced denominator of (2t+1)/j is at most 33. A separate result realizes prescribed pairs of modular overshoots with the prime cutoff canonical for both masses. [Proof of the counting estimate](conjectura-nov29/ranks/PrimitivePatterns.md) · [Four exact crossings](conjectura-nov29/ranks/LowerRankBrackets.md) · [Modular overshoots](conjectura-nov29/contagem/TwoCanonicalOvershoots.md).

## Half a trillion consecutive positions beyond the previous frontier

Two exact triangularity checks agree on the next 500,000,000,000 positions. Both use libprimesieve and find no triangular nonprime prefix. Direct Deléglise–Rivat and Lagarias–Miller–Odlyzko sums confirm the two ends of the range and the consecutive prime prefix sums used to extend the inclusive bound. The ranks also imply that any second common value must have over 5.52981492 times as many nonprime as prime summands. [Certificate, endpoints and replay](conjectura-nov29/novo-fronte/README.md).

## Unbounded three-to-one uniqueness in the official sums

Lean proves an explicit maximum common value for any prescribed integer upper bound on the ratio of nonprime to prime ranks. At a ratio of at most three, only 28 is triangular. Two independent prime/nonprime scans find the other overlapping sums in this rank range at 5, 71,208 and 74,139. Monotonicity extends the complete pairwise table to ratios through 327155751/76098848. [Formal theorem and derivation](conjectura-nov29/ranks/ThreeToOne.md) · [Independent scans and table](conjectura-nov29/encontros-3-para-1/README.md).

## Why the local rank and congruence tests still allow an isolated equality

For any fixed modulus and finite initial prime segment, one can modify the set of primes in sparse distant intervals and obtain infinitely many isolated triple equalities in the modified sums. The construction preserves exact local membership and counts at the selected cutoffs, restores prefix sums after each pair of intervals, and preserves eventual rank monotonicity. An explicit finite example is checked by sieve. The new equalities use modified sums. [Construction and verification](conjectura-nov29/cortes-controle/TrocasBalanceadasNosCortes.md).

## Four-to-one uniqueness in Lean and gaps around two larger ratios

Lean certifies that 28 is the unique triangular value shared by the two prefix sums at any height when the number of nonprime terms is at most four times the number of prime terms. With no restriction on the ranks, two independent comparisons of the sums exclude closed intervals around 6 and 17/3 as ratios of any prime/nonprime overlap. For every possible second triangular overlap, the deviations |j−6i| and |3j−17i| must exceed 8,521,827 and 27,147,127 respectively. [Lean theorem and replay](conjectura-nov29/quatro-ranks/README.md) · [Exact ratio intervals, search and proof](conjectura-nov29/intervalos-de-razao/RankGaps.md).

## Factors of the prime sums when the remainder is triangular

When the remainder is triangular, a factorization of the two parity subsequences of a recurrence bounds the largest prime dividing the lower prime sum and the two adjusted upper masses. The bound also covers triangular remainders outside the previous small-remainder cases. Separately, an exact correction for products of three primes distinguishes the genuine prime sums from the balanced auxiliary examples, including when all inserted composites have Möbius and Liouville value −1. [Factor bounds](conjectura-nov29/fator-entre-cortes/FatoresEntreCortes.md) · [Larger triangular remainders](conjectura-nov29/fator-entre-cortes/RestosTriangularesMaiores.md) · [Cubic sieve and exact checks](conjectura-nov29/crivo-duplo-real/CrivoCubico.md).

## The least triangular number in the residue class of a semiprime lower sum

At any triangular nonprime prefix with a semiprime lower prime sum U, the common triangular value is the least triangular number in its residue class modulo U. At any possible new triple of this type the first four triangular indices in the class are known exactly. Lean checks the semiprime obstruction and the four-class congruence. A separate factorization algorithm examines every smaller triangular representative at all 20 nontrivial genuine lower coincidences in the continuous search. [Theorem, four classes and verification](conjectura-nov29/resto-minimo/LeastTriangle.md).

## Genuine prime sums, their four triangular classes and the neighboring prefixes

Lean derives the gap geometry at every height and classifies all triangular indices modulo the actual semiprime lower sum. It also rules out a return to that class at a smaller triangular prime sum. A separate argument orders the four ratios of genuine neighboring prime sums and bounds their reduced denominators. [Fully formal semiprime theorem](conjectura-nov29/modulo-primo-real/GenuineSemiprime.md) · [Neighboring sums, prime powers and controls](conjectura-nov29/ligacao-dos-prefixos/AdjacentPrefixRatios.md).

## All thirteen positive two-way coincidences through rank ratio 5.1

Two exact comparison methods evaluated 99,549,396,794 consecutive new prime prefixes after the earlier Go baseline. They recover the thirteen positive catalog terms through the sum 134,404,278,972,973,663,188,258. Only 28 is triangular. Normalized-sum monotonicity extends the same classification to all heights with a nonprime-to-prime rank ratio at most 508175602622/99625495641. [Proof, search certificate and reproduction](conjectura-nov29/intersecoes-distantes/README.md).

## Counting prime cutoffs in a dyadic band under the Riemann hypothesis

The research argument gives N(X) = O(X^(51/86) (log X)^C) under the Riemann hypothesis, for upper prime cutoffs in [X,2X). The estimate in terms of the common value up to V has exponent 51/172. The proof uses Huang's rational-point estimate and low zeros in the curve approximation. Exact fraction arithmetic checks the seventeen competing exponents. This upper bound allows further isolated coincidences. [Conditional argument and assumptions](conjectura-nov29/estimativa-da-cauda/ExactCount51Over86.md).

## An intrinsic square divisor of the actual sums and a formal catalog test

At any triangular nonprime prefix, the gcd of the lower prime sum with the squared center of either endpoint equals the square of the gcd of the gap factors. A nonsquare gcd rules out a triple, including at two of the thirteen observed two-way coincidences. Any odd divisor of the target discriminant larger than the upper prime decides exact equality at that crossing. Lean verifies both statements and proves that 28 is the only triangular member of the thirteen-value list. A separate analysis gives all index classes when the lower sum is an odd prime power. [Gcd, crossing and reproducible counts](conjectura-nov29/potencia-no-modulo/IntrinsicDivisor.md) · [Odd prime powers](conjectura-nov29/potencia-no-modulo/RaizesNaPotencia.md) · [Kernel-checked catalog theorem](conjectura-nov29/intersecoes-distantes/CatalogSquares.lean).

## Continuous uniqueness through 1,068,851,086,532,698,091,274,682,175

The rank and prime-gap searches both found zero triangular nonprime sums in the next trillion cutoff positions, covering 968,224,223,588 nonprimes. A separately rebuilt pair of scanners reproduced the result with different segment boundaries. Prime-sum and prime-count cross-checks at both ends give the new inclusive common-value bound and imply j/i > 5.53179642 for a prospective second triple. [Endpoint values, certificate and reproduction](conjectura-nov29/fronte-47/README.md).

## Only 5 and 28 through rank ratio six with reduced denominator at most ten

A complete check of 31 rational directions and the earlier 13-value catalog shows that only 5 and 28 can occur at these ranks, at any height. Only 28 is triangular. The certificate supplies 29 new adjacent sign brackets. Lean verifies the finite list, a monotonicity implication and a sharper effective height bound for every whole-number rank ceiling at unrestricted denominators. A separate unconditional inversion formula relates the actual rank ratio to the terminal prime and yields a quantitative spacing bound for two nearby meetings. [The classification and finite verification](conjectura-nov29/razao-e-altura/SmallRankRatios.md) · [Asymptotic location and denominator separation](conjectura-nov29/razao-e-altura/InverseRank.md).

## Neighboring prime sums and the spacing of possible triples

A factor test at genuine neighboring prime sums rejects three primitive lower cutoffs in the verified catalog, using only local prime increments and divisibility at neighboring prefixes. Lean proves the exact divisibility obstruction. Separately, two triples a fixed positive increment apart in triangular index minus nonprime rank have possible starting primes confined to O(log log X) short windows, with constants depending on that increment. Two rational interval partitions exclude unit-increment pairs throughout the specified cutoff range. A separate count under the explicit zero-free half-plane Re(s)>7/8 has exponent 149/228. [Neighbor test and genuine witnesses](conjectura-nov29/alvo-primitivo/NeighborFactors.md) · [Pair spacing and exact finite exclusion](conjectura-nov29/intervalos-entre-triplas/RepeatedShortPairs.md) · [Conditional counting estimate](conjectura-nov29/alvo-primitivo/ConditionalCount.md).

## Single-neighbor witnesses for missed triangular targets

Each of the 19 missed triangular targets in the lower catalog has a prime-modulus obstruction at a neighboring prime prefix. Seventeen occur at rank distance one, and the other distances are 28 and 52. Arbitrarily late witnesses exist for every missed triangular target, and the note bounds the number that can evade all prime-modulus tests. An independently checked example requires 997772 neighbors when the lower equality is absent. [Catalog and exact witnesses](conjectura-nov29/testemunhas-de-um-prefixo/README.md) · [General theorem and long-distance control](conjectura-nov29/testemunhas-de-um-prefixo/CompleteWitnesses.md).

## Uniqueness through 1,076,827,307,225,469,958,184,320,139

Two exact scans agree that none of the 30,111,015,122 new prime prefixes is triangular. One uses a continued-fraction approximation to restrict positions within each block. Separate prime-sum and prime-count evaluations verify the endpoints. A second triple would require a nonprime-to-prime rank ratio greater than 5.53211548. [Proof, computational certificate and replay](conjectura-nov29/cruzamentos-triangulares-primos/README.md).

## Divisibility and a quadratic test using the genuine lower cutoff

All 19 missed lower targets in the catalog admit a prime-modulus certificate at an immediate neighbor of the upper crossing. The cases formerly requiring 28 and 52 steps use the lower prime sum transported to a divisor of the full triangular sum at the nonprime cutoff. The note also bounds the number of triangular indices that can evade all prime-modulus tests from five families. A separate square test on the product of the two cutoff totals removes 11 of 12 nontriangular prime/nonprime overlaps. Counting formal errors with the actual increments fixed quantifies the absolute prime-sum information still needed. [Immediate witnesses and general estimates](conjectura-nov29/duas-fatoracoes-reais/ResiduosDosDoisCortes.md) · [Square test](conjectura-nov29/acoplamento-dos-extremos/DefeitoQuadratico.md) · [Compatible errors in growing neighborhoods](conjectura-nov29/erros-nos-vizinhos/README.md).

## Prime factors of at least 101 in both triangular totals of a second triple

There are exactly seven positive triangular/nonprime equalities where the common value or the full triangular sum at the nonprime cutoff has no prime factor above 97. Only 28 is a prime prefix. The corrected Luca–Najman enumeration gives 13,374 candidate indices for either role. All 106 large endpoint brackets were checked by direct prime summation, with an additional check between the two previous frontiers. Lean verifies proper divisors and bracket arithmetic, and connects each large row to the original sets given its genuine prime mass. [The seven values, proof, certificates and reproduction](conjectura-nov29/fatores-ate-97/README.md).

## The two square classes of 28 and congruences at the actual first crossings

When the nonprime cutoff has triangular mass five times a square and the common value is seven times a square, 28 is the sole lower coincidence through cutoff B ≤ 10^(10^1000). Two independently implemented continued-fraction calculations reproduce the same certificate. For every fixed pair of squarefree parts, the number of possible lower coincidences through X is O(1 + log log log X), with an absolute constant. [Finite certificate](conjectura-nov29/familias-globais-novas/ParCincoSete.md) · [Uniform four-point argument](conjectura-nov29/familias-globais-novas/DuasClassesQuadradas.md) · [Independent replay and Lean lemmas](conjectura-nov29/filtro-global-primos/FiveSevenAudit.md) · [Exponential index families with arbitrary prefactors](conjectura-nov29/filtro-global-primos/TwoExponentialCutoffs.md). At genuine first crossings, any fixed lower residue can coexist with any upper residue modulo a power of two or three times a power of two. Both errors can be strictly positive and occupy a vanishing fraction of their actual jumps. [Short-interval construction](conjectura-nov29/lacunas-congruentes/README.md) · [Positive density for a complementary range of moduli](conjectura-nov29/corridas-canonicas/CanonicalResiduePairs.md).

## A finite classification for every pair of squarefree parts at most 97

Through the nonprime cutoff B ≤ 10^(10^100), the only triangular nonprime prefixes with the squarefree parts of both T(B) and the target at most 97 are 1 and 28. Only 28 is a prime prefix. Two prime-summation algorithms cover 326 initial cutoffs. Two continued-fraction implementations screen 3,540 ordered class pairs above that range and agree on the 17 possible endpoints; Axler's inequalities exclude all 17. Lean checks the dependence of each exclusion on those inequalities. At arbitrary height above 36 trillion, any later triangular nonprime prefix with the same ordered pair of squarefree parts must have cutoff greater than the eighth power of the first. [Proof, computational certificates and scope of the Lean results](conjectura-nov29/inventario-classes/README.md).

## Ratios and common factors of the two actual prefix sums

Write Y for a triangular nonprime prefix at cutoff B and U for the prime sum through B, with U positive. At distinct lower hits the ratios (Y+θ)/U never repeat for any fixed |θ| ≤ 1 other than the exceptional shift 1/8. Up to B = 10^100 only the targets 28, 435 and 10,296 are within one unit of rU for some reduced rational r of denominator at most 128. Only 28 is a prime prefix. Two independent enumerations agree on the 735 possible large models, all excluded by explicit bounds on the actual prime sum. At arbitrary height a given rational of denominator at most 256 admits at most one lower hit in its unit strip. [Proof, finite certificate and Lean lemmas](conjectura-nov29/razoes-das-massas/README.md).

There is also an all-height classification when the squarefree part of T(B)Y is at most 97 and at least one square root of the square part of the reduced ratio T(B)/Y is at most 100. The only triple in this family is 28. Two programs agree on 37,975 ratios and 7,683,007 convergents. [Reduced-factor certificate](conjectura-nov29/distancia-produtos/README.md). Large common prime powers of U and Y are restricted to explicit windows; in particular, a sufficiently large shared prime in the squarefree parts forces coprime Pell exponents. A common odd exponent divisor instead forces upper bounds on every prime factor of the actual masses. [Common-divisor windows](conjectura-nov29/partilha-grande/CommonDivisorWindows.md) · [Shared squarefree factors](conjectura-nov29/partilha-grande/SharedSquarefreeParts.md) · [Common exponent and Lean identities](conjectura-nov29/ataque-dos-prefixos/ExpoentesComuns.md).

## Which neighboring prime sums can share the target's square product

For an actual triangular nonprime target Y and lower prime sum U, the integers S with (8S+1)(8(S+U)+1) square are enumerated exactly by the odd divisors of U² congruent to one modulo eight. If U is semiprime, Y is the only such integer throughout [Y/4,4Y], at all heights. For every large lower hit there is an explicit two-sided isolating window of radius 1.5(log B)², with a larger window for specified endpoint factorizations. The divisor catalog isolates all 20 known positive-U targets across the closed span of the actual predecessor and successor of the first crossing. [Theorem and catalog](conjectura-nov29/classes-nos-vizinhos/IsolatingTheTarget.md).

At any triple, three consecutive prime sums containing it cannot all have square products if the gap between the last two primes is at most 1,600. Two independent enumerations, including certified PARI/GP norm orbits, agree on all 1,037 models covering the three placements of the triple. Two models lie below the cutoff and the genuine upper prime sum excludes the other 1,035. [Prime gap, Pell reduction and exclusions](conjectura-nov29/classes-nos-vizinhos/README.md).

A separate determinant uses only the two outer prime-prefix residues, their ranks and the distance between their endpoint primes. With squarefree moduli at most 115 it excludes all 19 known lower targets above 28. There are also effective rank constraints and a simultaneous congruence test for blocks of actual primes, including a two-modulus implication for the prefix two ranks before a triangular hit. [Two outside residues](conjectura-nov29/residuos-soma-superior/DeterminantesDosPrefixos.md) · [Distribution in prime blocks](conjectura-nov29/residuos-soma-superior/DistribuicaoEmBlocos.md) · [Rank constraints](conjectura-nov29/crivo-do-posto-superior/README.md) · [Terminal prime and preceding blocks](conjectura-nov29/extremo-primo-novo/BlockResidues.md).

## The common factor of the three centered indices

Write G for the gcd of 2t+1, 2B+1 and 2p+1 at a triple. At 28 the normalized upper complement C(p)/G² equals 38. Every second triple must have C(p)/G² greater than 50,000,000. Dual prime-sum bounds reduce 25,800 lower direction pairs to four cases. Exact prime summation excludes all 2,452,715 odd scales remaining among them. When the upper two factors have a common factor g with C(p)/g² at most 1,000, its quotient by gcd(g,B−t) must be at least 6,359. [Proof and certificates](conjectura-nov29/escala-do-complemento/README.md).

At a triangular nonprime target above 1, test each of the two immediate neighboring prime sums against its value predicted by the local prime step. Both products of corresponding discriminants are squares exactly when the target itself is a prime sum. For the 19 archived misses, odd primes at most 29 witness every failure in the two adjacent sums and the two tested coordinates. [Neighbor criterion](conjectura-nov29/caracteres-nos-prefixos/CaracteresNosVizinhos.md).

An unconditional determinant bound limits the number of square products in an entire large upper crossing to less than log B + 2. There are also explicit restrictions on pairs of lower hits in one prime gap and on the area under the prime-counting function at an actual triple. [Square products in the crossing](conjectura-nov29/divisores-no-salto/DivisoresDoProduto.md) · [Two lower hits](conjectura-nov29/divisores-no-salto/DoisCortesNaLacuna.md) · [Prime-gap area](conjectura-nov29/area-dos-dois-cortes/README.md).

## Two odd prime factors and simultaneous approximation of the cutoffs

At every positive triple, the product P(B)C(p)/G⁴ after removing the common scale has at least two distinct odd prime factors, of arbitrary size and exponent. At 28 they are 17 and 19. A separate application of the subspace theorem bounds the part outside any fixed finite set of primes along hypothetical triples of unbounded height. The bounds on the largest prime in the upper complement are effective when the primitive lower gap grows at most polynomially in the ratio of its factors. [Two odd primes](conjectura-nov29/suporte-dos-cortes/TwoOddPrimes.md) · [Fixed prime support](conjectura-nov29/suporte-dos-cortes/FixedPrimeSupport.md) · [Independent mixed-factor checks](conjectura-nov29/suporte-dos-cortes/um-diadico/MistoEDiadico.md) · [Additional factor cases](conjectura-nov29/suporte-dos-cortes/excecoes/README.md).

At a second triple, the two centered lower cutoffs cannot both approximate grid points with the same denominator at most 8,000 within one hundred-millionth of B−t. Two direction enumerations leave the same six windows. Scans by prime gaps and rank blocks cover every nonprime cutoff in their combined 8,293,719,240 positions. As a consequence, a prime power dividing both doubled prime sums cannot have a multiple with multiplier at most 8,000 within 35,000 of the upper prime p. [Derivation, Lean divisibility lemma and certificates](conjectura-nov29/grades-dos-tres-indices/README.md).

A weighted quadratic form in prime-counting areas gives odd-valuation witnesses at the canonical prime rank or an immediate neighbor for all 19 archived positive misses. A separate analytic research argument studies the distribution of the normalized residue of a prime sum modulo its last prime. Its discrepancy estimate allows isolated coincidences. [Rank and area](conjectura-nov29/restricoes-da-contagem/README.md) · [Terminal residues](conjectura-nov29/carater-no-primo-terminal/DistribuicaoDoRestoTerminal.md) · [Neighbor products under a support restriction](conjectura-nov29/suporte-dos-cortes/UmPrimoImparNaSomaInferior.md).

## Three distinct prime factors at every triple

For every positive triple, the product Q=P(B)C(p)/G⁴ has at least three distinct prime divisors, including at least two odd primes. At 28 the factors are 2, 17 and 19. The remaining odd products with only two prime bases would have primitive lower gap 1 or 2. Exact sieves, a two-logarithm separation and continued fractions exclude these cases at every height. The result leaves possible triples whose products have more prime factors, as well as those with three. [Proof and coverage of all cases](conjectura-nov29/suporte-dos-cortes/ThreePrimeFactors.md).

## Growth after removing the two largest prime powers

For any hypothetical sequence of coincidences at increasing heights, remove the two largest full prime powers from the primitive product Q at each coincidence. The remaining cofactor tends to infinity, with an effective lower bound in terms of the ratio of the two lower factors. When the centered indices have gcd one, a stronger bound follows directly from the prime sum estimates. [Proof and quantitative bounds](conjectura-nov29/suporte-dos-cortes/MovingPrimeFactors.md).

## Continuous upper scan beyond 267 trillion

28 is the unique common value through 1,092,867,394,239,123,834,007,000,235 inclusive. Two exact scans compared 60,211,948,344 additional prime prefixes with triangular numbers. An independent final segment reproduced the terminal sum. In the first twenty million positions, counts and prime sums at seven endpoints suffice to rule out every candidate. [New continuous bound](conjectura-nov29/cruzamentos-triangulares-primos/Range267.md) · [Endpoint method](conjectura-nov29/blocos-por-cordas/CertificadosDeCordas.md).

## Prime-rank denominators at every integer deficit level

At each positive integer deficit level, the real prime rank has algebraic denominator equal to its terminal prime unless it is an integer and all three prefixes coincide. The modular sieve on these levels has summable reciprocal-prime weights. Among 20,876,867 levels through lower cutoff 800 million, two pass modulo the terminal prime. The irrational level at cutoff 267 fails the second power. Separate results restrict distances between possible triples of any separation and explain an obstruction to descent based on rationally shortened prefixes. [Denominator theorem, enumeration and catalog audit](conjectura-nov29/niveis-do-deficit/IntegerLevels.md) · [Spacing for unrestricted pairs](conjectura-nov29/distancia-entre-prefixos/ExcessoPrimitivo.md) · [Contraction of the two genuine prefixes](conjectura-nov29/acoplamento-dos-primos/QuocientesNasDuasEscalas.md).

## Small reduced denominators and the two endpoint errors

At the actual prime and nonprime endpoints the reduced denominator of their mass difference divided by the lower cutoff exceeds every fixed power below one quarter of the prime at almost all integer deficit levels. A false survivor of the prime norm also has an explicit lower bound on every nonzero vector in its congruence lattice. Exact first-power criteria use the two endpoint errors and discard the earlier false survivor. The bounded computations and the density estimates allow the possibility of a further isolated triple. [Denominators at the original endpoints](conjectura-nov29/niveis-do-deficit/denominadores/Rarity.md) · [Lattice bound and controls](conjectura-nov29/niveis-do-deficit/denominadores/DenominatorGap.md) · [Adjacent primes and genuine errors](conjectura-nov29/niveis-do-deficit/primos-adjacentes/ResiduosDosPrimosAdjacentes.md) · [Divisibility at both cutoffs](conjectura-nov29/niveis-do-deficit/zero/ZeroNasDuasEscalas.md) · [Integer offsets and growing heights](conjectura-nov29/deslocamentos-inteiros/HorizonteDosDeslocamentos.md).

## Continuous search beyond 1.1 times 10^27 and constraints on rank differences

The continuous search covered a further 30,287,648,869 prime sums. For any second coincidence with terminal nonprime at most exp(10,000), the triangular-minus-nonprime rank difference divided by the gcd of the three ranks is at least four. This also holds for rank increments measured from 28. Simultaneous exponential approximation gives a sublinear counting bound for coincidences with bounded primitive rank difference. A separate interval near prime cutoff 10^15 excludes all coincidences across ten million integer positions. [Continuous search](conjectura-nov29/cruzamentos-triangulares-primos/Range2684.md) · [Effective rank exclusion](conjectura-nov29/direcoes-do-encontro/LogarithmicBands.md) · [Counting bound](conjectura-nov29/direcoes-do-encontro/ExponentLabels.md) · [Separate finite interval](conjectura-nov29/direcoes-do-encontro/FiniteDirections.md) · [A prime at twice the rank difference](conjectura-nov29/intervalo-complementar/PrimoDePostoDobrado.md) · [Factors at paired ranks](conjectura-nov29/fatores-do-triangular/ResiduosEmPostosPareados.md) · [Nearby approximate coincidences](conjectura-nov29/transporte-local/PacotesDeDuasTolerancias.md).

## A rank defect above 4096 at every possible second coincidence

Let K, W and J be the three rank increments from 28 or from the empty prefixes and let g be their gcd. At every possible second coincidence, the integer (2J(W−J)−K²)/g² is at least 4097. The ten smallest values of (W−J)/g are excluded throughout the range of terminal nonprimes B up to exp(exp(1024)), with a further extension for the unit value. Determinants from the two starts also force at least one of the two normalized differences above 178,000 at every second coincidence. The unbounded conjecture remains open. [Universal defect inequality](conjectura-nov29/direcoes-do-encontro/SmallDefects.md) · [Doubly exponential cutoff](conjectura-nov29/direcoes-do-encontro/DoublyExponential.md) · [The two starts together](conjectura-nov29/direcoes-do-encontro/BothAnchors.md) · [Independent moment checks](conjectura-nov29/raios-dos-postos/SmallDefectMoment.md) · [Direct lower anchors](conjectura-nov29/ancoras-do-defeito/AncoraInferiorPorDirecao.md) · [Dilation of the three ranks](conjectura-nov29/dilatacao-dos-postos/CisalhamentoDosPostos.md) · [Prime factors under valuation restrictions](conjectura-nov29/valoracoes-do-encontro/PartesImparesDoComplemento.md) · [Square classes at neighboring rank defects](conjectura-nov29/classes-do-defeito/ClassesDosDefeitos.md).

## A pointwise divisor criterion for the unrestricted conjecture

For a genuine triangular nonprime sum Y, the integer function A(m)=P(m−1)+m is strictly increasing. A skipped value rules out a prime prefix. When A(m)=Y, the original problem reduces to showing that the sole candidate m has a prime divisor q with q²≤m, apart from the known value 28. The equivalence with the official conjecture is checked in Lean. On the unverified tail, the divisor would occur below B−t. Removing a test prime from the lower sieve gives an exact congruence detecting that divisor. No proof currently guarantees such a divisor for all remaining candidates. [Terminal candidate and examples](conjectura-nov29/candidato-terminal/CandidatoTerminal.md) · [Formal equivalence](conjectura-nov29/candidato-terminal/TerminalCandidate.lean) · [Sieve congruence](conjectura-nov29/candidato-terminal/DivisorOmitido.lean) · [Reflected prime sums](conjectura-nov29/reflexao-dos-primos/CaudaRefletida.md) · [Descent by prefix inverses](conjectura-nov29/reflexao-dos-primos/DescidaPorInversas.md).

## Reduced cofactors at the two prime neighbors of a putative triple

At either immediate neighbor whose discriminant product is square, a prime power in the reduced mass U/(Dg²) must equal 31. The two neighbors cannot both have that configuration. The exceptional value forces a narrow interval for log B and excludes large families of factorizations of D and g. A separate divisor criterion applies with unequal squarefree parts and proves a jump across the lower target. These are pointwise restrictions. A proof that every later target is skipped or has a composite candidate is still missing. [Cofactor classification](conjectura-nov30/norma-do-candidato/CofatorDaNorma.md) · [Two-neighbor theorem](conjectura-nov30/norma-do-candidato/DoisVizinhos.md) · [Exceptional interval and rational certificate](conjectura-nov30/norma-excepcional/NormaExcepcional31.md) · [Further restrictions on the common divisor](conjectura-nov30/norma-excepcional/SuporteDoDivisorComum.md) · [Divisors forcing a skipped target](conjectura-nov30/divisores-nos-centros/DoisDivisoresNaTravessia.md) · [Congruences on the lower prime mass](conjectura-nov30/peneira-do-candidato/ModulosAdjacentesDaMassaInferior.md).

## No prime power can be the reduced cofactor of a square neighbor

For either immediate neighbor S of any putative second coincidence, suppose (8S+1)(8(S+U)+1) is square. Then U/(gcd(8S+1,U) gcd(2t+1,2B+1)²) must have at least two distinct prime divisors. The only remaining prime power was 31. Explicit prime-sum estimates bound its height, and complementary exact determinant enumerations exclude it at both signs. The Lean corollary checks how this exclusion implies the two-divisor conclusion. The analytic and finite certificates run outside Lean. For neighbors with different squarefree parts there is a separate quartic reciprocity and narrow-class test. The original conjecture is still open. [Theorem and complete classification](conjectura-nov30/exclusao-31/ExclusaoIntegral.md) · [Integrated replay](conjectura-nov30/exclusao-31/replay.py) · [Independent constraints for distinct squarefree parts](conjectura-nov30/quarticos-do-predecessor/ReciprocidadeEClasses.md).

## Cubic splitting obstructions and a two-weight equivalence at every remaining height

A true triple forces 2 and the adjacent step prime to split the same way in every cubic field of the corresponding fundamental discriminant. The family of cubic tests precisely detects equality up to sign of their ideal classes modulo 3. Explicit cubic polynomials rule out two genuine pair coincidences after both quadratic norm equations are soluble at every place. At a third false crossing, both successor norms have integral solutions, so coefficients or further prefix information matter. Independently, two positive definite forms made from consecutive prime prefixes are both integrally soluble in odd coordinates exactly at a triple throughout the unverified range. The algebraic equivalence is checked in Lean under explicit size hypotheses. The analytic estimates and number-field arguments are independent mathematical proofs. No full proof of uniqueness is known. [Cubic criterion and examples](conjectura-nov30/classe-biquadratica/CriterioCubico.md) · [Two-weight theorem](conjectura-nov30/formas-dos-dois-saltos/DoisPesos.md) · [Lean](conjectura-nov30/formas-dos-dois-saltos/TwoWeights.lean) · [Local tests and two-prime data](conjectura-nov30/formas-dos-dois-saltos/PesosEPrimosLocais.md) · [Uniform finite window](conjectura-nov30/formas-dos-dois-saltos/JanelaDePesos.md) · [Density for a fixed candidate](conjectura-nov30/formas-dos-dois-saltos/DensidadeDosPesos.md) · [Narrow classes and a separate elementary obstruction](conjectura-nov30/classe-biquadratica/NormaElementar.md) · [Shared divisors of the two complementary sums](conjectura-nov30/partilha-dos-complementos/ValuacoesNosDoisComplementos.md).

## Simultaneous prescribed norm coefficients and spacing at genuine prime prefix sums

At a nonsquare central coordinate a positive density of auxiliary primes simultaneously admit both exact local norm coefficients and exclude both coefficients from all global norm generators. The constant is uniform over eligible cutoffs. At the genuine upper pair 133386, Lean checks the finite-field obstruction and the five exact generator reductions at 146983. At every one of the 19 archived false lower pairs, the same-prime cubic construction applies to all four neighboring norm equations by a precise four-squareclass criterion. For a genuine prime/nonprime diagonal the prime-prefix reflections admit at most one additional representation within a power-sized window of prime ranks. Swapped neighboring squareclasses also force negative Pell solvability for specified prime supports. The remaining possibility of an isolated triple above the finite verification range is open. [Two coefficients](conjectura-nov30/cubos-nos-coeficientes/CoeficienteNosDoisVizinhos.md) · [Four-field criterion](conjectura-nov30/cubos-nos-coeficientes/QuatroCampos.md) · [Lean](conjectura-nov30/cubos-nos-coeficientes/CubicResidues.lean) · [Integral orbits and signs](conjectura-nov30/ordens-dos-vizinhos/OrbitasDosCoeficientes.md) · [Triangular shifts at distinct ranks](conjectura-nov30/diagonal-das-somas/PassosEmPostosDistintos.md) · [Explicit reflection window](conjectura-nov30/diagonal-das-somas/PostosDosPrefixosRefletidos.md) · [Power-sized window and rational exclusion](conjectura-nov30/diagonal-das-somas/RaioDePotencia.md) · [Vertical fields](conjectura-nov30/unidades-dos-vizinhos/UnidadesDosVizinhos.md) · [Negative Pell obstruction](conjectura-nov30/unidades-dos-vizinhos/CamposTrocados.md).

## A required split prime factor at a single putative triple

For swapped neighboring squareclasses without a negative Pell unit, the sum of the two consecutive primes must have an odd split factor whose ideal has even order in the ordinary class group. A bounded narrow-class identity is necessary and sufficient for the associated negative norm and keeps track of the exponents of the split prime factors. For the two classes 97 and 1553 the exact smallest odd negative-norm denominator is 79. The swapped configuration is impossible at every remaining height whenever the prime-step sum is supported on 2, 3, 53 and 1459, even though both 53 and 1459 split. A pair of actual consecutive primes above the finite verification range realizes that support. The general conjecture remains open. [Proof and exact examples](conjectura-nov30/unidades-dos-vizinhos/ClasseDoDenominadorNegativo.md) · [Integer verifier](conjectura-nov30/unidades-dos-vizinhos/check_negative_denominator.py).

## A gap in the prime-block remainders measured from 28

Write M for the candidate value minus 28 and A for the sum of primes through the nonprime cutoff minus 17. For any further triple in any height range, the only possible integer remainders M − kA between −481 and 481 are 0 and 108. The proof includes a Lean-checked Vieta descent and an exact finite transition. For the wider condition |M − kA| ≤ k a third branch is possible. On each branch an associated translated prime sum has at least four distinct prime factors. A determinant bound controls the number of lower coincidences with small remainders. The unrestricted conjecture remains open. [Remainder theorem and limits](conjectura-nov30/restos-desde-28/JanelaDesde28.md) · [Lean descent](conjectura-nov30/restos-desde-28/CenteredWindow.lean) · [Counting theorem](conjectura-nov30/restos-desde-28/ContagemPorDeterminantes.md) · [Mixed norm tests](conjectura-nov30/campos-distintos/NormasMistas.md) · [Short nonprime suffix](conjectura-nov30/balanca-dos-dois-cortes/SufixoDaBalanca.md).

## A global norm obstruction for a large remainder of genuine prime sums

The genuine overlap P(482593) = C(142511) = 9260197734 gives a prime normalized remainder of 727163149. Its auxiliary norm equation has primitive solutions modulo every integer, but an integral solution would give norm 31, which is impossible. Lean verifies both nonrepresentability claims. At any outstanding triple the same fixed positive remainder must avoid all inert prime divisors outside the discriminant. Its possible positive integer values up to x number O(x/sqrt(log x)); its possible prime values belong to a set of prime density 1/16. The actual ratio of the two coordinates strengthens the bounds to O(x/log x) integer values and O(x/log² x) prime values. These are counts of remainder values, with no assumption on their size. [Counting the actual remainders](conjectura-nov30/restos-desde-28/QuantosRestosGrandes.md). For every positive remainder, one continued-fraction convergent per modular root decides whether that root yields a primitive norm. On a separate genuine diagonal, two roots yield such norms and the exact cutoff misses both unit orbits. The general conjecture remains open. [Class obstruction and density](conjectura-nov30/restos-desde-28/ClasseDoRestoGrande.md) · [Lean certificate](conjectura-nov30/restos-desde-28/NormGap.lean) · [One convergent per root](conjectura-nov30/restos-desde-28/UmConvergentePorRaiz.md) · [Normalized remainder band](conjectura-nov30/restos-desde-28/LacunaAposDivisao.md) · [Prime-mass comparisons at both cutoffs](conjectura-nov30/tres-prefixos-reais/ComparacaoPorDilatacao.md).

## A single prime distinguishes 28 in the thirteen documented common prefix sums

At each of the other twelve documented overlaps the discriminant 8Y+1 is a quadratic nonresidue modulo 103307. Lean verifies that 28 is the only triangular value on this list. A general integer argument places a single-prime obstruction in the interval (B,4B] whenever that discriminant is nonsquare. For all but O(H^ε) squarefree parts on a dyadic scale H, the witnesses can be actual prime summands in (B,2B]. This counts exceptional squarefree parts and does not exclude a square on another genuine overlap. [Thirteen-value Lean certificate](conjectura-nov30/duas-alturas-primas/TrezeValores.lean) · [Integer witnesses and exact examples](conjectura-nov30/duas-alturas-primas/UmaObstrucaoNoIntervalo.md) · [Prime witnesses and the quadratic large sieve](conjectura-nov30/duas-alturas-primas/TestemunhasPrimasEmAlturaGrande.md). Two equivalent tests in the open range use compatible Gaussian representations at the terminal prime and a divisor of p⁴+4X² in a prescribed interval and residue class. On one genuine overlap the separate norm equations have integral solutions and the joint equations have local solutions everywhere, yet the global pair is impossible. The unrestricted conjecture remains open. [Two-square representations](conjectura-nov30/duas-alturas-primas/NormasNoPrimoTerminal.md) · [Quartic divisor](conjectura-nov30/duas-alturas-primas/DivisorDoPolinomioTerminal.md) · [Prime factors of the two complements](conjectura-nov30/duas-alturas-primas/DivisoresDosDoisComplementos.md) · [Ordered partial sums in both balances](conjectura-nov30/transportes-com-28/TransportesOrdenados.md).

## An elliptic curve of generic rank one at exactly the triangular prime hits

At a triangular sum of nonprimes, the first prime prefix that reaches or exceeds it determines an elliptic curve over Q(s). Its rank is one exactly when the prime sum hits the target. An exact hit gives an explicit point of infinite order on every smooth specialization indexed by a distinct prime prefix. For each of the 19 documented lower meetings above 28, a genuine prime prefix gives a rank-zero specialization. The twelve documented prime/nonprime coincidences other than 28 also admit such certificates. [Rank theorem and examples](conjectura-nov30/familia-no-salto/PostoNoSaltoPrimo.md) · [Lean arithmetic certificate](conjectura-nov30/familia-no-salto/CertificadoDaFibra.lean) · [PARI verifier](conjectura-nov30/familia-no-salto/conferir_fibras.py). A marked two-cover gives a local test using genuine prime prefixes for every false target. For the 19 documented positive overshoots, one of the earlier primes 2, 3, 5 supplies a Jacobi witness. For a fixed auxiliary nonresidue prime, a positive proportion of earlier prefixes qualify at sufficiently large heights. [Proof and finite certificates](conjectura-nov30/familia-no-salto/CoberturaPorPrefixos.md). A separate necessary condition on a congruent-number area gives rank obstructions at four genuine coincidences and excludes a class of factorizations at any height. [Monsky matrices](conjectura-nov30/familia-no-salto/MatrizDaArea.md). The two endpoint errors and both nonprime distances are evaluated for every triangular value in the 19 prime jumps. [Separation of nearby targets](conjectura-nov30/dois-erros-terminais/DistanciasNoSaltoGenuino.md). A uniform exclusion of all subsequent exact prime hits remains open.

## Three quadratic norms, the squareclass of 28, and a longer continuous range

A common prime and nonprime sum S with lower prime sum U gives three explicit tests on 8S+1 at offsets −8U, 16U and 72U. If S is triangular, each value is a signed norm from Q(√2). Lean verifies the resulting obstruction on all eleven larger documented prime/nonprime overlaps. An infinite family of squarefree products is globally impossible despite local solubility everywhere. Each fixed product admits only finitely many heights. In the squareclass of 28, the three factors have forced squareclasses 89, 497, 161. An exhaustive lattice enumeration proves that a new solution in this class would have reduced larger center exceeding one billion. [Norm restrictions and global exclusion](conjectura-nov30/cinco-termos-reais/CincoTermos.md) · [Finiteness at fixed squareclass](conjectura-nov30/cinco-termos-reais/AlturasPorClasse.md) · [Exact search in the class of 28](conjectura-nov30/cinco-termos-reais/ClasseDe28.md) · [Lean proof](conjectura-nov30/cinco-termos-reais/NormasDosTresTermos.lean). At B=14,793,444 an explicit Cassels pairing obstructs a locally soluble marked class even though the pure 2-Selmer group has dimension five. A separate short-interval argument forces growth in the common denominator of two prime-block ratios and the outer sum ratio. [Pairing at both true cutoffs](conjectura-nov30/duas-descidas-reais/CasselsNosDoisCortes.md) · [Three ratios](conjectura-nov30/intervalo-interno-real/RazoesDoBlocoReal.md). Three full scans of the next 481,556,370 prime prefixes extend the computational uniqueness bound to 1,105,963,344,545,315,656,952,103,902 inclusive. [Continuous certificate](conjectura-nov30/fronteira-328/FronteiraContinua.md).

## All-height classification in the squareclass of 28

For squareclass 145337 the primitive equations force the ratio of the two odd centers to be 19/15. A descent over Q(√2) places all candidates on a genus-one curve of rank one. Reduction at the two primes over 17 leaves four residue disks containing the four known points, and the 17-adic derivative excludes every other rational parameter. Bounding the actual prime sum on the surviving direction leaves the single common value 28. The earlier finite search in this squareclass now has an unconditional all-height proof. [Proof and calculations](conjectura-nov30/descida-da-classe-28/ChabautyDaClasseDe28.md) · [Elimination of multiples](conjectura-nov30/cinco-termos-reais/ClasseDe28.md). For any sufficiently large prime/nonprime overlap that fails triangularity, a positive proportion of primes in each of two explicit ranges give inert-divisor certificates. The lower range starts at 64 log₃(B) log₄(B), with iterated logarithms. The single lower prime 5 gives an explicit certificate at all eleven archived overlaps above 28. Which test must fail at every future overlap is still open. [Two-prime theorem](conjectura-nov30/pares-de-parcelas/ParcelasNasDuasSomas.md) · [Certificates in Lean](conjectura-nov30/pares-de-parcelas/NormasDasParcelas.lean) · [Integer Pell tests](conjectura-nov30/deslocamentos-de-pell/ObstrucaoPellNoToro.md) · [Sieve across prime gaps](conjectura-nov30/crivo-de-pell/CrivoEmLacunasPrimas.md).

## Variable prime squareclasses and the two real elliptic logarithms

Let B be the last nonprime and let d be the positive squarefree part of the three outside factors. Every prime d is excluded through B = exp(10^259), as is d = 7q for q prime. In this range large free indices on the only two possible four-square curves would give cubic rational approximations to one of two fixed normalized real elliptic logarithms. Certified rational intervals and the continued-fraction check exhaust all free-index differences through 10^130. Among the small indices only one direction survives the height and square tests, and its class has two distinct verified prime divisors other than 7. For 100 ≤ log B ≤ 10^259, at least two of the three primitive outside factors must be nonsquares, also for composite classes. At arbitrary heights the possible windows for prime classes leave gaps of proportional length on the log log B scale. [Prime-class theorem and reproducible certificate](conjectura-nov30/quatro-quadrados-variaveis/ClassesPrimas.md). A separate second descent gives rank zero in a new family of prime squareclasses of density 1/64 among primes, at all heights. The density is measured among primes labeling the classes. [Family and explicit pairing](conjectura-nov30/classes-de-posto-zero/PrimosDePostoZero.md). An effective linear-forms estimate forces growth in the squarefree coefficients when the reduced centers differ little. [Effective height bound](conjectura-nov30/altura-da-direcao/AlturaPorParesDePell.md).

## All-height exclusion for squareclasses with arbitrarily many prime divisors

For primes splitting in a fixed multiquadratic field, encode mutual quadratic nonresidues by a graph. A linear system with disjoint supports decides whether the three-factor tests force every prime into the first factor. In that case, a single negative product of explicit governing symbols excludes the entire composite squareclass at all heights. There are infinite examples with any prescribed number of prime factors. A rank bound from the two isogeny descents is sharp in explicit examples, including a composite class whose elliptic quotient has rank one and whose relevant 2-Selmer element still cannot come from a rational point. [Composite-class theorem and examples](conjectura-nov30/classes-de-posto-zero/ProdutosDeClasses.md).

## Simultaneous pairings across allocations, and two primes congruent to seven

For any fixed product R of distinct primes splitting in Q(√3,√10,i,√−2), a positive-density family of varying primes p forces d=pR to be impossible at all heights. Independent governing fields let one Cassels class obstruct all locally possible allocations. With m fixed mutually quadratic-residue primes also splitting at 7, all 3^m allocations survive the elementary tests, and the constructed family has density 2^−(6+3m) among p. The class 241·5881 has a direct rational and local certificate. [Simultaneous pairings and explicit example](conjectura-nov30/cores-do-fator-fixo/CoresDoFatorFixo.md). For d equal to the product of two distinct primes congruent to 7 modulo 8, a local obstruction at 7 forces two of the three outside factors to be squares. Both primes must be 23 modulo 24 for such a class to occur at any height, and every such class is excluded through B=exp(10^259). [Semiprime theorem](conjectura-nov30/quatro-quadrados-variaveis/DoisPrimosSeteModuloOito.md) · [Local obstruction in Lean](conjectura-nov30/quatro-quadrados-variaveis/ObstrucaoEmSete.lean).

## Tests using the terminal prime and its summands

The terminal prime gives a joint norm condition at every triple. It excludes all twelve recorded false prime/nonprime diagonals. At one diagonal both individual norm equations have rational points. At another, two intermediate prime prefixes give an everywhere locally soluble cover with a certified global obstruction. [Terminal product and descent](conjectura-nov30/duas-descidas-reais/NormaDoProdutoNoTerminal.md). Two binary forms give short witnesses directly modulo the terminal prime. One actual prime summand can simultaneously detect every failed triangular equality in a sufficiently large prime jump, with a version for multiple lower cuts. [Binary forms](conjectura-nov30/formas-do-passo-terminal/NormasNoPrimoTerminal.md) · [Simultaneous signs](conjectura-nov30/primos-no-salto-superior/PadroesNoSalto.md) · [Lower cuts](conjectura-nov30/primos-no-salto-superior/BlocosDeCortes.md). At an exact triangular/nonprime meeting, a centered truncated sieve and a correction from pairs of nearby primes restrict the terminal residue and its neighbors. The tangent correction excludes all nineteen recorded false meetings. [Truncated sieve](conjectura-nov30/deficiencia-da-camada-final/CamadaFinal.md) · [Tangent and higher corrections](conjectura-nov30/deficiencia-da-camada-final/TangenteECurvatura.md). Independent scans of 481,560,981 new prime prefixes extend the unrestricted inclusive bound. [Range certificate](conjectura-nov30/fronteira-333/FronteiraContinua.md).

## Handoff at the end of this investigation

The [handoff for the next investigator](HANDOFF.md) records the verified range, the unconditional rank result, reproducible tests, outstanding drafts, and the remaining gap in the general proof.
