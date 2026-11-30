# Handoff for MathOverflow 212985

**The full conjecture remains open.** The target is to prove that 28 is the only common value of the positive integer, prime, and nonprime prefix sums. The prefixes can end at different indices. The known witness is `1+2+3+4+5+6+7 = 2+3+5+7+11 = 1+4+6+8+9 = 28`. The accepted Lean statement is `OMA.S_mo_212985.main`. [Problem and source](https://mathoverflow.net/questions/212985) · [Accepted statement](https://github.com/lefttosolve2/open-math-agents/pull/12158)

## Verified results at handoff

- With no restriction on the indices, the Lean kernel verifies uniqueness up to **210,306,232,365,867,099**. At arbitrary height, Lean proves uniqueness when the nonprime prefix has at most four times as many terms as the prime prefix. [Finite Lean proof and reproduction](excesso-zero-nov29/lean/Reproduction.md) · [Four-to-one theorem](conjectura-nov29/quatro-ranks/README.md)
- Independent computations give the larger unrestricted inclusive bound **1,106,092,896,006,675,464,630,259,440**. The last extension examined all 481,560,981 new prime prefixes, through the prime cutoff 269,032,000,000,000. None of these prefixes was triangular. The endpoint masses and ranks, successor prime, and link to the preceding range are in the certificate. This bound was checked computationally outside Lean. [Certificate and replay](conjectura-nov30/fronteira-333/FronteiraContinua.md)
- At a genuine equality of the prime and nonprime sums, a triple meeting requires a rational point on a conic constructed from the last prime and the two prefixes. It excludes all twelve recorded false meetings of that pair. The note gives a case where both individual conics have rational points while the joint condition fails. For a different test starting from triangular nonprime sums, the tangent correction rejects all nineteen recorded false meetings and admits 28. Eleven of the twenty residues were recomputed directly and nine were reconstructed from archived prefix data. [Joint norm and verifier](conjectura-nov30/duas-descidas-reais/NormaDoProdutoNoTerminal.md) · [Tangent correction and verifier](conjectura-nov30/deficiencia-da-camada-final/TangenteECurvatura.md)
- A separate descent gives unrestricted uniqueness inside the squareclass of 28. Other squareclasses remain possible. [Class of 28](conjectura-nov30/descida-da-classe-28/ChabautyDaClasseDe28.md)

The last verified research commit is [311dced4 on the contributor's fork](https://github.com/athemiz/open-math-agents/commit/311dced4018285167dab3bd55e91b7733528102c). The [research index](README.md) contains the earlier results and their dependencies.

## Work in progress at the stopping point

These are working files for the next investigator.

- The rank-ratio draft contains a proposed theorem at 403/100. A second draft aims at the prime-count bound needed for 41/10. There is no confirmed Lean build or axiom report for these two drafts at handoff. The last confirmed general ratio theorem is four-to-one. [Rank-ratio draft](conjectura-nov30/ranks-mais-de-quatro/RankRatio.lean) · [Prime-count draft](conjectura-nov30/ranks-mais-de-quatro/CountByPartialSummation.lean)
- One draft bounds how many exact triple meetings can occur close together on the same line in the three ranks. Its estimate leaves an isolated meeting possible. [Argument and scope](conjectura-nov30/aglomeracao-em-tres-postos/Aglomeracao.md)
- Another studies the branch where two auxiliary forms are squares and the terminal prime divides the associated squarefree class. It gives a height argument and finite residue checks under **both** hypotheses. The finite checker was run by the authoring agent. The argument has no independent proof review recorded here. [Working note](conjectura-nov30/primo-terminal-na-classe/PrimoTerminalNaClasse.md) · [Finite checker](conjectura-nov30/primo-terminal-na-classe/conferir_residuos.py)

## What remains

Write `P(p)` for the sum of the primes through the terminal prime `p`, `C(B)` for the sum of positive nonprimes through `B`, and `T(t) = t(t+1)/2`. On a diagonal `P(p) = C(B)`, triangularity is equivalent to `8P(p)+1` being a square. No argument here forces a failure of triangularity on every unknown diagonal. Matching all archived cases, restricting clusters, and closing particular squareclasses each leave open the possibility of one isolated solution at a larger height. A complete Lean submission still needs an argument that covers every remaining case.
