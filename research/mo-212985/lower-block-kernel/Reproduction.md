# Aggregate rejection of a lower window in Lean

The pilot covers the 32,768 cutoff positions in $(663438922,663471690]$. Both methods use a shared 131,072-position composite mask to the right of the sixth lower candidate, which the kernel checks from the previously certified `LocalPrimeMassRows`. The initial prime sum at 663438922 is linked to the sixth endpoint through one aggregate of 8,192 positions. Both methods prove the same `LowerFactors.State` with prime sum 11116146989767888 at the right endpoint.

## Why a single aggregate suffices for one block

In a block starting at $B$, let $m$ be the number of nonprimes in a prefix of width $w$. Their sum is $mB+T(m)+e$, where $e$ is the sum of their skip counts. Each skip count is at most $w-m$. If the aggregate masses of the full block are $\Delta P$ and $\Delta C$, the original prefix counts are bounded by
\[
M=\lfloor\Delta C/B\rfloor,\qquad K=\lfloor\Delta P/B\rfloor.
\]
Indeed, every summand contributes at least $B$ and the two official prefix sums are monotone. This proves $m\le M$ and $0\le e\le mK$ without a separate popcount or individual positions in the kernel computation.

Write $C(B)=T(t)-r$, $0\le r<t<B$, and $g=B-t$. The previously checked `OMA.NonprimeBlock.necessary` implies that any triangular hit corresponds to an integer shift $0\le d\le D=\lfloor M(g+K)/t\rfloor$, with $r+dt$ modulo $g$ in one of the two arcs represented by $[-MD-T(D),MK]$. The new `extend_aggregate` theorem links this rejection rule to `Progress.others` and the usual certified endpoint state. `clearResidues` examines the $D+1$ shifts. It applies to every cutoff in an accepted block.

## Same-window comparison

The selected pilot uses 64 blocks of width 512 and verifies 836 residues. Its baseline uses the existing factor checker on four 8,192-position slices, covering 1,609 genuine primes and 774 candidate factors. Both builds import the same `BlockAnchor` and use the same mask and endpoint value. In a separate small numerical control, direct square tests rejected all 31,159 nonprime cutoffs in this interval.

In one serial Lean 4.33.1 run, `BlockWindow` took 53.465 seconds and `BlockFactorBench` took 48.728 seconds, including their identical imports. The shared `BlockAnchor` took 55.002 seconds. The aggregate module was about 9.7% slower in this run and generated 67,482 bytes of Lean source versus 19,154 for the factor module. Both modules compiled without warnings and use only `propext`, `Classical.choice` and `Quot.sound`. Deléglise–Rivat and Lagarias–Miller–Odlyzko also agreed at both pilot endpoints.

The full 131,072-position macro has the following numerical rejection rates. The Lean pilot certifies only the selected window.

| Width | Two-arc rejections | Exact-envelope rejections | Total |
| ---: | ---: | ---: | ---: |
| 256 | 510 | 512 | 512 |
| 512 | 252 | 256 | 256 |
| 1024 | 108 | 127 | 128 |
| 2048 | 10 | 61 | 64 |
| 4096 | 0 | 14 | 32 |
| 8192 | 0 | 0 | 16 |

The rightmost rejection column is a numerical experiment for genuine nonprime cutoffs. When $MK<g-D$, the equality $r+dt+T(d)=m(g-d)+e$ makes $m,e$ the unique quotient and remainder on division by $g-d$. The full nonprime residual $e_F=\Delta C-MB-T(M)$ is known from the boundary mass. For $e_F=Ma+b_0$ and $v=M-m$, the exact partial envelope is
\[
\max(0,e_F-vK) \le e \le ma+\max(0,b_0-v).
\]
Here the true full counts are recovered by the quotients because the offset masses are at most $T(W)<B$ in the macro, and $m>0$ at a new nonprime cutoff. The Lean pilot uses the two-arc rule. [Exact bounds for monotone residuals](../ExactPrefixEnvelopes.md)

To extend beyond this pilot, surviving subblocks need the factor checker or a smaller subdivision. Most wide blocks have a shift that meets a residue arc, even when the interval is clear. The unbatched prototype also emits one mass proof and one state transition for each 512 positions. Extending it directly to 17 billion would require roughly 32 million such transitions. A full run would need a batched checker with compact records and a fallback. No timing for such a run follows from this favorable window.

## Reproduce

With the earlier Lean objects available, run the following from the research workspace.

```powershell
python -B work/lower-block-kernel/generate.py
& work/lower-block-kernel/build.ps1
```

The Python generator uses a small segmented sieve and reuses the existing factor-guide encoder. The kernel verifies the composite mask once, then ties both sets of numerical data back to that same mask. The build uses one Lean worker and records the times, hashes and axiom reports in [build_record.json](build_record.json). Window data and source hashes are in [manifest.json](manifest.json).
