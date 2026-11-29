# Earlier rational levels at triangular prime endpoints

Write $S=P(p)=T(t)$ for a triangular prime-prefix endpoint and let $I=(S-p,S]$. Use the canonical nonprime cutoff $B(s)$, lower prime mass $U(s)=P(B(s))$, and lower prime count $k(s)=\pi(B(s))$. Set

$$
a(s)=T^{-1}(s),\qquad b(s)=T^{-1}(s+U(s)),\qquad
h(s)=b(s)-a(s),\qquad \Phi(s)=k(s)-h(s).
$$

The phase $\Phi$ is continuous and strictly increasing. An integer phase at the integer endpoint $S$ is equivalent to $S$ also being a nonprime-prefix sum. An integer phase can occur at a rational height inside the jump. Those levels are distinguished here from noninteger phase values on finer grids. [Definitions and the integer-level isolation theorem](../IntegerLevelsAtPrimeEndpoints.md)

## A test using the last level of a finer grid

Fix an integer $q\ge2$. Suppose there is a phase in $q^{-1}\mathbb Z$ strictly before $S$ in $I$, and the last such phase is $m/q$. If $\Phi(S)$ were an integer $j$, continuity and strict increase would force $m/q=j-1/q$. Thus

$$
m\not\equiv -1\pmod q
\quad\Longrightarrow\quad
S\ne C(B(S)).
$$

The label can be translated by any integer for this test. In particular the calculation uses $\Phi(s)-k(S)$, which requires only counting lower primes crossed within the jump.

The limitation for fixed grids is exact. Put $\Delta=\Phi(S)-\Phi(S-p)$ and, at a false endpoint, $\epsilon=\lceil\Phi(S)\rceil-\Phi(S)\in(0,1)$. If an earlier grid level exists, its last numerator is

$$
m=q\lceil\Phi(S)\rceil-\lfloor q\epsilon\rfloor-1.
$$

Its residue is incompatible precisely when $q\epsilon\ge1$. Choosing $q>\max(1/\epsilon,1/\Delta)$ suffices, since an interval of phase width greater than $1/q$ contains a strict interior level of the grid. If $0<\epsilon<1/Q$, all grids with $q\le Q$ have the same strictly earlier labels as a phase endpoint raised to the next integer with the left endpoint fixed. In terms of the actual lower sums, put $B=B(S)$, $b=b(S)$, and $r=S-C(B-1)>0$. At a false endpoint $a(S)=t$ is integral and

$$
\epsilon=b-(B-1)=\frac{2r}{b+B},\qquad B-1<b<B.
$$

Thus a uniform bound on the useful grid resolution would need control of the genuine lower residual $r$ at triangular prime endpoints. In the opposite direction, a fine enough grid has a strictly earlier level even when the endpoint is a triple. Existence of an earlier noninteger phase alone is therefore compatible with a triple.

## Exact enumeration from the lower cells

The canonical cutoff at $S$ and its overshoot $e=C(B)-S$ give $U=T(B)-S-e$. Starting there, step backwards through the integers. At a nonprime cutoff $d$, the cell is $(C(d)-d,C(d)]$ with constant $U=P(d)$ and constant $k=\pi(d)$. At a prime, decrement $U$ by that prime and $k$ by one. Clip every nonprime cell to $I$.

Within a cell there is a $q$-grid crossing precisely when some $h=m/q>0$ gives

$$
a=\frac{U}{h}-\frac{h+1}{2}\ge0,\qquad s=T(a)
$$

in the clipped half-open interval. To enumerate the finitely many $m$, compute the floors of $q h$ at the two cell ends and check the resulting inclusive range. For a cell endpoint $s$, put $X=8s+1$ and $Z=X+8U$. The exact comparison $q h(s)\ge m$ is equivalent to

$$
R=q^2(Z-X)-4m^2\ge0,\qquad R^2\ge16q^2m^2X.
$$

This follows by squaring the equivalent comparison $q\sqrt Z\ge q\sqrt X+2m$, then comparing the nonnegative remainders after the first squaring. Integer square roots locate the candidate floor to within one and the comparison decides it. The verifier computes the rational heights exactly and checks the product identity and canonical interval at every retained crossing. It determines local primality by trial division using a sieve through the square root of the largest endpoint prime.

## The ten published controls

The ten triangular prime sums are those in [OEIS A066527](https://oeis.org/A066527/b066527.txt). Their endpoints and canonical lower overshoots are recorded in [the checked windows](../two_index_windows.json) and the [independent window audit](../audit_two_index_window.py). The latter recomputes the upper mass, lower mass, and lower bracket by Lagarias–Miller–Odlyzko. The verifier here also cross-checks the upper triples $(p,t,S)$ against [the separately checked prime-power partner inventory](../listed_prime_power_partners.json), whose [generator](../check_listed_prime_power_partners.py) verifies the two upper mass endpoints by Deléglise–Rivat and Lagarias–Miller–Odlyzko. This audit reconstructs the local lower cells from those exact anchors.

| Last upper prime $p$ | Height with integer phase in $(S-p,S]$ | First incompatible last grid $q$ | Last label modulo $q$ |
|---:|:---|---:|---:|
| 5 | $63/8$ | 2 | 0 |
| 11 | $28$ | — | — |
| 1,327 | — | 4 | 1 |
| 8,539 | — | 3 | 1 |
| 1,207,429 | — | 4 | 1 |
| 767,241,479 | — | 4 | 2 |
| 5,122,568,573 | — | 6 | 1 |
| 44,467,195,021 | — | 3 | 1 |
| 3,698,556,899,839 | — | 5 | 3 |
| 8,895,645,933,511 | $1260822967351368189841026937222181732427706289/933924103318171391409$ | 2 | 0 |

In particular seven of the ten published triangular prime endpoints have no integer phase anywhere in their jump. Only $p=5$ and $p=8{,}895{,}645{,}933{,}511$ have an integer phase strictly earlier. At the latter, the lower cutoff of the crossing is $1{,}673{,}744{,}414{,}052$ and the gap is $30{,}560{,}171{,}847$. The last-grid residue test excludes all nine false endpoints in this table using $q\le6$. This is a finite observation about the published controls.

The genuine triple 28 supplies a counterexample to exclusion by the mere presence of an earlier fractional phase. At $s=8201/441$ in $(17,28)$, the canonical cutoff is 8, $U=17$, and $h=7/3$. The actual phase is $5/3$. It is the last third-grid level before $\Phi(28)=2$, with the required residue $-1\pmod3$. [Exact outputs](results.json)

Reproduce the enumeration from the workspace root.

```powershell
python -B work/upper-level-audit/check_a066527_levels.py --output work/upper-level-audit/results.json
```
