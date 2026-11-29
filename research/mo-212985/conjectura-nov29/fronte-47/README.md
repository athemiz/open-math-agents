# Exact search through nonprime cutoff 47,000,250,000,000

**28 is the only common positive value of the triangular numbers, prime prefix sums, and positive nonprime prefix sums through 1,068,851,086,532,698,091,274,682,175, inclusive.** Two searches of the trillion integer positions after the previous continuous cutoff found no triangular nonprime prefix. They agreed on 31,775,776,412 primes and 968,224,223,588 nonprime cutoffs. [Previous checkpoint](../novo-fronte/README.md) · [New certificate](certificate.json)

Em português, 28 é o único valor comum às três sequências até o limite acima, inclusive. A busca verificou todos os cortes não primos em \((46\,000\,250\,000\,000,47\,000\,250\,000\,000]\), sem encontrar uma nova soma triangular. A cota se refere aos valores das somas. A conjectura segue em aberto acima dela.

## Coverage and endpoint

Write \(T(t)=t(t+1)/2\), \(P(x)=\sum_{p\le x}p\), and \(C(b)=T(b)-P(b)\). This convention includes 1 in the positive nonprime sequence, so \(28=T(7)=P(11)=C(9)\). The previous certificate gives the common values up to its bound and supplies \(C(46\,000\,250\,000\,000)=1\,023\,828\,416\,264\,269\,928\,285\,057\,291\). The new scan starts from this same sum. Each segment examines \((L,R]\), starts at the preceding segment’s final cutoff, and starts with its final sum. The replay also computes each boundary sum directly as \(T(b)-P(b)\) with Deléglise–Rivat. Both Deléglise–Rivat and Lagarias–Miller–Odlyzko agree at the initial and final cutoffs, and Gourdon and Deléglise–Rivat agree on \(\pi(B)\) at both cutoffs. The certificate gives the terminal anchors \((t,T(t)-C(R))\) and lists the hits. [Earlier certificate](../novo-fronte/certificate.json) · [New certificate](certificate.json)

The rank-block scanner expresses a possible equality as an exact constraint on the nonprime rank within its block. An interval bound on the sum of the nonprime offsets eliminates impossible residue classes. A surviving rank is converted to its exact nonprime, and the offsets are summed to test equality. The prime-gap scanner follows the ceiling index \(t\) and residual \(r=T(t)-C(a)\) through consecutive nonprimes. With \(g=a-t\) and \(0<g<t\), an increment of one in the ceiling index subtracts \(g\) from the residual whenever \(r\ge g\). The scanner checks the last such step before the residual would become negative and checks the following two-index advance. It handles other gaps directly one nonprime at a time. The algorithms share libprimesieve for prime generation. [Block proof and source](../contraexemplo/README.md#exact-block-test) · [Prime-gap source](../../distancias_em_lacunas.c)

At \(B=47\,000\,250\,000\,000\), the sum \(C(B)\) is **1,068,851,086,532,441,974,369,929,551**. The first term of each sequence strictly above that sum is as follows.

| Sequence | First value above \(C(B)\) |
| --- | ---: |
| Triangular | 1,068,851,086,532,467,914,985,008,435 |
| Nonprime prefix | 1,068,851,086,532,488,974,619,929,552 |
| Prime prefix | 1,068,851,086,532,698,091,274,682,176 |

The triangle has index 46,235,291,424,029, and \(B+1=101\cdot465\,349\,009\,901\) gives the next nonprime. The prime successor ends at \(q=264\,393\,791\,432\,227\). Its predecessor is \(P(q-1)=1\,068\,851\,086\,532\,433\,697\,483\,249\,949<C(B)\), and \(P(q)-P(q-1)=q\). Both exact prime-sum algorithms reproduce the two sums. Both prime-count algorithms give \(\pi(q-1)=8\,217\,315\,931\,650\) and \(\pi(q)=8\,217\,315\,931\,651\). [Bracket and terminal anchors](certificate.json)

Any common value above \(C(B)\) is at least each of these first three values. The largest of them is the prime successor, so subtracting one gives the inclusive bound in the first paragraph. Values up to \(C(B)\) are covered because the earlier result applies up to at least the initial sum and every later nonprime cutoff through \(B\) is in one of the new segments.

The nonprime summand count at \(B\) is \(J=B-\pi(B)=45\,456\,518\,933\,026\), and the prime summand count at \(q\) is \(I=8\,217\,315\,931\,651\). A second common value would have \(j>J\) and \(i\ge I\). For the increasing normalized prime sums \(U_i=\sqrt{8P(p_i)+1}/i\) and decreasing normalized nonprime sums \(V_j=\sqrt{8C(b_j)+1}/j\), this gives \(j/i=U_i/V_j\ge U_I/V_J>J/I>5.53179642\). The first strict comparison uses \(P(q)>C(B)\). [Proof of monotonicity](../ranks/RankMonotonicity.md)

## Reproduction

Use Python 3.10 or later with assertions enabled, a C compiler supporting `__uint128_t`, libprimesieve 12.18, primesum 1.8, and primecount 9.1. The published layout has `crivo_em_blocos.c` and `distancias_em_lacunas.c` at its root and this directory next to `novo-fronte` and `contraexemplo`, under `conjectura-nov29`. Set `ROOT` to that root and set `PS`, `PC`, and `PRIMESIEVE_LIB` to the two executable paths and the shared libprimesieve path. The replay reads the previous certificate and Python bindings from the sibling directories in that layout.

```sh
FRONTIER="$ROOT/conjectura-nov29/fronte-47"
RANK="$ROOT/conjectura-nov29/contraexemplo"
cc -O3 -fPIC -shared -I"$ROOT" "$RANK/rank_blocks.c" \
  -lprimesieve -o "$FRONTIER/rank_blocks.so"
cc -O3 -fPIC -shared "$ROOT/distancias_em_lacunas.c" \
  -lprimesieve -o "$FRONTIER/prime-gaps.so"

replay() {
  python3 -B "$FRONTIER/replay.py" --rank-library "$FRONTIER/rank_blocks.so" \
    --gap-library "$FRONTIER/prime-gaps.so" --primesieve-library "$PRIMESIEVE_LIB" \
    --primesum "$PS" --primecount "$PC" "$@"
}
replay --controls
replay --rescan --output "$FRONTIER/certificate.replayed.json"
```

On Windows, call `build_windows.ps1` with `-ResearchRoot`, `-PrimeRoot` (the MSYS2 UCRT64 primesieve prefix), and `-LeanRoot` (the Lean toolchain with Clang). In the replay command use the two resulting DLLs and pass `--dll-dir` with the directory containing `libprimesieve.dll` and its dependencies. The independent audit of the starting sum, the final sum, and both sides of the prime bracket also runs during the full replay. [Windows build script](build_windows.ps1) · [Replay driver](replay.py)

The controls verify the modular test against enumeration on 121,116 inputs, check both scanners against a direct Eratosthenes sieve on \((10,320\,000]\), and test the known large hit at 19,124,668,901,030 at a segment boundary. The certificate records 50 segments of 20 billion positions. A fresh build of both scanners reproduced the total count, endpoint sum, and empty hit list using 40 segments of 25 billion positions. The full replay saves progress after each segment. Omit `--rescan` to resume from those checkpoints. `--checkpoint-dir` and `--output` can point to a separate working directory.
