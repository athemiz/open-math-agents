# Complete audit of the rays \(1/32\), \(1/33\), \(1/34\) and \(1/35\)

Let \(T(t)=t(t+1)/2\), let \(P(B)\) sum the primes through \(B\), and put \(C(B)=T(B)-P(B)\). A lower coincidence means \(T(t)=C(B)\) with \(B\) the last positive nonprime summand. For each audited denominator \(m\), this search excludes every lower coincidence with \((2B-2t-1)/B=1/m\) at any height. The ray condition gives \(B=mg\) and \(2t+1=(2m-1)g\) for an odd positive integer \(g\). Hence the quantity to test is

\[
  8P(B)=(4m-1)g^2+4B+1.
\]

## Global bounds and exact scan intervals

The earlier continuous computation through \(B_0=36{,}200{,}000{,}000{,}000\) found 21 lower coincidences. The verifier reads the gap-free coverage records and checks that none has any of the audited ray directions. For larger \(B\), write \(v=(4m-1)/(4m^2)\) and \(c(B)=1/B+1/(4B^2)\). A hit requires \(2P(B)/B^2=v+c(B)\).

Axler's two bounds use the decreasing function

\[
  F_a(w)=\frac1w+\frac1{2w^2}+\frac1{2w^3}+\frac a{w^4},\quad w=\log B,
\]

with \(a=3/10\) for the lower bound and \(a=53/40\) for the upper. At the coarse endpoints \(L_c,H_c\), the program verifies \(F_{3/10}(\overline{\log L_c})>v+c(B_0)\) and \(F_{53/40}(\underline{\log H_c})<v\). Monotonicity then excludes all \(B\in[B_0,L_c]\) and all \(B\ge H_c\), including the tail beyond the range of Büthe's theorem. [Axler, Theorems 1.1 and 1.2](https://www.numdam.org/item/JTNB_2019__31_2_293_0.pdf)

| \(m\) | \(L_c\) | \(H_c\) |
| ---: | ---: | ---: |
| 32 | 167,151,900,824,894 | 170,528,706,902,165 |
| 33 | 454,225,727,412,373 | 463,402,004,733,836 |
| 34 | 1,234,355,321,195,054 | 1,259,291,792,330,307 |
| 35 | 3,354,408,948,836,502 | 3,422,174,786,186,735 |

The coarse intervals lie below \(10^{19}\). Büthe gives \(0<x-\vartheta(x)\le1.95\sqrt{x}\) there, and the same bound down to 1,500. By partial summation with \(f(x)=x/\log x\) and \(D(x)=x-\vartheta(x)\),

\[
 P(B)-\operatorname{li}(B^2)=K-f(B)D(B)+\int_{1500}^{B} f'(x)D(x)\,dx.
\]

Here \(|K|<10^7\) using \(P(1500)\le T(1500)\), \(0<\operatorname{li}(1500^2)<2\cdot1500^2\), and \(0\le f(1500)D(1500)\le1500^2\). The two variable terms have opposite signs and each has magnitude at most \(1.95f(B)\sqrt B\), since \(f'>0\). Thus, for \(J(B)=2\operatorname{li}(B^2)/B^2\),

\[
 \left|2P(B)/B^2-J(B)\right|\le \frac{3.9}{\sqrt B\log B}+\frac{2\cdot10^7}{B^2}.
\]

The verifier uses the upper bound \(e_c=3.9/(\lfloor\sqrt{L_c}\rfloor\,\underline{\log L_c})+2\cdot10^7/L_c^2\) throughout the coarse interval. [Büthe, Theorem 2](https://arxiv.org/pdf/1511.02032#page=2)

Put \(S_n(w)=\sum_{j=0}^{n-1}j!/(2^j w^{j+1})\), with \(n=12\). The substitution \(x=B^2e^{-z}\) in the integral between \(B\) and \(B^2\) gives \(2e^{-z}/(2w-z)\) on \([0,w]\). Its geometric expansion gives

\[
 S_n(w)-\frac4{Bw}<J(B)< S_n(w)+\frac{2n!}{2^n w^{n+1}}+\frac4B.
\]

For the lower bound, the discarded exponential tail of the \(j\)-th moment equals \(B^{-1}j!\sum_{r=0}^j w^r/r!\). Since \(j/w<1/2\), the total tail loss after the coefficients is less than \(4/(Bw)\). For the upper bound, the geometric remainder is at most twice its first term on \([0,w]\), and the initial \(2\operatorname{li}(B)/B^2\) is below \(4/B\). The latter uses \(0<\operatorname{li}(2)<2\) from the exponential integral series and \(\log 2>1/2\). The same lower bound gives \(J(B)>1/\log B\) when \(B>8\log B\), as verified throughout each coarse interval. Therefore \(J'(B)=(2/B)(1/\log B-J(B))<0\).

At the tight endpoints \(L,H\) the program verifies \(\underline J(L)-e_c>v+c(L_c)\) and \(\overline J(H)+e_c<v\). The monotone \(J\) then excludes every \(B\) from \(L_c\) through \(L\) and every \(B\) from \(H\) through \(H_c\). The endpoint inequalities use rational arithmetic. The logarithms use 32 terms of \(2\operatorname{atanh}((x-1)/(x+1))\) after removing powers of two, with directed rounding at scale \(2^{80}\) and a geometric tail bound. The approximate root selects initial endpoints only. [Exact endpoint verifier](locate.py)

## Exact verification

Each window is scanned over \((L,H]\). The first program enumerates the residue class \(B\equiv m\pmod{2m}\) and tests the ray equation with 128-bit integers. The second uses the existing consecutive-prime-gap algorithm and checks every triangular lower prefix throughout the window. The two methods share libprimesieve for generating primes. Direct Deléglise–Rivat prime sums at both endpoints supply the exact initial state, check the final state, and confirm the strict signs obtained from the analytic bounds. Gourdon prime counts verify the number of primes traversed. A direct prime sum also confirms the smallest ray residual in each window. The left endpoints have no triangular lower value by direct square tests. [Ray scanner](scan_ray.c) · [Independent checks](verify.py) · [Exact results](results.json)

| \(m\) | \(L\) | \(H\) | Positions | Ray candidates | All lower matches |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 168,838,686,625,624 | 168,841,921,121,692 | 3,234,496,068 | 50,539,001 | 0 |
| 33 | 458,811,116,129,507 | 458,816,616,038,954 | 5,499,909,447 | 83,331,961 | 0 |
| 34 | 1,246,818,885,093,372 | 1,246,828,228,457,054 | 9,343,363,682 | 137,402,408 | 0 |
| 35 | 3,388,283,938,076,574 | 3,388,299,796,976,150 | 15,858,899,576 | 226,555,708 | 0 |

The four windows contain a total of 33,936,668,773 integer positions and 497,829,078 ray candidates. The observed single-worker specialized and gap scan times, with the total including direct computations, are in seconds.

| \(m\) | Ray scan | Gap scan | Total |
| ---: | ---: | ---: | ---: |
| 32 | 2.11 | 2.53 | 6.26 |
| 33 | 3.71 | 4.67 | 11.10 |
| 34 | 6.42 | 7.54 | 18.05 |
| 35 | 12.39 | 14.40 | 35.79 |

## Build and replay

In the examples below, `RESEARCH_ROOT` contains `distancias_em_lacunas.c`, `cobertura_36t.json` and `coverage_to_36200b.json`. Set `RAY_DIR` to this directory and `PS` and `PC` to executable paths for primesum and primecount. On Linux with libprimesieve headers and libraries installed, compile both scanners from source.

```sh
cc -O3 -shared -fPIC "$RAY_DIR/scan_ray.c" -lprimesieve -o "$RAY_DIR/scan_ray.so"
cc -O3 -shared -fPIC "$RESEARCH_ROOT/distancias_em_lacunas.c" \
  -lprimesieve -o "$RAY_DIR/gap_scan.so"
python3 -B "$RAY_DIR/verify.py" --research-root "$RESEARCH_ROOT" \
  --primesum "$PS" --primecount "$PC" --ray-library "$RAY_DIR/scan_ray.so" \
  --gap-library "$RAY_DIR/gap_scan.so" --rays 32 33 34 35 \
  --max-positions 16000000000 --output "$RAY_DIR/results.json"
```

On Windows the included build script takes explicit research, MSYS2 UCRT64 primesieve and Lean LLVM paths. Run `build.ps1 -ResearchRoot PATH -PrimeRoot PATH -LeanRoot PATH`, use the `.dll` paths in the verifier, and add `--dll-dir PATH_TO_PRIMESIEVE_BIN`. Compile the current gap source for the larger windows, since older binaries can use a lower numerical limit. [Windows build script](build.ps1)

The replay uses four threads per direct anchor computation, a 180-second timeout per direct computation, and one worker for each native scan. The 12-billion-position default is a runtime budget enforced before either scan. The replay command explicitly raises this budget to 16 billion to include \(m=35\). The native source limit remains \(8\cdot10^{15}\) for the upper cutoff. Ray 36 would need a window of 26,895,911,647 positions ending at 9,207,971,932,809,746, so it exceeds both limits.
