# Certifying the dense prime-prefix table by pages

`FastFourthRead.lean` proves `OMA.S_mo_212985.FourthRough.FastPages.read_correct` for every `x < 36864`. Its conclusion compares the existing `FourthRough.read` with `RoughRecursion.primePrefix`.

The generator obtains the proposed words and masks from an Eratosthenes sieve. Lean compares the routed identifier `page j` with the proposed packed word once for each of the 288 pages. It checks the 128 differences for that page against a 128-bit slice of a certified master mask. For the last difference in each page it uses the next page's proposed first value. `SpanProof.append` connects the pages by their checked numeric anchors. The first anchor is zero.

The master mask combines the certified prime positions through 1103 in `FourthTinyPrefix` and the certified composite mask in `FourthSmallBand001`. The generated proof terms use `Eq.refl`; the kernel checks the numerical equalities independently of the generator. `FastFourthPage.lean` proves the general soundness of the page check and of concatenation.

From the workspace root, after building the existing dependencies of `DadosPequenosDoQuarto`, `FourthTinyPrefix` and `FourthSmallBand001`, use the following commands. The Lean runner uses a single worker and writes objects under this directory.

```powershell
python work/fourth-fast-oracle/generate.py
foreach ($module in 'FastFourthPage','FastFourthKernel','FastFourthRead') {
    & work/fourth-fast-oracle/build.ps1 -Module $module
    if ($LASTEXITCODE -ne 0) { throw "Build failed for $module" }
}
```

For a smaller test, `generate.py --pages 16` writes `FastFourthPilot.lean`, which has the same master mask and checks the first 2,048 values.

The full generated module compiled on one worker in 108.131 s. The two reusable modules took 72.809 s and 73.165 s, respectively, including process startup and imports. Lean reports only `propext`, `Classical.choice` and `Quot.sound` for `read_correct`. An independent comparison matched all 288 proposed packed words against the literals in the existing routed table and matched the 35,761 needed composite bits against the existing macro-mask literal.
