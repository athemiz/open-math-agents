# Verified range for MathOverflow 212985

For every integer value at most **37,551,402,026**, membership in all three prefix-sum sets forces the value to be **28**. The witness uses the integers through 7, the nonprimes through 9 (including 1), and the primes through 11. Uniqueness above the bound remains open. [Problem statement](https://lefttosolve.com/p/mo-212985)

`VerifiedRange.lean` imports the accepted statement and uses its three sets. The reusable results are in `OMA.S_mo_212985.Progress`.

- `witness` proves membership of 28.
- `certified_closed_range` proves uniqueness through the stated bound, including the upper endpoint. Lean verifies the prime-prefix computation through the prime 1,000,003.
- `remaining_after_window` reduces unrestricted uniqueness to excluding natural numbers `t, b, p` with nonprime `b > 1200`, prime `p > 1000003`, and `2*t+1 < p`, for which the triangular sum through `t` equals both other sums.

## Reproduce

From this repository checkout, with the project's pinned Lean environment and Mathlib cache installed by `tools/oma.sh setup`, run the following in Bash.

```bash
repo=$PWD
cd "$repo/.oma/formal-conjectures"
mkdir -p OMAStatements .lake/build/lib/lean/OMAStatements
cp "$repo/statements/mo-212985.lean" OMAStatements/S_mo_212985.lean
lake env lean -o .lake/build/lib/lean/OMAStatements/S_mo_212985.olean OMAStatements/S_mo_212985.lean
lake env lean -j 4 "$repo/research/mo-212985/VerifiedRange.lean"
```

The first Lean command compiles the upstream statement, whose open conjecture has a placeholder. The axiom reports at the end of the second command show that the partial theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
