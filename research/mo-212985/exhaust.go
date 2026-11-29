// Enumerate positive triangular prime sums, then check their nonprime sums
// in a separate pass. All equality tests use exact integer arithmetic.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"os"
)

const primeEnd uint64 = 10000000000
const oddSlots uint64 = 1 << 19

// Call visit on each prime in increasing order, stopping when it returns false.
func primes(visit func(uint64) bool) {
	if !visit(2) {
		return
	}
	base := make([]uint64, 0)
	composite := make([]bool, 100001)
	for p := uint64(3); p*p <= primeEnd; p += 2 {
		if composite[p] {
			continue
		}
		base = append(base, p)
		for n := p * p; n < uint64(len(composite)); n += 2 * p {
			composite[n] = true
		}
	}
	marked := make([]bool, oddSlots)
	for lo := uint64(3); lo <= primeEnd; lo += 2 * oddSlots {
		hi := min(lo+2*oddSlots, primeEnd+1)
		clear(marked)
		for _, p := range base {
			if p*p >= hi {
				break
			}
			start := max(p*p, ((lo+p-1)/p)*p)
			if start%2 == 0 {
				start += p
			}
			for j := (start - lo) / 2; j < (hi-lo+1)/2; j += p {
				marked[j] = true
			}
		}
		for n := lo; n < hi; n += 2 {
			if !marked[(n-lo)/2] && !visit(n) {
				return
			}
		}
	}
	panic("Prime enumeration limit reached before the search was complete")
}

func triangle(n uint64) uint64 { return n * (n + 1) / 2 }

func triangularIndex(x uint64) (uint64, bool) {
	// The float supplies an estimate only. Correct it in both directions.
	n := uint64(math.Sqrt(float64(2 * x)))
	for triangle(n) > x {
		n--
	}
	for triangle(n+1) <= x {
		n++
	}
	return n, triangle(n) == x
}

type candidate struct {
	Value            uint64
	TriangleIndex    uint64
	PrimeEndpoint    uint64
	NonprimeEndpoint uint64
	Below            uint64
	Above            uint64
}

func main() {
	limit := flag.Uint64("limit", 1000000000000000000, "inclusive sum limit")
	flag.Parse()
	if *limit < 28 || *limit > 1000000000000000000 {
		panic("limit must be in [28, 10^18]")
	}
	var sum, firstOver, primeAtFirstOver uint64
	candidates := []candidate{}
	primes(func(p uint64) bool {
		sum += p
		if sum > *limit {
			firstOver, primeAtFirstOver = sum, p
			return false
		}
		if n, ok := triangularIndex(sum); ok {
			candidates = append(candidates, candidate{Value: sum, TriangleIndex: n, PrimeEndpoint: p})
		}
		return true
	})

	// Between primes prev and p, all integers from prev+1 through p-1
	// are nonprimes. This includes 1 in the first interval.
	var prev, primeTotal uint64
	i := 0
	primes(func(p uint64) bool {
		top := triangle(p-1) - primeTotal
		for i < len(candidates) && candidates[i].Value <= top {
			c := &candidates[i]
			lo, hi := prev, p-1
			for hi-lo > 1 {
				mid := lo + (hi-lo)/2
				if triangle(mid)-primeTotal < c.Value {
					lo = mid
				} else {
					hi = mid
				}
			}
			lower, upper := triangle(lo)-primeTotal, triangle(hi)-primeTotal
			if lower >= c.Value || c.Value > upper || upper-lower != hi {
				panic("invalid bracket")
			}
			c.NonprimeEndpoint, c.Below, c.Above = hi, c.Value-lower, upper-c.Value
			i++
		}
		prev, primeTotal = p, primeTotal+p
		return i < len(candidates)
	})
	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	err := enc.Encode(map[string]any{"limit": *limit, "first_prime_sum_above": firstOver,
		"prime_at_first_over": primeAtFirstOver, "candidates": candidates})
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
