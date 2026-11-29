package main

import (
	"encoding/json"
	"fmt"
	"os"
	"slices"
)

type endpoint struct {
	Rank  uint64 `json:"index"`
	Value uint64 `json:"end"`
	Total uint64 `json:"sum"`
}

type record struct {
	I       uint64 `json:"i"`
	J       uint64 `json:"j"`
	P       uint64 `json:"p"`
	B       uint64 `json:"b"`
	Y       uint64 `json:"y"`
	InRatio bool   `json:"j_at_most_3i"`
}

type certificate struct {
	MaxPrimeRank    uint64   `json:"max_i"`
	MaxNonprimeRank uint64   `json:"max_j"`
	P               endpoint `json:"final_prime_prefix"`
	C               endpoint `json:"final_nonprime_prefix"`
	Exhausted       string   `json:"exhausted"`
	Hits            []record `json:"hits"`
}

type oddSieve []uint64

func (s oddSieve) prime(n uint64) bool {
	if n == 2 {
		return true
	}
	return n >= 3 && n%2 == 1 && s[n/128]&(uint64(1)<<((n/2)%64)) == 0
}

func sieve(maxValue uint64) oddSieve {
	composite := make(oddSieve, maxValue/128+1)
	for divisor := uint64(3); divisor*divisor <= maxValue; divisor += 2 {
		if !composite.prime(divisor) {
			continue
		}
		for multiple := divisor * divisor; multiple <= maxValue; multiple += 2 * divisor {
			composite[multiple/128] |= uint64(1) << ((multiple / 2) % 64)
		}
	}
	return composite
}

func verify(c certificate) error {
	if c.P.Value < 2 || c.C.Value < 1 || max(c.P.Value, c.C.Value) >= 1<<32 {
		return fmt.Errorf("invalid terminal values")
	}
	if c.P.Rank > c.MaxPrimeRank || c.C.Rank > c.MaxNonprimeRank {
		return fmt.Errorf("terminal rank exceeds a declared bound")
	}
	switch c.Exhausted {
	case "prime":
		if c.P.Rank != c.MaxPrimeRank || c.P.Total > c.C.Total {
			return fmt.Errorf("prime frontier is incomplete")
		}
	case "nonprime":
		if c.C.Rank != c.MaxNonprimeRank || c.C.Total >= c.P.Total {
			return fmt.Errorf("nonprime frontier is incomplete")
		}
	default:
		return fmt.Errorf("unknown exhausted frontier %q", c.Exhausted)
	}

	primes := sieve(max(c.P.Value, c.C.Value))
	if !primes.prime(c.P.Value) || primes.prime(c.C.Value) {
		return fmt.Errorf("terminal values have incorrect primality")
	}
	upper := endpoint{Rank: 1, Value: 2, Total: 2}
	next := uint64(3)
	advanceUpper := func() bool {
		for next <= c.P.Value {
			candidate := next
			next += 2
			if primes.prime(candidate) {
				upper.Rank++
				upper.Value = candidate
				upper.Total += candidate
				return true
			}
		}
		return false
	}
	var lower endpoint
	var primeRank, primeMass uint64
	var actual []record
	for value := uint64(1); value <= c.C.Value; value++ {
		if primes.prime(value) {
			primeRank++
			primeMass += value
			continue
		}
		lower = endpoint{Rank: value - primeRank, Value: value, Total: value*(value+1)/2 - primeMass}
		for upper.Total < lower.Total && advanceUpper() {
		}
		if upper.Total == lower.Total {
			actual = append(actual, record{upper.Rank, lower.Rank, upper.Value, lower.Value, upper.Total, lower.Rank <= 3*upper.Rank})
		}
	}
	for advanceUpper() {
	}
	if upper != c.P || lower != c.C {
		return fmt.Errorf("terminal prefix mismatch: prime %+v, nonprime %+v", upper, lower)
	}
	if c.Exhausted == "nonprime" && upper.Total-upper.Value > lower.Total {
		return fmt.Errorf("the terminal prime sum is not the first above the terminal nonprime sum")
	}
	if !slices.Equal(actual, c.Hits) {
		return fmt.Errorf("intersection mismatch: found %+v", actual)
	}
	qualified, atMostFour, atMostFrontier := 0, 0, 0
	for _, hit := range actual {
		if hit.InRatio {
			qualified++
		}
		if hit.J <= 4*hit.I {
			atMostFour++
		}
		if hit.J*upper.Rank <= hit.I*lower.Rank {
			atMostFrontier++
		}
	}
	fmt.Printf("Verified both terminal prefixes and %d intersections.\n", len(actual))
	fmt.Printf("j/i <= 3: %d; j/i <= 4: %d; j/i <= %d/%d: %d.\n", qualified, atMostFour, lower.Rank, upper.Rank, atMostFrontier)
	return nil
}

func main() {
	if len(os.Args) != 2 {
		fmt.Fprintln(os.Stderr, "usage: verify <report.json>")
		os.Exit(2)
	}
	data, err := os.ReadFile(os.Args[1])
	var result certificate
	if err == nil {
		err = json.Unmarshal(data, &result)
	}
	if err == nil {
		err = verify(result)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
