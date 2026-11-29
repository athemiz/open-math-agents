// Check all earlier triangular prime prefixes independently by merging the
// increasing triangular numbers with prime sums from a full Eratosthenes sieve.
package main

import (
	"encoding/json"
	"fmt"
	"os"
)

type candidate struct {
	Index    int64 `json:"b"`
	Target   int64 `json:"target"`
	Prime    int   `json:"p"`
	Rank     int   `json:"rank"`
	Below    int64 `json:"below"`
	Above    int64 `json:"above"`
	Previous int   `json:"previous_prime"`
}

type seed struct {
	Prime      int         `json:"p"`
	Rank       int         `json:"rank"`
	Index      int64       `json:"a"`
	Value      int64       `json:"y"`
	Candidates []candidate `json:"candidates"`
}

type record struct {
	Cap   int    `json:"earlier_prime_cap"`
	Stop  int    `json:"last_prime_scanned"`
	Seeds []seed `json:"seeds"`
}

func main() {
	if len(os.Args) != 2 {
		panic("provide the JSON scan to verify")
	}
	raw, err := os.ReadFile(os.Args[1])
	if err != nil {
		panic(err)
	}
	var in record
	if err = json.Unmarshal(raw, &in); err != nil {
		panic(err)
	}
	if in.Stop <= in.Cap || in.Stop > 1_000_000_000 {
		panic("unsupported scan bounds")
	}
	composite := make([]bool, in.Stop+1)
	for d := 2; d*d <= in.Stop; d++ {
		if composite[d] {
			continue
		}
		for j := d * d; j <= in.Stop; j += d {
			composite[j] = true
		}
	}
	byPrime := map[int][]candidate{}
	for _, r := range in.Seeds {
		for _, c := range r.Candidates {
			if c.Index <= r.Index || c.Index*(c.Index+1)/2 != c.Target {
				panic("incorrect triangular candidate")
			}
			byPrime[c.Prime] = append(byPrime[c.Prime], c)
		}
	}
	var sum, tri, t int64
	seen, rank, previous := 0, 0, 0
	for p := 2; p <= in.Stop; p++ {
		if composite[p] {
			continue
		}
		rank++
		old := sum
		sum += int64(p)
		if p <= in.Cap {
			for tri < sum {
				t++
				tri += t
			}
			if tri == sum {
				if seen >= len(in.Seeds) {
					panic("missing seed")
				}
				r := in.Seeds[seen]
				if p != r.Prime || t != r.Index || rank != r.Rank || sum != r.Value {
					panic("mismatched seed")
				}
				seen++
			}
		}
		for _, c := range byPrime[p] {
			if !(old < c.Target && c.Target < sum) || c.Below != c.Target-old ||
				c.Above != sum-c.Target || c.Previous != previous || c.Rank != rank {
				panic("target is not strictly between the recorded consecutive prime sums")
			}
		}
		delete(byPrime, p)
		previous = p
	}
	if seen != len(in.Seeds) || len(byPrime) != 0 {
		panic("unfinished scan")
	}
	fmt.Printf("Verified %d triangular seeds and every strict prime bracket through %d.\n", seen, in.Stop)
}
