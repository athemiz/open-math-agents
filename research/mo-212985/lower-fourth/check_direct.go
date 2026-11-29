// Recompute every nonprime prefix by an odd-only Eratosthenes sieve.
// This scan advances a triangular pointer without factoring or using masks.
package main

import (
	"encoding/json"
	"flag"
	"os"
	"time"
)

type point struct {
	Cut      int    `json:"cut"`
	PrimePi  int    `json:"prime_count"`
	PrimeSum uint64 `json:"prime_sum"`
	OtherSum uint64 `json:"nonprime_sum"`
	Index    uint64 `json:"lower_triangular_index"`
	Triangle uint64 `json:"lower_triangular_value"`
	Next     uint64 `json:"upper_triangular_value"`
}

type hit struct {
	Cut   int    `json:"cut"`
	Index uint64 `json:"triangular_index"`
	Sum   uint64 `json:"value"`
}

type part struct {
	Module   string `json:"module"`
	Start    int    `json:"start"`
	End      int    `json:"end"`
	Initial  uint64 `json:"initial"`
	PrimeSum uint64 `json:"prime_sum"`
	Primes   int    `json:"primes"`
}

type region struct {
	Parts []part `json:"parts"`
}

type manifest struct {
	Before region `json:"pre"`
	After  region `json:"post"`
}

func checkpoints(source string) (map[int]part, map[int]part) {
	starts, ends := map[int]part{}, map[int]part{}
	if source == "" {
		return starts, ends
	}
	data, err := os.ReadFile(source)
	if err != nil {
		panic(err)
	}
	var proof manifest
	if err := json.Unmarshal(data, &proof); err != nil {
		panic(err)
	}
	for _, area := range []region{proof.Before, proof.After} {
		for _, p := range area.Parts {
			if _, ok := starts[p.Start]; ok {
				panic("duplicate start")
			}
			if _, ok := ends[p.End]; ok || p.End <= p.Start {
				panic("invalid end")
			}
			starts[p.Start], ends[p.End] = p, p
		}
	}
	return starts, ends
}

func main() {
	source := flag.String("manifest", "", "compare the prime sum and count for every generated part")
	flag.Parse()
	starts, ends := checkpoints(*source)
	pendingRanks := map[string]int{}
	checkedParts := 0
	started := time.Now()
	const lower, pivot, upper = 100000000, 304770375, 305000000
	oddComposite := make([]bool, upper/2+1)
	oddComposite[0] = true
	for q := 3; q*q <= upper; q += 2 {
		if !oddComposite[q/2] {
			for i := q * q; i <= upper; i += 2 * q {
				oddComposite[i/2] = true
			}
		}
	}
	points := []point{}
	hits := []hit{}
	var c, u, t, tri uint64
	pi := 0
	for b := 1; b <= upper; b++ {
		if b == 2 || b%2 == 1 && !oddComposite[b/2] {
			u += uint64(b)
			pi++
		} else {
			c += uint64(b)
			for tri+t+1 <= c {
				t++
				tri += t
			}
		}
		if lower <= b && c == tri {
			hits = append(hits, hit{b, t, c})
		}
		if p, ok := ends[b]; ok {
			rank, ok := pendingRanks[p.Module]
			if !ok || pi-rank != p.Primes || u != p.PrimeSum {
				panic("end differs at " + p.Module)
			}
			delete(pendingRanks, p.Module)
			checkedParts++
		}
		if p, ok := starts[b]; ok {
			if u != p.Initial {
				panic("initial sum differs at " + p.Module)
			}
			pendingRanks[p.Module] = pi
		}
		switch b {
		case lower - 1, lower, pivot - 1, pivot, pivot + 1, upper - 1, upper:
			if c+u != uint64(b)*uint64(b+1)/2 {
				panic("partition identity")
			}
			points = append(points, point{b, pi, u, c, t, tri, tri + t + 1})
		}
	}
	wantHit := hit{pivot, 296651209, 44000970048906445}
	if len(hits) != 1 || hits[0] != wantHit {
		panic("unexpected hit")
	}
	if len(pendingRanks) != 0 || checkedParts != len(ends) {
		panic("not all checkpoints were visited")
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	err := encoder.Encode(map[string]any{
		"method": "odd-only Eratosthenes from 1 and a sequential exact triangular pointer",
		"start":  lower, "end": upper, "points": points, "hits": hits,
		"manifest_parts_checked": checkedParts,
		"elapsed_seconds":        time.Since(started).Seconds(),
	})
	if err != nil {
		panic(err)
	}
}
