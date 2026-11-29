// Independently enumerate triangular nonprime prefixes from the beginning.
package main

import (
	"encoding/json"
	"flag"
	"os"
	"time"
)

const start, end, next = 419791181, 663430729, 663430730

type point struct {
	B  int    `json:"cut"`
	Pi int    `json:"prime_count"`
	P  uint64 `json:"prime_sum"`
	C  uint64 `json:"nonprime_sum"`
	T  uint64 `json:"lower_triangular_index"`
	Lo uint64 `json:"lower_triangular_value"`
	Hi uint64 `json:"upper_triangular_value"`
}

type part struct {
	Module   string `json:"module"`
	Start    int    `json:"start"`
	End      int    `json:"end"`
	Initial  uint64 `json:"initial"`
	PrimeSum uint64 `json:"prime_sum"`
	Primes   int    `json:"primes"`
}

func readParts(path string) []part {
	if path == "" {
		return nil
	}
	data, err := os.ReadFile(path)
	if err != nil {
		panic(err)
	}
	var record struct {
		Parts []part `json:"parts"`
	}
	if err := json.Unmarshal(data, &record); err != nil {
		panic(err)
	}
	parts := record.Parts
	if len(parts) == 0 || parts[0].Start != start || parts[len(parts)-1].End != end {
		panic("incorrect range in manifest")
	}
	for i, piece := range parts {
		if piece.End <= piece.Start || i > 0 && parts[i-1].End != piece.Start {
			panic("nonconsecutive parts")
		}
	}
	return parts
}

func main() {
	manifest := flag.String("manifest", "", "optional manifest for comparisons at every part boundary")
	flag.Parse()
	parts := readParts(*manifest)
	began := time.Now()

	// This sieve starts at 1 and marks odd multiples only.
	oddComposite := make([]bool, next/2+1)
	oddComposite[0] = true
	for q := 3; q*q <= next; q += 2 {
		if !oddComposite[q/2] {
			for multiple := q * q; multiple <= next; multiple += 2 * q {
				oddComposite[multiple/2] = true
			}
		}
	}
	var p, c, t, triangle uint64
	pi, partIndex, piAtStart := 0, 0, 0
	points := []point{}
	hits := []point{}
	for b := 1; b <= next; b++ {
		if b == 2 || b&1 == 1 && !oddComposite[b/2] {
			p += uint64(b)
			pi++
		} else {
			c += uint64(b)
			// Keep T(t) ≤ C(b) < T(t+1), with exact integer arithmetic.
			for triangle+t+1 <= c {
				t++
				triangle += t
			}
			if b >= start && triangle == c {
				hits = append(hits, point{b, pi, p, c, t, triangle, triangle + t + 1})
			}
		}

		if partIndex < len(parts) && b == parts[partIndex].End {
			part := parts[partIndex]
			if p != part.PrimeSum || pi-piAtStart != part.Primes {
				panic("different final prime sum/count in " + part.Module)
			}
			partIndex++
		}
		if partIndex < len(parts) && b == parts[partIndex].Start {
			if p != parts[partIndex].Initial {
				panic("different initial prime sum in " + parts[partIndex].Module)
			}
			piAtStart = pi
		}
		if b == start || b == end || b == next {
			if c+p != uint64(b)*uint64(b+1)/2 {
				panic("partition identity failed")
			}
			points = append(points, point{b, pi, p, c, t, triangle, triangle + t + 1})
		}
	}
	if partIndex != len(parts) || points[0].P != 4555414934306181 || points[1].P != 11114822740984434 ||
		points[2].P != 11114822740984434 || len(hits) != 2 ||
		hits[0].B != start || hits[0].C != 83556903098276790 || hits[0].T != 408795555 ||
		hits[1].B != next || hits[1].C != 208955344344897381 || hits[1].T != 646460121 {
		panic("unexpected coverage or pair")
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(map[string]any{
		"method": "odd-only Eratosthenes from 1 and an exact increasing triangular pointer",
		"start":  start, "end": end, "points": points, "hits_including_next": hits,
		"parts_checked": partIndex, "elapsed_seconds": time.Since(began).Seconds(),
	}); err != nil {
		panic(err)
	}
}
