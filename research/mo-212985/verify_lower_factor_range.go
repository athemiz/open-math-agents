// Independently enumerate the actual nonprime prefixes, including the first
// triangular value following the formal interval. All sums fit in uint64.
package main

import (
	"encoding/json"
	"flag"
	"math"
	"os"
)

type hit struct {
	Cut   int    `json:"cut"`
	Index uint64 `json:"index"`
	Value uint64 `json:"value"`
}

func triangleIndex(value uint64) (uint64, bool) {
	square := 8*value + 1
	root := uint64(math.Sqrt(float64(square)))
	for root*root > square {
		root--
	}
	for (root+1)*(root+1) <= square {
		root++
	}
	return (root - 1) / 2, root*root == square
}

func main() {
	afterFirst := flag.Bool("after-first-hit", false, "check the segment following the triangular value at cutoff 41577291")
	afterSecond := flag.Bool("after-second-hit", false, "check the segment following the triangular value at cutoff 58350828")
	flag.Parse()
	start, end := 16515072, 41577290
	wantStart, wantEnd := uint64(8466553196402), uint64(50757958012908)
	wantCount := 1461520
	next := hit{41577291, 40338012, 813577626225078}
	if *afterFirst {
		start, end = 41577291, 58350827
		wantStart, wantEnd = 50757958012908, 98016240145425
		wantCount = 946349
		next = hit{58350828, 56646153, 1604393353172781}
	}
	if *afterSecond {
		if *afterFirst {
			panic("choose one segment")
		}
		start, end = 58350828, 87388599
		wantStart, wantEnd = 98016240145425, 214844792156995
		wantCount = 1604460
		next = hit{87388600, 84894510, 3603538956517305}
	}
	composite := make([]bool, end+2)
	composite[1] = true
	for p := 2; p*p <= end+1; p++ {
		if !composite[p] {
			for n := p * p; n <= end+1; n += p {
				composite[n] = true
			}
		}
	}
	var u, c, baseSum, endSum uint64
	var count, startPi, endPi int
	anchors := []hit{}
	newHits := []hit{}
	for n := 1; n <= end+1; n++ {
		if composite[n] {
			c += uint64(n)
			if t, match := triangleIndex(c); match {
				row := hit{n, t, c}
				anchors = append(anchors, row)
				if n > start {
					newHits = append(newHits, row)
				}
			}
		} else {
			count++
			u += uint64(n)
		}
		if n == start {
			baseSum, startPi = u, count
		} else if n == end {
			endSum, endPi = u, count
		}
	}
	if baseSum != wantStart || endSum != wantEnd || endPi-startPi != wantCount ||
		len(newHits) != 1 || newHits[0] != next {
		panic("boundary or enumeration mismatch")
	}
	record := map[string]any{
		"start": start, "end": end, "start_prime_count": startPi, "end_prime_count": endPi,
		"start_prime_sum": baseSum, "end_prime_sum": endSum, "new_primes": endPi - startPi,
		"new_nonprimes": end - start - (endPi - startPi), "triangular_nonprime_prefixes_through_next": anchors,
		"inclusive_formal_bound": newHits[0].Value - 1,
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(record); err != nil {
		panic(err)
	}
}
