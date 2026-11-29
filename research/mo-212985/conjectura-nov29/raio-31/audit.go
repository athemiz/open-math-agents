package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"time"
)

type wide struct{ hi, lo uint64 }

func (x wide) add(n uint64) wide {
	lo, carry := bits.Add64(x.lo, n, 0)
	return wide{x.hi + carry, lo}
}

func (x wide) timesEight() wide {
	return wide{x.hi<<3 | x.lo>>61, x.lo << 3}
}

func (x wide) less(y wide) bool {
	return x.hi < y.hi || (x.hi == y.hi && x.lo < y.lo)
}

func (x wide) sub(y wide) wide {
	lo, borrow := bits.Sub64(x.lo, y.lo, 0)
	return wide{x.hi - y.hi - borrow, lo}
}

func (x wide) integer() *big.Int {
	return new(big.Int).Or(
		new(big.Int).Lsh(new(big.Int).SetUint64(x.hi), 64),
		new(big.Int).SetUint64(x.lo),
	)
}

func fromInt(x *big.Int) wide {
	if x.Sign() < 0 || x.BitLen() > 100 {
		panic("unexpected endpoint sum")
	}
	return wide{new(big.Int).Rsh(new(big.Int).Set(x), 64).Uint64(), x.Uint64()}
}

type segment struct {
	Lo              uint64   `json:"start_inclusive"`
	Hi              uint64   `json:"end_inclusive"`
	Tests           uint64   `json:"tested"`
	Count           uint64   `json:"primes_in_start_exclusive_end_inclusive"`
	Hits            uint64   `json:"matches"`
	Positive        uint64   `json:"positive"`
	ClosestCut      uint64   `json:"closest_cut"`
	ClosestResidual *big.Int `json:"closest_signed_residual_times_eight"`
}

type report struct {
	Endpoints map[uint64]struct {
		Sum   *big.Int `json:"sum"`
		Count uint64   `json:"count"`
	} `json:"sums_and_counts"`
	Segments []segment `json:"segments"`
}

func basePrimes(hi uint64) []uint64 {
	bound := new(big.Int).Sqrt(new(big.Int).SetUint64(hi)).Uint64()
	composite := make([]bool, bound+1)
	var result []uint64
	for p := uint64(3); p <= bound; p += 2 {
		if composite[p] {
			continue
		}
		result = append(result, p)
		for n := p * p; n <= bound; n += 2 * p {
			composite[n] = true
		}
	}
	return result
}

func audit(s segment, start wide, primes []uint64) (segment, wide) {
	if s.Lo <= 31 || s.Lo%62 == 31 || s.Hi <= s.Lo || s.Hi >= 1_000_000_000_000_000 {
		panic("unexpected independent scan range")
	}
	sum := start
	result := segment{Lo: s.Lo, Hi: s.Hi}
	b := s.Lo + (93-s.Lo%62)%62
	closest := wide{^uint64(0), ^uint64(0)}
	closestNegative := false
	const slots = uint64(1 << 20)
	composite := make([]bool, slots)
	for lo := (s.Lo + 1) | 1; lo <= s.Hi; lo += 2 * slots {
		top := min(s.Hi+1, lo+2*slots)
		size := (top - lo + 1) / 2
		clear(composite)
		for _, p := range primes {
			if p*p >= top {
				break
			}
			first := max(p*p, ((lo+p-1)/p)*p)
			if first%2 == 0 {
				first += p
			}
			for index := (first - lo) / 2; index < size; index += p {
				composite[index] = true
			}
		}
		for index := uint64(0); index < size; index++ {
			x := lo + 2*index
			if !composite[index] {
				result.Count++
				sum = sum.add(x)
			}
			if x != b {
				continue
			}
			g := b / 31
			high, low := bits.Mul64(123*g, g)
			expected := wide{high, low}.add(124*g + 1)
			actual := sum.timesEight()
			result.Tests++
			negative := actual.less(expected)
			var distance wide
			switch {
			case negative:
				distance = expected.sub(actual)
			case actual != expected:
				distance = actual.sub(expected)
				result.Positive++
			default:
				result.Hits++
			}
			if distance.less(closest) {
				closest = distance
				closestNegative = negative
				result.ClosestCut = x
			}
			b += 62
		}
	}
	result.ClosestResidual = closest.integer()
	if closestNegative {
		result.ClosestResidual.Neg(result.ClosestResidual)
	}
	return result, sum
}

func main() {
	recordPath := flag.String("record", "report.json", "native scan record")
	flag.Parse()
	data, err := os.ReadFile(*recordPath)
	if err != nil {
		panic(err)
	}
	var records report
	if err := json.Unmarshal(data, &records); err != nil {
		panic(err)
	}
	if len(records.Segments) == 0 {
		panic("no segments")
	}
	started := time.Now()
	primes := basePrimes(records.Segments[len(records.Segments)-1].Hi)
	for _, expected := range records.Segments {
		left, right := records.Endpoints[expected.Lo], records.Endpoints[expected.Hi]
		actual, sum := audit(expected, fromInt(left.Sum), primes)
		if actual.Tests != (expected.Hi-31)/62-(expected.Lo-1-31)/62 ||
			actual.Tests != expected.Tests || actual.Count != right.Count-left.Count ||
			actual.Count != expected.Count || sum != fromInt(right.Sum) ||
			actual.Hits != expected.Hits || actual.Positive != expected.Positive ||
			actual.ClosestCut != expected.ClosestCut ||
			actual.ClosestResidual.Cmp(expected.ClosestResidual) != 0 {
			panic("independent scan differs")
		}
		fmt.Printf("[%d,%d] cuts=%d primes=%d matches=%d positive=%d closest=%d residual_times_eight=%s\n",
			actual.Lo, actual.Hi, actual.Tests, actual.Count, actual.Hits,
			actual.Positive, actual.ClosestCut, actual.ClosestResidual)
	}
	fmt.Printf("independent_segmented_sieve_elapsed=%s\n", time.Since(started))
}
