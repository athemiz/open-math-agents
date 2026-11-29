// Deterministic upper bound for the omitted-prime moment through a fixed rank.
// Every marked integer is composite. Unmarked integers are counted as primes
// for the bound, irrespective of their actual primality.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"sort"
)

func gcd(x, y int) int {
	for y != 0 {
		x, y = y, x%y
	}
	return x
}

func decimalMod(s string, modulus uint64) uint64 {
	var remainder uint64
	for _, digit := range []byte(s) {
		remainder = (10*remainder + uint64(digit-'0')) % modulus
	}
	return remainder
}

func triangle(n uint64) uint64 {
	return n * (n + 1) / 2
}

type wheel struct {
	modulus  uint64
	residues []uint64
	index    []uint64
	distance []uint64
	gaps     []uint64
}

func newWheel(modulus int) wheel {
	w := wheel{
		modulus:  uint64(modulus),
		index:    make([]uint64, modulus),
		distance: make([]uint64, modulus),
	}
	for i := 0; i < modulus; i++ {
		if gcd(i, modulus) == 1 {
			w.index[i] = uint64(len(w.residues))
			w.residues = append(w.residues, uint64(i))
		}
	}
	for i, residue := range w.residues {
		next := w.residues[(i+1)%len(w.residues)]
		w.gaps = append(w.gaps, (next+w.modulus-residue)%w.modulus)
	}
	for i := 0; i < modulus; i++ {
		for gcd(i+int(w.distance[i]), modulus) != 1 {
			w.distance[i]++
		}
	}
	return w
}

type primeOffset struct {
	prime, modulus, originResidue uint64
}

func smallPrimes(limit int) []int {
	composite := make([]bool, limit+1)
	for p := 2; p*p <= limit; p++ {
		if !composite[p] {
			for k := p * p; k <= limit; k += p {
				composite[k] = true
			}
		}
	}
	var primes []int
	for p := 2; p <= limit; p++ {
		if !composite[p] {
			primes = append(primes, p)
		}
	}
	return primes
}

func offsets(base string, primes []int, wheelModulus, trim uint64) []primeOffset {
	result := make([]primeOffset, 0, len(primes))
	for _, p := range primes {
		if wheelModulus%uint64(p) == 0 {
			continue
		}
		modulus := wheelModulus * uint64(p)
		residue := (decimalMod(base, modulus) + modulus - trim) % modulus
		result = append(result, primeOffset{uint64(p), modulus, residue})
	}
	return result
}

func markBlock(candidates []uint64, w wheel, primes []primeOffset, start, width uint64) {
	for i := range candidates {
		candidates[i] = ^uint64(0)
	}
	numResidues := uint64(len(w.residues))
	for _, p := range primes {
		n0 := (p.originResidue + start) % p.modulus
		first := (p.prime - n0%p.prime) % p.prime
		quotientResidue := ((n0 + first) % p.modulus) / p.prime
		distance := w.distance[quotientResidue]
		first += distance * p.prime
		state := w.index[(quotientResidue+distance)%w.modulus]
		for current := first; current < width; {
			slot := (current/w.modulus)*numResidues + w.index[current%w.modulus]
			candidates[slot>>6] &^= uint64(1) << (slot & 63)
			current += w.gaps[state] * p.prime
			state++
			if state == numResidues {
				state = 0
			}
		}
	}
}

func survivorOffsets(reuse []uint64, candidates []uint64, w wheel, start, trim uint64) []uint64 {
	result := reuse[:0]
	numResidues := uint64(len(w.residues))
	for wordIndex, word := range candidates {
		for word != 0 {
			bit := uint64(bits.TrailingZeros64(word))
			slot := uint64(wordIndex)*64 + bit
			position := start + (slot/numResidues)*w.modulus + w.residues[slot%numResidues]
			if position > trim {
				result = append(result, position-trim)
			}
			word &= word - 1
		}
	}
	return result
}

type record struct {
	Base                    string `json:"base"`
	TargetRank              uint64 `json:"target_rank"`
	PrimeLimit              int    `json:"prime_limit"`
	PrimeCountAtLimit       int    `json:"prime_count_at_limit"`
	WheelModulus            int    `json:"wheel_modulus"`
	WheelBlocksPerSegment   int    `json:"wheel_blocks_per_segment"`
	Segments                int    `json:"segments"`
	LastCompositeOffset     uint64 `json:"last_certified_composite_offset"`
	Survivors               uint64 `json:"surviving_offsets"`
	SurvivorOffsetSum       uint64 `json:"surviving_offset_sum"`
	CompositeOffsetSum      uint64 `json:"certified_composite_offset_sum"`
	UpperOmissionPairMoment uint64 `json:"upper_omission_pair_moment"`
}

func compute(base string, target uint64, limit, wheelModulus, wheelBlocks int) record {
	w := newWheel(wheelModulus)
	trim := decimalMod(base, w.modulus)
	primes := smallPrimes(limit)
	sieves := offsets(base, primes, w.modulus, trim)
	width := uint64(wheelBlocks) * w.modulus
	candidates := make([]uint64, wheelBlocks*len(w.residues)/64)
	var survivors []uint64
	var seenSurvivors, survivorSum, seenComposites uint64
	for segment := 1; ; segment++ {
		start := uint64(segment-1) * width
		markBlock(candidates, w, sieves, start, width)
		survivors = survivorOffsets(survivors, candidates, w, start, trim)
		lower := uint64(1)
		if start > trim {
			lower = start - trim
		}
		upper := start + width - 1 - trim
		available := upper - lower + 1 - uint64(len(survivors))
		if seenComposites+available >= target {
			need := target - seenComposites
			left, right := lower, upper
			for left < right {
				middle := left + (right-left)/2
				rank := sort.Search(len(survivors), func(i int) bool { return survivors[i] > middle })
				if middle-lower+1-uint64(rank) >= need {
					right = middle
				} else {
					left = middle + 1
				}
			}
			count := sort.Search(len(survivors), func(i int) bool { return survivors[i] > left })
			for _, offset := range survivors[:count] {
				survivorSum += offset
			}
			seenSurvivors += uint64(count)
			if left != target+seenSurvivors {
				panic("fixed-rank count mismatch")
			}
			compositeSum := triangle(left) - survivorSum
			return record{base, target, limit, len(primes), wheelModulus, wheelBlocks, segment,
				left, seenSurvivors, survivorSum, compositeSum, compositeSum - triangle(target)}
		}
		seenComposites += available
		seenSurvivors += uint64(len(survivors))
		for _, offset := range survivors {
			survivorSum += offset
		}
	}
}

func main() {
	base := flag.String("base", "100000000000000000000000000", "decimal anchor")
	target := flag.Uint64("target", 950_000_000, "rank of last certified composite")
	limit := flag.Int("limit", 5_000_000, "sieve primes through this bound")
	wheelModulus := flag.Int("wheel", 210, "wheel modulus, 30 or 210")
	wheelBlocks := flag.Int("wheel-blocks", 65536, "wheel blocks per segment, positive multiple of 64")
	flag.Parse()
	value, ok := new(big.Int).SetString(*base, 10)
	if !ok || value.Cmp(big.NewInt(int64(*limit+210))) <= 0 || *target == 0 || *target > 1_500_000_000 ||
		*limit < 7 || *limit > 30_000_000 || (*wheelModulus != 30 && *wheelModulus != 210) ||
		*wheelBlocks < 64 || *wheelBlocks > 1_048_576 || *wheelBlocks%64 != 0 {
		fmt.Fprintln(os.Stderr, "invalid sieve bounds")
		os.Exit(1)
	}
	result := compute(value.String(), *target, *limit, *wheelModulus, *wheelBlocks)
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(result); err != nil {
		panic(err)
	}
}
