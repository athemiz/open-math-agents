// Stream small primes once and mark their odd multiples after an even 128-bit anchor.
// Every unmarked odd offset is counted as a possible prime in the moment bound.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math/big"
	"math/bits"
	"os"
)

func triangle(n uint64) uint64 { return n * (n + 1) / 2 }

func visitOddPrimes(limit uint64, visit func(uint64)) {
	var seeds []uint64
	for p := uint64(3); p*p <= limit; p += 2 {
		prime := true
		for _, q := range seeds {
			if q*q > p {
				break
			}
			if p%q == 0 {
				prime = false
				break
			}
		}
		if prime {
			seeds = append(seeds, p)
		}
	}
	const count = 1 << 19
	for lo := uint64(3); lo <= limit; lo += 2 * count {
		hi := min(lo+2*count-2, limit)
		countHere := (hi-lo)/2 + 1
		marked := make([]bool, countHere)
		for _, q := range seeds {
			if q*q > hi {
				break
			}
			d := max(q*q, ((lo+q-1)/q)*q)
			if d%2 == 0 {
				d += q
			}
			for i := (d - lo) / 2; i < countHere; i += q {
				marked[i] = true
			}
		}
		for i, x := range marked {
			if !x {
				visit(lo + 2*uint64(i))
			}
		}
	}
}

func main() {
	base := flag.String("base", "100000000000000000000000000", "positive even anchor")
	limit := flag.Uint64("limit", 1200000000, "largest prime used to certify composite offsets")
	rank := flag.Uint64("rank", 2150712803, "requested nonprime rank")
	span := flag.Uint64("span", 2250000000, "maximum physical span, rounded up to a multiple of 128")
	flag.Parse()
	n, ok := new(big.Int).SetString(*base, 10)
	if !ok || n.Sign() <= 0 || n.BitLen() > 128 || n.Bit(0) != 0 || *limit < 2 || *limit > 3000000000 || n.Cmp(new(big.Int).SetUint64(*limit)) <= 0 || *rank == 0 || *span < *rank || *span > 4000000000 {
		panic("invalid input bounds")
	}
	lo64 := n.Uint64()
	hi64 := new(big.Int).Rsh(new(big.Int).Set(n), 64).Uint64()
	words := make([]uint64, (*span+127)/128)
	odds := uint64(len(words)) * 64
	used := 1
	visitOddPrimes(*limit, func(p uint64) {
		used++
		_, rem := bits.Div64(hi64%p, lo64, p)
		offset := p - rem
		if offset%2 == 0 {
			offset += p
		}
		for i := (offset - 1) / 2; i < odds; i += p {
			words[i>>6] |= 1 << (i & 63)
		}
	})
	var count, offsetSum uint64
	for idx, marked := range words {
		start := 128 * uint64(idx)
		surv := ^marked
		if start+128-count-uint64(bits.OnesCount64(surv)) >= *rank {
			for d := uint64(1); d <= 128; d++ {
				x := start + d
				if d%2 == 1 && (surv>>((d-1)/2))&1 != 0 {
					count++
					offsetSum += x
				}
				if x-count == *rank {
					record := map[string]any{"base": *base, "prime_limit": *limit, "small_prime_count": used, "target_rank": *rank,
						"last_certified_composite_offset": x, "surviving_offsets": count, "surviving_offset_sum": offsetSum,
						"upper_omission_pair_moment": triangle(x) - offsetSum - triangle(*rank)}
					enc := json.NewEncoder(os.Stdout)
					enc.SetIndent("", "  ")
					if err := enc.Encode(record); err != nil {
						panic(err)
					}
					return
				}
			}
			panic("rank not found in selected word")
		}
		for surv != 0 {
			offsetSum += start + 2*uint64(bits.TrailingZeros64(surv)) + 1
			count++
			surv &= surv - 1
		}
	}
	panic(fmt.Sprintf("only %d certified composites in the supplied span", odds*2-count))
}
