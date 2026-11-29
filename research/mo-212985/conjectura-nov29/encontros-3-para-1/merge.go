package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
)

const segmentOdds = 1 << 20
const limit = uint64(1 << 32)

type primeStream struct {
	base     []uint64
	marked   []byte
	low      uint64
	position int
	first    bool
}

func basePrimes() []uint64 {
	marked := make([]bool, 1<<16)
	var primes []uint64
	for value := 3; value < len(marked); value += 2 {
		if marked[value] {
			continue
		}
		primes = append(primes, uint64(value))
		for multiple := value * value; multiple < len(marked); multiple += 2 * value {
			marked[multiple] = true
		}
	}
	return primes
}

func newPrimeStream(base []uint64) *primeStream {
	return &primeStream{base: base, low: 3, first: true}
}

func (s *primeStream) load() {
	high := min(s.low+2*segmentOdds, limit)
	if high <= s.low {
		panic("prime stream exceeds supported 32-bit endpoints")
	}
	size := int((high - s.low + 1) / 2)
	if s.marked == nil {
		s.marked = make([]byte, size)
	} else {
		s.marked = s.marked[:size]
		clear(s.marked)
	}
	for _, prime := range s.base {
		start := prime * prime
		if start >= high {
			break
		}
		if start < s.low {
			start = ((s.low + prime - 1) / prime) * prime
			if start%2 == 0 {
				start += prime
			}
		}
		for index, step := int((start-s.low)/2), int(prime); index < size; index += step {
			s.marked[index] = 1
		}
	}
	s.position = 0
}

func (s *primeStream) next() uint64 {
	if s.first {
		s.first = false
		return 2
	}
	for {
		if s.position == len(s.marked) {
			s.low += 2 * uint64(len(s.marked))
			s.load()
		}
		position := s.position
		s.position++
		if s.marked[position] == 0 {
			return s.low + 2*uint64(position)
		}
	}
}

type prefix struct {
	Index uint64 `json:"index"`
	End   uint64 `json:"end"`
	Sum   uint64 `json:"sum"`
}

func (p *prefix) push(value uint64) {
	p.Index++
	p.End = value
	p.Sum += value
}

type hit struct {
	I       uint64 `json:"i"`
	J       uint64 `json:"j"`
	P       uint64 `json:"p"`
	B       uint64 `json:"b"`
	Y       uint64 `json:"y"`
	InRatio bool   `json:"j_at_most_3i"`
}

type report struct {
	MaxI      uint64 `json:"max_i"`
	MaxJ      uint64 `json:"max_j"`
	Prime     prefix `json:"final_prime_prefix"`
	Nonprime  prefix `json:"final_nonprime_prefix"`
	Exhausted string `json:"exhausted"`
	Hits      []hit  `json:"hits"`
}

func merge(maxI, maxJ uint64) report {
	base := basePrimes()
	primes, lowerPrimes := newPrimeStream(base), newPrimeStream(base)
	nextLowerPrime := lowerPrimes.next()
	result := report{MaxI: maxI, MaxJ: maxJ, Hits: make([]hit, 0)}
	p, b := &result.Prime, &result.Nonprime
	p.push(primes.next())
	b.push(1)
	for {
		if p.Sum == b.Sum {
			result.Hits = append(result.Hits, hit{p.Index, b.Index, p.End, b.End, p.Sum, b.Index <= 3*p.Index})
		}
		if p.Sum <= b.Sum {
			if p.Index == maxI {
				result.Exhausted = "prime"
				return result
			}
			p.push(primes.next())
			continue
		}
		if b.Index == maxJ {
			result.Exhausted = "nonprime"
			return result
		}
		candidate := b.End + 1
		for candidate == nextLowerPrime {
			candidate++
			nextLowerPrime = lowerPrimes.next()
		}
		b.push(candidate)
	}
}

func main() {
	maxI := flag.Uint64("max-i", 109051917, "maximum prime prefix rank, inclusive")
	maxJ := flag.Uint64("max-j", 327155751, "maximum nonprime prefix rank, inclusive")
	flag.Parse()
	if *maxI == 0 || *maxJ == 0 {
		fmt.Fprintln(os.Stderr, "both rank bounds must be positive")
		os.Exit(2)
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(merge(*maxI, *maxJ)); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
