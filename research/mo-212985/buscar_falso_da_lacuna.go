// Search the first-power terminal-prime filter using exact prefix sums.
package main

import (
	"flag"
	"fmt"
	"math"
	"math/bits"
	"os"
	"time"
)

const maxLimit = 1_000_000_000

type oddSieve []uint64

func newOddSieve(n uint64) oddSieve {
	composite := make(oddSieve, n/128+2)
	composite[0] = 1 // Exclude 1.
	for p := uint64(3); p*p <= n; p += 2 {
		if !composite.oddPrime(p) {
			continue
		}
		for j := p * p / 2; j <= (n-1)/2; j += p {
			composite[j/64] |= uint64(1) << (j % 64)
		}
	}
	return composite
}

func (s oddSieve) oddPrime(n uint64) bool {
	return s[n/128]&(uint64(1)<<(n/2%64)) == 0
}

func (s oddSieve) isPrime(n uint64) bool {
	return n == 2 || (n%2 == 1 && s.oddPrime(n))
}

func triangle(n uint64) uint64 {
	return n * (n + 1) / 2
}

func integerSqrt(n uint64) uint64 {
	r := uint64(math.Sqrt(float64(n)))
	for r*r > n {
		r--
	}
	for (r+1)*(r+1) <= n {
		r++
	}
	return r
}

type primeField struct {
	p, reciprocal uint64
}

func newPrimeField(p uint64) primeField {
	return primeField{p: p, reciprocal: ^uint64(0) / p}
}

// For the odd prime p, reciprocal = floor(2^64 / p). For a 64-bit
// product, the approximate quotient falls short by at most one.
func (f primeField) mul(x, y uint64) uint64 {
	product := x * y
	q, _ := bits.Mul64(product, f.reciprocal)
	r := product - q*f.p
	if r >= f.p {
		r -= f.p
	}
	return r
}

func (f primeField) pow(x, e uint64) uint64 {
	r := uint64(1)
	for e != 0 {
		if e&1 == 1 {
			r = f.mul(r, x)
		}
		x = f.mul(x, x)
		e >>= 1
	}
	return r
}

func jacobi(a, n uint64) int {
	sign := 1
	for a != 0 {
		e := bits.TrailingZeros64(a)
		a >>= e
		if e%2 == 1 && (n%8 == 3 || n%8 == 5) {
			sign = -sign
		}
		if a%4 == 3 && n%4 == 3 {
			sign = -sign
		}
		a, n = n%a, a
	}
	if n != 1 {
		return 0
	}
	return sign
}

func (f primeField) sqrt(a uint64) (uint64, bool) {
	p := f.p
	if a == 0 {
		return 0, true
	}
	if p%4 == 3 {
		r := f.pow(a, (p+1)/4)
		return r, f.mul(r, r) == a
	}
	if p%8 == 5 {
		r := f.pow(a, (p+3)/8)
		switch f.mul(r, r) {
		case a:
			return r, true
		case p - a:
			return f.mul(r, f.pow(2, (p-1)/4)), true
		default:
			return 0, false
		}
	}
	if jacobi(a, p) != 1 {
		return 0, false
	}
	e := bits.TrailingZeros64(p - 1)
	q := (p - 1) >> e
	z := uint64(3)
	for jacobi(z, p) != -1 {
		z++
	}
	c := f.pow(z, q)
	v := f.pow(a, (q-1)/2)
	r := f.mul(a, v)
	t := f.mul(r, v)
	for t != 1 {
		i := 1
		for u := f.mul(t, t); u != 1; u = f.mul(u, u) {
			i++
			if i >= e {
				panic("invalid Tonelli–Shanks state")
			}
		}
		s := f.pow(c, 1<<(e-i-1))
		r = f.mul(r, s)
		c = f.mul(s, s)
		t = f.mul(t, c)
		e = i
	}
	return r, true
}

type state struct {
	p, y, b, u uint64
}

func (s state) window() (uint64, uint64) {
	return (2*s.u + 2*s.b) / (2*s.b + 1), 2 * s.u / (s.b + 1)
}

func (s state) survivors() []uint64 {
	p := s.p
	lo, hi := s.window()
	if lo > hi {
		return nil
	}
	if lo == 0 || hi >= p {
		panic("the window must be inside (0,p)")
	}
	f := newPrimeField(p)
	delta := 8*s.y + 1
	r, ok := f.sqrt(delta % p)
	if !ok {
		return nil
	}
	if f.mul(r, r) != delta%p {
		panic("invalid modular square root")
	}
	if 4*s.b+2 < p {
		// Each admissible J-h is positive and below p/2. Only the
		// smaller root can be J-h. The equation h(h+r)=2U is exact.
		r = min(r, p-r)
		if r == 0 {
			return nil
		}
		rad := r*r + 8*s.u
		q := integerSqrt(rad)
		if q*q != rad || (q-r)%2 != 0 {
			return nil
		}
		h := (q - r) / 2
		if lo <= h && h <= hi {
			return []uint64{h}
		}
		return nil
	}

	// Both signs can be present at small p. List both magnitudes
	// of half-sums modulo p and check each divisor in the window.
	delta2 := (delta + 8*s.u) % p
	v, ok := f.sqrt(delta2)
	if !ok {
		return nil
	}
	if f.mul(v, v) != delta2 {
		panic("invalid modular square root")
	}
	var result []uint64
	for _, x := range [2]uint64{r, (p - r) % p} {
		for _, z := range [2]uint64{v, (p - v) % p} {
			h := f.mul((z+p-x)%p, (p+1)/2)
			if h < lo || h > hi || 2*s.u%h != 0 {
				continue
			}
			seen := false
			for _, previous := range result {
				seen = seen || previous == h
			}
			if !seen {
				result = append(result, h)
			}
		}
	}
	return result
}

func (s state) printAnchor(label string, n, count uint64) {
	fmt.Printf("%s n=%d pi=%d P=%d last=%d B=%d U=%d C=%d\n",
		label, n, count, s.y, s.p, s.b, s.u, triangle(s.b)-s.u)
}

func main() {
	low := flag.Uint64("low", 33_554_432, "exclude primes up to this starting point")
	limit := flag.Uint64("limit", maxLimit, "inclusive upper bound")
	stop := flag.Bool("stop", false, "stop at the first false survivor with opposite parities")
	flag.Parse()
	if *limit < 8 || *limit > maxLimit || *low < 2 || *low >= *limit {
		fmt.Fprintln(os.Stderr, "require 2 <= low < limit <= 1,000,000,000 and limit >= 8")
		os.Exit(2)
	}

	started := time.Now()
	sieve := newOddSieve(*limit)
	var s state
	s.p, s.y = 2, 2
	count := uint64(1)
	advanceB := func() {
		for triangle(s.b)-s.u < s.y {
			s.b++
			if s.b > *limit {
				panic("nonprime prefix endpoint outside the sieve")
			}
			if sieve.isPrime(s.b) {
				s.u += s.b
			}
		}
		if triangle(s.b)-s.u-s.y >= s.b {
			panic("invalid nonprime prefix bracket")
		}
	}
	anchorPrinted := false
	falseCount, parityFalseCount, exactCount := 0, 0, 0
	windowCount, fastCount := uint64(0), uint64(0)
	threshold := *low + 50_000_000
	for i, block := range sieve {
		for available := ^block; available != 0; available &= available - 1 {
			p := 128*uint64(i) + 2*uint64(bits.TrailingZeros64(available)) + 1
			if p > *low && !anchorPrinted {
				advanceB()
				s.printAnchor("start", *low, count)
				anchorPrinted = true
			}
			if p > *limit {
				s.printAnchor("end", *limit, count)
				fmt.Printf("counts tested=%d fast=%d survivors=%d false=%d parity_false=%d exact=%d seconds=%.3f\n",
					windowCount, fastCount, falseCount+exactCount, falseCount, parityFalseCount, exactCount, time.Since(started).Seconds())
				return
			}
			s.p = p
			s.y += p
			count++
			if p <= *low {
				continue
			}
			advanceB()
			windowCount++
			if 4*s.b+2 < p {
				fastCount++
			}
			for _, h := range s.survivors() {
				j := 2 * s.u / h
				r := j - h
				errorTerm := int64(r*r) - int64(8*s.y+1)
				if h*j != 2*s.u || errorTerm%int64(p) != 0 {
					panic("invalid divisor or modular difference")
				}
				t := (integerSqrt(8*s.y+1) - 1) / 2
				if triangle(t) < s.y {
					t++
				}
				eT, eC := triangle(t)-s.y, triangle(s.b)-s.u-s.y
				parityOK := r%2 == 1
				isExact := eT == 0 && eC == 0
				if isExact != (errorTerm == 0) {
					panic("the exact checks disagree")
				}
				fmt.Printf("hit p=%d Y=%d B=%d U=%d t=%d h=%d J=%d root=%d error=%d quotient=%d eT=%d eC=%d parity=%t exact=%t\n",
					p, s.y, s.b, s.u, t, h, j, r, errorTerm, errorTerm/int64(p), eT, eC, parityOK, isExact)
				if isExact {
					exactCount++
				} else {
					falseCount++
					if parityOK {
						parityFalseCount++
						if *stop {
							s.printAnchor("stopped", p, count)
							fmt.Printf("counts tested=%d fast=%d survivors=%d false=%d parity_false=%d exact=%d seconds=%.3f\n",
								windowCount, fastCount, falseCount+exactCount, falseCount, parityFalseCount, exactCount, time.Since(started).Seconds())
							return
						}
					}
				}
			}
			if p >= threshold {
				s.printAnchor("progress", p, count)
				fmt.Printf("processed=%d seconds=%.3f\n", windowCount, time.Since(started).Seconds())
				threshold += 50_000_000
			}
		}
	}
	panic("sieve exhausted before the requested upper bound")
}
