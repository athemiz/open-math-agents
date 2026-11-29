// Enumerate small primitive lower factors for an odd product with two bases.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"math/bits"
	"os"
	"sort"
)

type uint128 struct{ hi, lo uint64 }

func product(a, b uint64) uint128 {
	hi, lo := bits.Mul64(a, b)
	return uint128{hi, lo}
}

func (a uint128) less(b uint128) bool {
	return a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)
}

func (a uint128) minus(b uint128) uint128 {
	lo, borrow := bits.Sub64(a.lo, b.lo, 0)
	hi, borrow := bits.Sub64(a.hi, b.hi, borrow)
	if borrow != 0 {
		panic("unsigned subtraction")
	}
	return uint128{hi, lo}
}

func (a uint128) times(k uint64) uint128 {
	hi, lo := bits.Mul64(a.lo, k)
	overflow, upper := bits.Mul64(a.hi, k)
	hi, carry := bits.Add64(hi, upper, 0)
	if overflow != 0 || carry != 0 {
		panic("128-bit overflow")
	}
	return uint128{hi, lo}
}

func isqrt(n uint64) uint64 {
	r := uint64(math.Sqrt(float64(n)))
	for (r+1)*(r+1) <= n {
		r++
	}
	for r*r > n {
		r--
	}
	return r
}

func smallestOddFactors(limit uint64) []uint16 {
	spf := make([]uint16, limit/2+1)
	for p := uint64(3); p*p <= limit; p += 2 {
		if spf[p/2] != 0 {
			continue
		}
		for m := p * p; m <= limit; m += p * 2 {
			if spf[m/2] == 0 {
				spf[m/2] = uint16(p)
			}
		}
	}
	return spf
}

func distinctOddFactors(n uint64, spf []uint16, out []uint64, capCount int) []uint64 {
	for n > 1 && len(out) < capCount {
		prime := uint64(spf[n/2])
		if prime == 0 {
			return append(out, n)
		}
		out = append(out, prime)
		for n%prime == 0 {
			n /= prime
		}
	}
	return out
}

func isPrimePower(n uint64, primes []uint64) bool {
	for _, prime := range primes {
		if prime*prime > n {
			break
		}
		if n%prime == 0 {
			for n%prime == 0 {
				n /= prime
			}
			return n == 1
		}
	}
	return n > 1
}

func removePrime(n, prime uint64) uint64 {
	for n%prime == 0 {
		n /= prime
	}
	return n
}

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

type shape struct {
	H     uint64 `json:"h"`
	J     uint64 `json:"J"`
	Lower uint64 `json:"D"`
	Upper uint64 `json:"E"`
	D     uint64 `json:"d"`
	S     uint64 `json:"s"`
}

type counts struct {
	H                   uint64 `json:"h"`
	LowerFactors        uint64 `json:"lower_factors"`
	LowerSparse         uint64 `json:"lower_sparse"`
	UpperPowerChoices   uint64 `json:"upper_power_choices"`
	UpperGeometry       uint64 `json:"upper_geometry"`
	FBounds             uint64 `json:"F_bounds"`
	SupportedDirections int    `json:"supported_directions"`
}

func scan(limit, h uint64, spf []uint16, smallPrimes []uint64) (counts, []shape) {
	state := counts{H: h}
	seen := make(map[shape]bool)
	first, step := 116*h+1, uint64(2)
	if h == 1 {
		// J is twice an odd integer when h=1.
		first += (2 + 4 - first%4) % 4
		step = 4
	}
	for J := first; J <= limit; J += step {
		state.LowerFactors++
		oddJ := J
		if h == 1 {
			oddJ >>= 1
		}
		var lowerBuffer [3]uint64
		lowerPrimes := distinctOddFactors(oddJ, spf, lowerBuffer[:0], 3)
		if len(lowerPrimes) > 2 {
			continue
		}
		state.LowerSparse++
		var baseBuffer [16]uint64
		bases := append(baseBuffer[:0], lowerPrimes...)
		if len(lowerPrimes) == 1 {
			// gcd(J,J-h)=1, so there are no duplicate bases here.
			bases = distinctOddFactors(J-h, spf, bases, len(baseBuffer))
		}
		J2 := J * J
		J3 := product(J2, J)
		boundF := product(J2, 21*h*uint64(bits.Len64((J-1)/h)))
		upper := J * (1 + isqrt(J/h))
		for index, q := range bases {
			newBase := index >= len(lowerPrimes)
			for power := q; power <= upper; {
				for multiplier := uint64(1); multiplier <= 2; multiplier++ {
					L := multiplier * power
					if L <= 2*J || L >= upper || !product(L, L).times(h).less(J3) {
						continue
					}
					state.UpperPowerChoices++
					for _, W := range [2]uint64{L - (J - h), L + (J - h)} {
						if W <= 2*J || W >= upper || !product(W, W).times(h).less(J3) {
							continue
						}
						D, E := min(L, W), max(L, W)
						if 2*E >= 3*D {
							continue
						}
						state.UpperGeometry++
						Fnum := product(L, W).times(16 * h)
						// log R < (7/10) ceil(log_2 R), for R=J/h.
						if !J3.less(Fnum) || boundF.less(Fnum.minus(J3).times(10)) {
							continue
						}
						state.FBounds++
						if W%2 == 0 && W%4 != 2 {
							continue
						}
						common := gcd(gcd(h, J), gcd(D, E))
						if common != 1 {
							continue
						}
						oddW := W >> bits.TrailingZeros64(W)
						for _, factor := range lowerPrimes {
							oddW = removePrime(oddW, factor)
						}
						if newBase {
							oddW = removePrime(oddW, q)
						}
						if oddW > 1 && (len(lowerPrimes) == 2 || newBase || !isPrimePower(oddW, smallPrimes)) {
							continue
						}
						seen[shape{h, J, D, E, J - h, D + E}] = true
					}
				}
				if power > upper/q {
					break
				}
				power *= q
			}
		}
	}
	rows := make([]shape, 0, len(seen))
	for row := range seen {
		rows = append(rows, row)
	}
	sort.Slice(rows, func(i, j int) bool {
		if rows[i].J != rows[j].J {
			return rows[i].J < rows[j].J
		}
		return rows[i].Lower < rows[j].Lower
	})
	state.SupportedDirections = len(rows)
	return state, rows
}

func main() {
	limit := flag.Uint64("limit", 1<<26, "largest primitive lower factor J")
	out := flag.String("out", "", "write report to this file")
	flag.Parse()
	if *limit < 233 || *limit > 1<<28 {
		panic("unsupported limit")
	}
	spf := smallestOddFactors(*limit)
	// Every upper factor is < limit^(3/2). The following integer bound
	// covers the trial division needed for the corresponding square root.
	primes := []uint64{}
	trialLimit := isqrt(*limit * (1 + isqrt(*limit)))
	for p := uint64(3); p <= trialLimit; p += 2 {
		if spf[p/2] == 0 {
			primes = append(primes, p)
		}
	}
	counts1, rows1 := scan(*limit, 1, spf, primes)
	counts2, rows2 := scan(*limit, 2, spf, primes)
	report := struct {
		Limit     uint64   `json:"J_inclusive"`
		Counts    []counts `json:"counts"`
		Survivors []shape  `json:"survivors"`
	}{*limit, []counts{counts1, counts2}, append(rows1, rows2...)}
	data, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		panic(err)
	}
	data = append(data, '\n')
	if *out != "" {
		if err := os.WriteFile(*out, data, 0644); err != nil {
			panic(err)
		}
	}
	fmt.Print(string(data))
}
