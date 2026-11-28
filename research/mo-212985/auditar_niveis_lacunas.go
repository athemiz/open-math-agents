// Contagem independente de níveis inteiros de Phi em lacunas primas.
// Windows amd64, usando a interface C de libprimesieve.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"os"
	"path/filepath"
	"runtime"
	"syscall"
	"unsafe"
)

type wide struct{ hi, lo uint64 }

func product(a, b uint64) wide {
	hi, lo := bits.Mul64(a, b)
	return wide{hi, lo}
}

func (a wide) add(b wide) wide {
	lo, carry := bits.Add64(a.lo, b.lo, 0)
	hi, overflow := bits.Add64(a.hi, b.hi, carry)
	if overflow != 0 {
		panic("uint128 overflow")
	}
	return wide{hi, lo}
}

func (a wide) cmp(b wide) int {
	if a == b {
		return 0
	}
	if a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo) {
		return -1
	}
	return 1
}

func (a wide) rem(d uint64) uint64 {
	_, r := bits.Div64(a.hi%d, a.lo, d)
	return r
}

func (a wide) float() float64 {
	return math.Ldexp(float64(a.hi), 64) + float64(a.lo)
}

func (a wide) big() *big.Int {
	return new(big.Int).Or(new(big.Int).Lsh(new(big.Int).SetUint64(a.hi), 64), new(big.Int).SetUint64(a.lo))
}

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

// ceilHeight returns ceil(h(x)), where h(x)(2x+1-h(x)) = 2P(r)
// and h(x) is the smaller root. A stable floating-point estimate only
// seeds the comparisons. Both sides and both boundary conventions are
// checked in integers.
func ceilHeight(x uint64, twiceSum wide, twiceSumFloat float64) uint64 {
	axis := 2*x + 1
	a := float64(axis)
	h := uint64((2 * twiceSumFloat) / (a + math.Sqrt(a*a-4*twiceSumFloat)))
	if h > x {
		panic("initial root outside the increasing branch")
	}
	compare := func(y uint64) int { return product(y, axis-y).cmp(twiceSum) }
	c := compare(h)
	for c > 0 && h != 0 {
		h--
		c = compare(h)
	}
	for h < x {
		next := compare(h + 1)
		if next > 0 {
			break
		}
		h++
		c = next
	}
	if h == x && c < 0 {
		panic("root outside the increasing branch")
	}
	if c == 0 {
		return h
	}
	return h + 1
}

type witness struct {
	Level       uint64 `json:"level"`
	H           uint64 `json:"h"`
	R           uint64 `json:"r"`
	S           uint64 `json:"s"`
	PiR         uint64 `json:"pi_r"`
	PR          string `json:"P_r"`
	Numerator   string `json:"b_numerator"`
	Denominator uint64 `json:"b_denominator"`
	Height      string `json:"Y"`
	HeightDenom string `json:"Y_denominator"`
}

func makeWitness(r, s, count, h uint64, sum, rawNumerator wide, rawDenom uint64) witness {
	coordinate := new(big.Rat).SetFrac(rawNumerator.big(), new(big.Int).SetUint64(rawDenom))
	denominator := coordinate.Denom().Uint64()
	next := new(big.Rat).Add(coordinate, big.NewRat(1, 1))
	y := new(big.Rat).Quo(new(big.Rat).Mul(coordinate, next), big.NewRat(2, 1))
	y.Sub(y, new(big.Rat).SetInt(sum.big()))
	d := new(big.Int).SetUint64(denominator)
	checkDenom := new(big.Int).Mul(d, d)
	if denominator%2 == 0 {
		checkDenom.Lsh(checkDenom, 1)
	}
	if checkDenom.Cmp(y.Denom()) != 0 {
		panic("unexpected denominator of Y")
	}
	return witness{
		Level: count - h, H: h, R: r, S: s, PiR: count, PR: sum.big().String(),
		Numerator: coordinate.Num().String(), Denominator: denominator,
		Height: y.RatString(), HeightDenom: y.Denom().String(),
	}
}

type result struct {
	Start               uint64            `json:"start_exclusive"`
	End                 uint64            `json:"end_inclusive"`
	Primes              uint64            `json:"primes_in_interval"`
	StartPredecessor    uint64            `json:"prime_preceding_start"`
	EndSuccessor        uint64            `json:"prime_following_end"`
	PrimeCountAtEnd     uint64            `json:"prime_count_at_end"`
	PrimeSumAtEnd       string            `json:"prime_sum_at_end"`
	Levels              uint64            `json:"levels"`
	FirstLevel          uint64            `json:"first_level"`
	LastLevel           uint64            `json:"last_level"`
	GapCounts           map[uint64]uint64 `json:"gaps_by_number_of_levels"`
	MinimumDenominator  uint64            `json:"minimum_b_denominator"`
	MinimumFrequency    uint64            `json:"minimum_b_denominator_frequency"`
	Minimizers          []witness         `json:"minimum_b_denominator_witnesses"`
	CountsByDenominator [4]uint64         `json:"b_denominator_counts_at_most_1_1e6_1e7_1e8"`
}

func main() {
	start := flag.Uint64("start", 36_000_000_000_000, "exclusive lower endpoint")
	stop := flag.Uint64("end", 36_001_000_000_000, "inclusive upper endpoint")
	anchor := flag.String("prime-sum", "21103280378519028562369405", "P(start)")
	anchorCount := flag.Uint64("prime-count", 1_192_886_020_432, "pi(start)")
	dllPath := flag.String("dll", "work/msys-crivo/ucrt64/bin/libprimesieve.dll", "path to libprimesieve")
	batch := flag.Uint64("batch", 25_000_000, "maximum batch width")
	flag.Parse()
	runtime.GOMAXPROCS(1)
	if *start >= *stop || *batch == 0 || *stop >= math.MaxUint64/2 {
		panic("invalid interval or batch width")
	}
	anchorBig, valid := new(big.Int).SetString(*anchor, 10)
	if !valid || anchorBig.Sign() <= 0 || anchorBig.BitLen() > 126 {
		panic("invalid anchor")
	}
	sum := wide{new(big.Int).Rsh(anchorBig, 64).Uint64(), anchorBig.Uint64()}
	count := *anchorCount
	resolved, err := filepath.Abs(*dllPath)
	if err != nil {
		panic(err)
	}
	library := syscall.MustLoadDLL(resolved)
	defer library.Release()
	generate := library.MustFindProc("primesieve_generate_primes")
	free := library.MustFindProc("primesieve_free")
	nth := library.MustFindProc("primesieve_nth_prime")
	library.MustFindProc("primesieve_set_num_threads").Call(1)
	// C enum UINT64_PRIMES has value 13 in libprimesieve 12.18.
	const uint64Primes = 13
	previousPointer, _, _ := nth.Call(^uintptr(0), uintptr(*start+1))
	nextPointer, _, _ := nth.Call(0, uintptr(*stop+1))
	previous, next := uint64(previousPointer), uint64(nextPointer)
	if previous == 0 || previous > *start || next <= *stop || next == math.MaxUint64 {
		panic("failed to obtain primes bracketing the interval")
	}
	answer := result{
		Start: *start, End: *stop, StartPredecessor: previous, EndSuccessor: next,
		GapCounts: make(map[uint64]uint64), MinimumDenominator: math.MaxUint64,
	}
	inspect := func(r, s uint64) {
		left, right := max(*start, r), min(*stop, s-1)
		if left >= right {
			return
		}
		twice := sum.add(sum)
		twiceFloat := twice.float()
		// b* belongs to (left,right], and the smaller h-root decreases in x.
		lo, hiExclusive := ceilHeight(right, twice, twiceFloat), ceilHeight(left, twice, twiceFloat)
		if lo > hiExclusive {
			panic("endpoint roots have the wrong order")
		}
		answer.GapCounts[hiExclusive-lo]++
		for i := hiExclusive; i > lo; i-- {
			h := i - 1
			level := count - h
			if answer.Levels > 0 && level != answer.LastLevel+1 {
				panic(fmt.Sprintf("levels are not consecutive: %d after %d (gap %d,%d)", level, answer.LastLevel, r, s))
			}
			if answer.Levels == 0 {
				answer.FirstLevel = level
			}
			answer.LastLevel = level
			answer.Levels++
			numerator, denominator := twice.add(product(h, h-1)), 2*h
			d := denominator / gcd(denominator, numerator.rem(denominator))
			for j, bound := range [...]uint64{1, 1_000_000, 10_000_000, 100_000_000} {
				if d <= bound {
					answer.CountsByDenominator[j]++
				}
			}
			if d < answer.MinimumDenominator {
				answer.MinimumDenominator = d
				answer.MinimumFrequency = 0
				answer.Minimizers = answer.Minimizers[:0]
			}
			if d == answer.MinimumDenominator {
				answer.MinimumFrequency++
				answer.Minimizers = append(answer.Minimizers, makeWitness(r, s, count, h, sum, numerator, denominator))
			}
		}
	}
	r := previous
	for left := *start + 1; left <= *stop; {
		right := left + min(*batch-1, *stop-left)
		var numPrimes uintptr
		ptr, _, _ := generate.Call(uintptr(left), uintptr(right), uintptr(unsafe.Pointer(&numPrimes)), uint64Primes)
		if ptr == 0 {
			panic(fmt.Sprintf("failed to generate primes in batch %d to %d", left, right))
		}
		for _, s := range unsafe.Slice((*uint64)(unsafe.Pointer(ptr)), int(numPrimes)) {
			inspect(r, s)
			r = s
			count++
			sum = sum.add(wide{lo: s})
		}
		free.Call(ptr)
		left = right + 1
	}
	inspect(r, next)
	answer.Primes = count - *anchorCount
	answer.PrimeCountAtEnd = count
	answer.PrimeSumAtEnd = sum.big().String()
	out := json.NewEncoder(os.Stdout)
	out.SetIndent("", "  ")
	if err := out.Encode(answer); err != nil {
		panic(err)
	}
}
