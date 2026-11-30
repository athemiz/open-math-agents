package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"math/bits"
	"os"
	"sync"
)

const (
	labelScale = uint64(100_000_000_000)
	labelLo    = uint64(1_735_324)
	labelHi    = uint64(2_167_360)
	maxCenter  = uint64(2_000_000_000)
)

var (
	pellLo  = mul(100_683_000, 1_000_000_000_000_000_000)
	pellHi  = mul(100_683_100, 1_000_000_000_000_000_000)
	twiceLo = mul(2*2_656_318_684_147, 10_000_000_000_000_000)
	twiceHi = mul(2*2_656_319_920_115, 10_000_000_000_000_000)
)

type wide struct{ hi, lo uint64 }

func mul(a, b uint64) wide {
	hi, lo := bits.Mul64(a, b)
	return wide{hi, lo}
}

func mul3(a, b, c uint64) wide {
	// The supported search bounds keep the full product below 2^128.
	x := mul(a, b)
	y := mul(x.lo, c)
	y.hi += x.hi * c
	return y
}

func (a wide) less(b wide) bool {
	return a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)
}

func (a wide) sub(b wide) wide {
	lo, borrow := bits.Sub64(a.lo, b.lo, 0)
	hi, _ := bits.Sub64(a.hi, b.hi, borrow)
	return wide{hi, lo}
}

func (a wide) quotient(b uint64) uint64 {
	if a.hi == 0 {
		return a.lo / b
	}
	q, _ := bits.Div64(a.hi, a.lo, b)
	return q
}

func (a wide) float() float64 {
	return math.Ldexp(float64(a.hi), 64) + float64(a.lo)
}

func floorSqrtRatio(a wide, b uint64) uint64 {
	r := uint64(math.Sqrt(a.float() / float64(b)))
	for a.less(mul3(r, r, b)) {
		r--
	}
	for !a.less(mul3(r+1, r+1, b)) {
		r++
	}
	return r
}

func gcd(a, b uint64) uint64 {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func mod(a, m int64) int64 {
	a %= m
	if a < 0 {
		a += m
	}
	return a
}

type hit struct {
	P    uint64 `json:"P"`
	Q    uint64 `json:"Q"`
	A0   uint64 `json:"a0"`
	B0   uint64 `json:"b0"`
	Sign int    `json:"sign"`
}

type result struct {
	C         uint64 `json:"c"`
	Modular   uint64 `json:"modular"`
	Primitive uint64 `json:"primitive"`
	Steps     uint64 `json:"cf_steps"`
	Direct    uint64 `json:"direct_steps,omitempty"`
	Hits      []hit  `json:"hits"`
}

func (out *result) pell(p, q, cp, cq uint64) {
	c := out.C
	d1, d2 := p/cp, q/cq
	d := d1 * d2
	scaled := mul(d, 961)
	root := floorSqrtRatio(scaled, 1)
	if mul(root, root) == scaled {
		return
	}
	// These endpoints bound c*P*a0^2. Include any exact equality.
	boundLo := floorSqrtRatio(pellLo, c*p)
	if mul3(boundLo, boundLo, c*p).less(pellLo) {
		boundLo++
	}
	boundHi := floorSqrtRatio(pellHi, c*p)
	denominator := d1
	if c%31 != 0 {
		denominator *= 961
	}
	shift := uint64(0)
	aOld, a := uint64(1), uint64(0)
	bOld, b := uint64(0), uint64(1)
	for {
		k := (root + shift) / denominator
		out.Steps++
		high, low := bits.Mul64(k, a)
		next, carry := bits.Add64(low, aOld, 0)
		if high != 0 || carry != 0 || next > boundHi {
			return
		}
		aOld, a = a, next
		bOld, b = b, k*b+bOld
		if a >= boundLo && a%2 != 0 && b%2 != 0 {
			positive := mul3(c*q, a, a)
			negative := mul3((62/c)*p, b, b)
			sign := 1
			if positive.less(negative) {
				positive, negative = negative, positive
				sign = -1
			}
			if positive.sub(negative) == (wide{lo: 16}) && gcd(d, a) == 1 && gcd(d, b) == 1 {
				twiceHeight := mul3(a, b, p+q).sub(wide{lo: 1})
				if !twiceHeight.less(twiceLo) && !twiceHi.less(twiceHeight) {
					out.Hits = append(out.Hits, hit{p, q, a, b, sign})
				}
			}
		}
		shift = k*denominator - shift
		denominator = scaled.sub(mul(shift, shift)).quotient(denominator)
	}
}

func search(c, minimum, maximum uint64) result {
	cp := uint64(1)
	if c%2 == 0 {
		cp *= 2
	}
	if c%31 != 0 {
		cp *= 31
	}
	cq := 62 / cp
	slope := int64(2320*cp - 9*cq)
	modulus := int64(72 * cq)
	common := int64(gcd(uint64(2*slope), uint64(modulus)))
	step := modulus / common
	inverse := int64(0)
	for mod(2*slope/common*inverse, step) != 1%step {
		inverse++
	}
	out := result{C: c, Hits: []hit{}}
	for label := labelLo*minimum/labelScale + 1; label <= (labelHi*maximum-1)/labelScale; label++ {
		offset := int64(label) - slope
		if offset%common != 0 {
			continue
		}
		uLo := max((minimum+cp-1)/cp, label*labelScale/(labelHi*cp)+1)
		uHi := min(maximum/cp, (label*labelScale-1)/(labelLo*cp))
		if uLo > uHi {
			continue
		}
		nLo, nHi := int64(uLo/2), int64((uHi-1)/2)
		start := nLo + mod(offset/common*inverse-nLo, step)
		for n := start; n <= nHi; n += step {
			p := cp * uint64(2*n+1)
			q := (2320*p - label) / 9
			out.Modular++
			shared := gcd(p, label)
			if shared != 1 && ((shared != 3 && shared != 9) || q%3 == 0) {
				continue
			}
			out.Primitive++
			out.pell(p, q, cp, cq)
		}
	}
	return out
}

func main() {
	minimum := flag.Uint64("min", 1, "smallest P to test, inclusive")
	maximum := flag.Uint64("max", 1_000_000, "largest P to test, inclusive")
	single := flag.Bool("single", false, "run the four classes sequentially")
	direct := flag.Bool("direct", false, "enumerate denominators directly instead of using continued fractions")
	flag.Parse()
	if *minimum == 0 || *minimum > *maximum || *maximum > maxCenter {
		fmt.Fprintln(os.Stderr, "require 1 <= min <= max <= 2000000000")
		os.Exit(2)
	}
	traverse := search
	if *direct {
		if *maximum > directMax {
			fmt.Fprintln(os.Stderr, "direct method requires max <= 50000000")
			os.Exit(2)
		}
		traverse = searchDirect
	}
	classes := [...]uint64{1, 2, 31, 62}
	rows := make([]result, len(classes))
	var group sync.WaitGroup
	for i, c := range classes {
		if *single {
			rows[i] = traverse(c, *minimum, *maximum)
			continue
		}
		group.Add(1)
		go func(index int, class uint64) {
			defer group.Done()
			rows[index] = traverse(class, *minimum, *maximum)
		}(i, c)
	}
	group.Wait()
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(rows); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
