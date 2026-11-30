package main

import "math/bits"

const directMax = uint64(50_000_000)

var (
	directLo = mul(100_682_900, 1_000_000_000_000_000_000)
	directHi = mul(100_683_200, 1_000_000_000_000_000_000)
)

func (a wide) add(b wide) wide {
	lo, carry := bits.Add64(a.lo, b.lo, 0)
	hi, _ := bits.Add64(a.hi, b.hi, carry)
	return wide{hi, lo}
}

func (a wide) divide(b uint64) wide {
	hi, rem := a.hi/b, a.hi%b
	lo, _ := bits.Div64(rem, a.lo, b)
	return wide{hi, lo}
}

func addMod(a, b, modulus uint64) uint64 {
	sum := a + b
	if sum >= modulus {
		sum -= modulus
	}
	return sum
}

func (out *result) direct(p, q uint64) {
	c := out.C
	multiple := c * p
	aLo := floorSqrtRatio(directLo, multiple)
	if mul3(aLo, aLo, multiple).less(directLo) {
		aLo++
	}
	aLo |= 1
	aHi := floorSqrtRatio(directHi, multiple)
	if aLo > aHi {
		return
	}
	out.Direct += (aHi-aLo)/2 + 1

	// A step of two in a0 advances both the residue and its first difference.
	coefficient := c * q / 2
	modulus := (62 / c) * p / 2
	left := coefficient % modulus
	a := aLo % modulus
	residue := ((left * a) % modulus * a) % modulus
	delta := (4 * left * (a + 1)) % modulus
	deltaStep := (8 * left) % modulus
	d := p * q / 62
	for a0 := aLo; a0 <= aHi; a0 += 2 {
		if residue == 8 || residue == modulus-8 {
			term := mul3(coefficient, a0, a0)
			sign := 1
			if residue == 8 {
				term = term.sub(wide{lo: 8})
			} else {
				term = term.add(wide{lo: 8})
				sign = -1
			}
			bSquare := term.divide(modulus)
			b0 := floorSqrtRatio(bSquare, 1)
			if b0%2 != 0 && mul(b0, b0) == bSquare && gcd(d, a0) == 1 && gcd(d, b0) == 1 {
				twiceHeight := mul3(a0, b0, p+q).sub(wide{lo: 1})
				if !twiceHeight.less(twiceLo) && !twiceHi.less(twiceHeight) {
					out.Hits = append(out.Hits, hit{p, q, a0, b0, sign})
				}
			}
		}
		residue = addMod(residue, delta, modulus)
		delta = addMod(delta, deltaStep, modulus)
	}
}

func searchDirect(c, minimum, maximum uint64) result {
	// Enumerate P directly, using the allowed residue of Q mod 8*C_Q.
	cp := c
	if c%31 == 0 {
		cp /= 31
	} else {
		cp *= 31
	}
	cq := 62 / cp
	out := result{C: c, Hits: []hit{}}
	ratioFracLo, ratioFracHi := uint64(77_777_536_960), uint64(77_777_584_964)
	for u := ((minimum + cp - 1) / cp) | 1; u <= maximum/cp; u += 2 {
		p := cp * u
		qLo := 257*p + ratioFracLo*p/labelScale + 1
		qHi := 257*p + (ratioFracHi*p-1)/labelScale
		step := 8 * cq
		residue := (u % 8) * cq
		qFirst := qLo + (residue+step-qLo%step)%step
		for q := qFirst; q <= qHi; q += step {
			out.Modular++
			if gcd(p, q) == 1 {
				out.Primitive++
				out.direct(p, q)
			}
		}
	}
	return out
}
