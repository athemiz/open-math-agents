// An integer scan of the exceptional determinant, with certified height cells.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"sort"
	"sync"
)

type bounds128 struct{ hi, lo uint64 }

type cell struct{ lo, hi bounds128 }

type parameters struct {
	Scale     uint64     `json:"scale"`
	WLow      uint64     `json:"w_low"`
	WHigh     uint64     `json:"w_high"`
	CellWidth uint64     `json:"cell_width"`
	MinP      uint64     `json:"min_p"`
	RawCells  [][]string `json:"h_intervals"`
	Limits    []uint64   `json:"limits"`
	cells     []cell
	direct    bool
}

type task struct{ c, first, stop uint64 }

type candidate struct {
	C    uint64 `json:"c"`
	A    uint64 `json:"a0"`
	B    uint64 `json:"b0"`
	Sign int64  `json:"sign"`
	P    uint64 `json:"p"`
	Q    string `json:"q"`
	M    string `json:"m"`
}

type rejection struct {
	C      uint64 `json:"c"`
	A      uint64 `json:"a0"`
	B      uint64 `json:"b0"`
	Sign   int64  `json:"sign"`
	P      uint64 `json:"p"`
	Q      string `json:"q"`
	Reason string `json:"reason"`
}

type result struct {
	Denominators uint64      `json:"denominators"`
	Pairs        uint64      `json:"odd_pairs"`
	ByHeight     uint64      `json:"nonempty_integer_height"`
	Inverses     uint64      `json:"coprime_after_height"`
	Progression  uint64      `json:"progression_points"`
	Slow         [][3]uint64 `json:"needs_big_integer_replay"`
	Candidates   []candidate `json:"candidates"`
	Rejected     []rejection `json:"rejected_progression_points"`
}

func read128(s string) bounds128 {
	n, ok := new(big.Int).SetString(s, 10)
	if !ok || n.Sign() < 0 || n.BitLen() > 128 {
		panic("invalid 128-bit integer")
	}
	lo := n.Uint64()
	return bounds128{n.Rsh(n, 64).Uint64(), lo}
}

func modmul(a, b, m uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, rem := bits.Div64(hi, lo, m)
	return rem
}

// Intermediate coefficients have magnitude at most m; m is below 2^62.
func inverse(a, m uint64) (uint64, bool) {
	oldR, r := int64(m), int64(a)
	oldT, t := int64(0), int64(1)
	for r != 0 {
		q := oldR / r
		oldR, r = r, oldR-q*r
		oldT, t = t, oldT-q*t
	}
	if oldR != 1 {
		return 0, false
	}
	if oldT < 0 {
		oldT += int64(m)
	}
	return uint64(oldT), true
}

type floorLine struct{ value, remainder, step, residue, denominator uint64 }

func newLine(a, slope, scale uint64, strict bool) floorLine {
	hi, lo := bits.Mul64(a, slope)
	lo, carry := bits.Sub64(lo, scale, 0)
	hi, _ = bits.Sub64(hi, 0, carry)
	if strict {
		lo, carry = bits.Sub64(lo, 1, 0)
		hi, _ = bits.Sub64(hi, 0, carry)
	}
	value, rem := bits.Div64(hi, lo, 2*scale)
	return floorLine{value, rem, slope / scale, 2 * (slope % scale), 2 * scale}
}

func (line *floorLine) next() {
	line.value += line.step
	line.remainder += line.residue
	if line.remainder >= line.denominator {
		line.remainder -= line.denominator
		line.value++
	}
}

func collect(out *result, c, a, b, r, p uint64, sign int64) {
	out.Progression++
	var s, pi, q, m, tmp, modulus big.Int
	s.SetUint64(b)
	s.Mul(&s, &s)
	s.Mul(&s, tmp.SetUint64(62/c))
	pi.SetUint64(p)
	q.Mul(&s, &pi)
	q.Add(&q, tmp.SetInt64(16*sign))
	q.QuoRem(&q, tmp.SetUint64(r), &modulus)
	if modulus.Sign() != 0 {
		panic("determinant congruence")
	}
	reject := func(reason string) {
		out.Rejected = append(out.Rejected, rejection{c, a, b, sign, p, q.String(), reason})
	}
	if pi.Bit(0) == q.Bit(0) {
		reject("parity")
		return
	}
	m.Mul(&s, &q)
	m.Sub(&m, tmp.Mul(tmp.SetUint64(r), &pi))
	m.QuoRem(&m, tmp.SetInt64(31), &modulus)
	if modulus.Sign() != 0 || m.Sign() <= 0 || m.Bit(0) == 0 {
		reject("terminal_divisibility")
		return
	}
	var d big.Int
	d.Mul(&pi, &q)
	d.QuoRem(&d, tmp.SetInt64(62), &modulus)
	if modulus.Sign() != 0 || d.Uint64()&7 != 1 {
		reject("common_divisor_mod_8")
		return
	}
	modulus.GCD(nil, nil, &d, tmp.SetUint64(a*b))
	if modulus.Uint64() != 1 {
		reject("common_divisor_coprimality")
		return
	}
	out.Candidates = append(out.Candidates, candidate{c, a, b, sign, p, q.String(), m.String()})
}

func runTask(p parameters, job task) result {
	out := result{}
	c := job.c
	lower := newLine(job.first, c*p.WLow, p.Scale, true)
	upper := newLine(job.first, c*p.WHigh, p.Scale, false)
	for a := job.first; a <= job.stop; a += 2 {
		out.Denominators++
		if p.direct {
			lower = newLine(a, c*p.WLow, p.Scale, true)
			upper = newLine(a, c*p.WHigh, p.Scale, false)
		}
		for j := lower.value + 1; j <= upper.value; j++ {
			out.Pairs++
			b := 2*j + 1
			g := a * b
			baseHi, baseLo := bits.Mul64(a, c*p.WLow)
			endHi, endLo := bits.Mul64(b, p.Scale)
			delta, carry := bits.Sub64(endLo, baseLo, 0)
			hi, borrow := bits.Sub64(endHi, baseHi, carry)
			if hi != 0 || borrow != 0 {
				panic("ratio offset exceeds uint64")
			}
			index := delta / (a * c * p.CellWidth)
			if index == uint64(len(p.cells)) {
				index--
			}
			window := p.cells[index]
			if window.hi.hi == 0 && window.hi.lo == 0 {
				continue
			}
			if g <= window.hi.hi {
				out.Slow = append(out.Slow, [3]uint64{c, a, b})
				continue
			}
			lo, rem := bits.Div64(window.lo.hi, window.lo.lo, g)
			if rem != 0 {
				lo++
			}
			lo = max(lo, p.MinP)
			hi, _ = bits.Div64(window.hi.hi, window.hi.lo, g)
			if lo > hi {
				continue
			}
			out.ByHeight++
			r := c * a * a
			s := modmul(modmul(b%r, b%r, r), (62/c)%r, r)
			sInv, ok := inverse(s, r)
			if !ok {
				continue
			}
			out.Inverses++
			base := modmul(16%r, sInv, r)
			for _, sign := range []int64{-1, 1} {
				res := base
				if sign > 0 && res != 0 {
					res = r - res
				}
				diff := (res + r - lo%r) % r
				if diff > hi-lo {
					continue
				}
				for p0 := lo + diff; ; p0 += r {
					collect(&out, c, a, b, r, p0, sign)
					if hi-p0 < r {
						break
					}
				}
			}
		}
		lower.next()
		upper.next()
	}
	return out
}

func main() {
	path := flag.String("cells", "cells.json", "certified height cells")
	limit := flag.Uint64("max-a0", 0, "optional root limit for a pilot")
	minA := flag.Uint64("min-a0", 1, "optional first root for a pilot")
	workers := flag.Int("workers", 4, "parallel workers")
	direct := flag.Bool("direct", false, "compute both floor bounds afresh for each root")
	flag.Parse()
	if *workers < 1 || *minA < 1 {
		panic("invalid workers or first root")
	}
	file, err := os.Open(*path)
	if err != nil {
		panic(err)
	}
	defer file.Close()
	var cfg parameters
	if err = json.NewDecoder(file).Decode(&cfg); err != nil {
		panic(err)
	}
	cfg.direct = *direct
	if cfg.Scale == 0 || cfg.CellWidth == 0 || len(cfg.RawCells) == 0 || len(cfg.Limits) != 4 {
		panic("invalid cell configuration")
	}
	for _, row := range cfg.RawCells {
		if row == nil {
			cfg.cells = append(cfg.cells, cell{})
			continue
		}
		cfg.cells = append(cfg.cells, cell{read128(row[0]), read128(row[1])})
	}
	var cases [][2]uint64
	for i, c := range []uint64{1, 2, 31, 62} {
		end := cfg.Limits[i]
		if *limit > 0 {
			end = min(end, *limit)
		}
		if hi, lo := bits.Mul64(c*end, end); hi != 0 || lo >= 1<<62 {
			panic("root bound overflows inverse")
		}
		if hi, _ := bits.Mul64(c*end, cfg.WHigh-cfg.WLow); hi != 0 {
			panic("ratio offset bound overflows")
		}
		if hi, _ := bits.Mul64(c*end, cfg.CellWidth); hi != 0 {
			panic("cell index bound overflows")
		}
		bMax := 2*newLine(end, c*cfg.WHigh, cfg.Scale, false).value + 1
		if hi, _ := bits.Mul64(bMax, end); hi != 0 {
			panic("g bound overflows")
		}
		cases = append(cases, [2]uint64{c, end})
	}
	jobs, results := make(chan task), make(chan result, *workers)
	var wg sync.WaitGroup
	for i := 0; i < *workers; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for job := range jobs {
				results <- runTask(cfg, job)
			}
		}()
	}
	go func() {
		defer close(jobs)
		for _, row := range cases {
			for a := *minA | 1; a <= row[1]; a += 200000 {
				jobs <- task{row[0], a, min(row[1], a+199998)}
			}
		}
	}()
	go func() { wg.Wait(); close(results) }()
	final := result{Slow: [][3]uint64{}, Candidates: []candidate{}, Rejected: []rejection{}}
	for part := range results {
		final.Denominators += part.Denominators
		final.Pairs += part.Pairs
		final.ByHeight += part.ByHeight
		final.Inverses += part.Inverses
		final.Progression += part.Progression
		final.Slow = append(final.Slow, part.Slow...)
		final.Candidates = append(final.Candidates, part.Candidates...)
		final.Rejected = append(final.Rejected, part.Rejected...)
	}
	sort.Slice(final.Candidates, func(i, j int) bool {
		a, b := final.Candidates[i], final.Candidates[j]
		if a.C != b.C {
			return a.C < b.C
		}
		if a.A != b.A {
			return a.A < b.A
		}
		if a.B != b.B {
			return a.B < b.B
		}
		if a.Sign != b.Sign {
			return a.Sign < b.Sign
		}
		return a.P < b.P
	})
	sort.Slice(final.Rejected, func(i, j int) bool {
		a, b := final.Rejected[i], final.Rejected[j]
		if a.C != b.C {
			return a.C < b.C
		}
		if a.A != b.A {
			return a.A < b.A
		}
		if a.B != b.B {
			return a.B < b.B
		}
		if a.Sign != b.Sign {
			return a.Sign < b.Sign
		}
		return a.P < b.P
	})
	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	if err = enc.Encode(final); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
