// Independent floor-based scan of triangular and nonprime prefix distances.
// Build as a single Go file for Windows amd64.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"path/filepath"
	"runtime"
	"syscall"
	"time"
	"unsafe"
)

type wide struct{ hi, lo uint64 }

func (x wide) add(n uint64) wide {
	lo, c := bits.Add64(x.lo, n, 0)
	return wide{x.hi + c, lo}
}

func (x wide) sub(y wide) wide {
	lo, c := bits.Sub64(x.lo, y.lo, 0)
	hi, underflow := bits.Sub64(x.hi, y.hi, c)
	if underflow != 0 {
		panic("negative difference")
	}
	return wide{hi, lo}
}

func (x wide) le(y wide) bool { return x.hi < y.hi || (x.hi == y.hi && x.lo <= y.lo) }

func (x wide) integer() *big.Int {
	h := new(big.Int).Lsh(new(big.Int).SetUint64(x.hi), 64)
	return h.Or(h, new(big.Int).SetUint64(x.lo))
}

func parse(value string) wide {
	x, ok := new(big.Int).SetString(value, 10)
	if !ok || x.Sign() < 0 || x.BitLen() > 128 {
		panic("invalid prefix sum")
	}
	return wide{new(big.Int).Rsh(new(big.Int).Set(x), 64).Uint64(), x.Uint64()}
}

func triangular(n uint64) wide {
	a, b := n, n+1
	if a%2 == 0 {
		a /= 2
	} else {
		b /= 2
	}
	hi, lo := bits.Mul64(a, b)
	return wide{hi, lo}
}

type sieve struct{ gen, count, free *syscall.Proc }

func (s sieve) fill(lo, hi uint64) ([]uint64, uintptr) {
	var size uintptr
	const uint64Primes = 13
	ptr, _, _ := s.gen.Call(uintptr(lo), uintptr(hi), uintptr(unsafe.Pointer(&size)), uint64Primes)
	if ptr == 0 {
		n, _, _ := s.count.Call(uintptr(lo), uintptr(hi))
		if n != 0 || size != 0 {
			panic(fmt.Sprintf("primesieve failed on [%d,%d]", lo, hi))
		}
		return nil, 0
	}
	return unsafe.Slice((*uint64)(unsafe.Pointer(ptr)), int(size)), ptr
}

type primeStream struct {
	sieve
	left, limit, width uint64
	ptr                uintptr
	buffer             []uint64
	last               uint64
}

func (s *primeStream) release() {
	if s.ptr != 0 {
		s.free.Call(s.ptr)
		s.ptr = 0
	}
}

func (s *primeStream) next() uint64 {
	for len(s.buffer) == 0 {
		s.release()
		if s.left > s.limit {
			return ^uint64(0)
		}
		right := s.left + min(s.width-1, s.limit-s.left)
		s.buffer, s.ptr = s.fill(s.left, right)
		if len(s.buffer) != 0 && (s.buffer[0] < s.left || s.buffer[len(s.buffer)-1] > right) {
			panic("lower prime outside its sieve batch")
		}
		s.left = right + 1
	}
	p := s.buffer[0]
	s.buffer = s.buffer[1:]
	if p <= s.last {
		panic("lower prime stream out of order")
	}
	s.last = p
	return p
}

type floorBand struct {
	loIndex, hiIndex uint64
	loValue, hiValue wide
}

func triangleFloor(y wide) floorBand {
	s := new(big.Int).Lsh(y.integer(), 3)
	s.Add(s, big.NewInt(1)).Sqrt(s)
	s.Sub(s, big.NewInt(1)).Rsh(s, 1)
	a := s.Uint64()
	return floorBand{a, a + 1, triangular(a), triangular(a + 1)}
}

func (t *floorBand) advanceTriangle(y wide) {
	for t.hiValue.le(y) {
		t.loIndex, t.loValue = t.hiIndex, t.hiValue
		t.hiIndex++
		t.hiValue = t.hiValue.add(t.hiIndex)
	}
}

type nonprimes struct {
	floorBand
	stream    primeStream
	nextPrime uint64
	primeSum  wide
	count     uint64
}

func (c *nonprimes) step() {
	c.loIndex, c.loValue = c.hiIndex, c.hiValue
	c.hiIndex++
	for c.hiIndex == c.nextPrime {
		c.primeSum = c.primeSum.add(c.nextPrime)
		c.count++
		c.nextPrime = c.stream.next()
		c.hiIndex++
	}
	if c.hiIndex > c.stream.limit || c.hiIndex > c.nextPrime {
		panic("nonprime stream passed its cap or skipped a prime")
	}
	c.hiValue = c.loValue.add(c.hiIndex)
}

func (c *nonprimes) advance(y wide) {
	for c.hiValue.le(y) {
		c.step()
	}
}

// Both distances to the adjacent endpoints are bounded by the width
// of this band, namely the index of its right endpoint.
func (b floorBand) gaps(y wide) (left, right uint64) {
	return y.lo - b.loValue.lo, b.hiValue.lo - y.lo
}

type witness struct {
	Prime      uint64 `json:"prime"`
	PrimeIndex uint64 `json:"prime_index"`
	Y          string `json:"prime_prefix"`
	TLeft      uint64 `json:"T_floor_index"`
	TBelow     uint64 `json:"Y_minus_T_floor"`
	TAbove     uint64 `json:"T_next_minus_Y"`
	CLeft      uint64 `json:"C_floor_index"`
	CRight     uint64 `json:"C_next_index"`
	CBelow     uint64 `json:"Y_minus_C_floor"`
	CAbove     uint64 `json:"C_next_minus_Y"`
	DT         uint64 `json:"distance_to_T"`
	DC         uint64 `json:"distance_to_C"`
	Joint      uint64 `json:"maximum_distance"`
}

type minimum struct {
	Value     uint64    `json:"value"`
	Frequency uint64    `json:"frequency"`
	Witnesses []witness `json:"witnesses"`
}

func (m *minimum) accepts(v uint64) bool { return m.Frequency == 0 || v <= m.Value }

func (m *minimum) observe(v uint64, w witness) {
	if m.Frequency == 0 || v < m.Value {
		m.Value, m.Frequency = v, 0
		m.Witnesses = m.Witnesses[:0]
	}
	if v == m.Value {
		m.Frequency++
		if len(m.Witnesses) < 16 {
			m.Witnesses = append(m.Witnesses, w)
		}
	}
}

type result struct {
	Start             uint64  `json:"start_inclusive"`
	End               uint64  `json:"target_end_inclusive"`
	Through           uint64  `json:"verified_end_inclusive"`
	Complete          bool    `json:"complete"`
	AnchorSum         string  `json:"P_start_minus_one"`
	AnchorCount       uint64  `json:"pi_start_minus_one"`
	UpperSum          string  `json:"P_at_verified_end"`
	UpperCount        uint64  `json:"pi_at_verified_end"`
	Visited           uint64  `json:"primes_in_interval"`
	FirstPrime        uint64  `json:"first_prime"`
	LastPrime         uint64  `json:"last_prime"`
	LowerAnchor       uint64  `json:"lower_anchor"`
	LowerAnchorSum    string  `json:"P_lower_anchor"`
	LowerAnchorCount  uint64  `json:"pi_lower_anchor"`
	LowerRight        uint64  `json:"last_C_right_index"`
	LowerRightSum     string  `json:"P_last_C_right_index"`
	LowerRightCount   uint64  `json:"pi_last_C_right_index"`
	UpperSieveBatch   uint64  `json:"upper_sieve_batch_width"`
	LowerSieveBatch   uint64  `json:"lower_sieve_batch_width"`
	MinimumTriangular minimum `json:"minimum_triangular_distance"`
	MinimumNonprime   minimum `json:"minimum_nonprime_distance"`
	MinimumJoint      minimum `json:"minimum_maximum_distance"`
	Elapsed           float64 `json:"elapsed_seconds"`
}

func save(path string, r result) {
	if path == "" {
		return
	}
	b, err := json.MarshalIndent(r, "", "  ")
	if err != nil {
		panic(err)
	}
	if err = os.WriteFile(path+".tmp", append(b, '\n'), 0644); err != nil {
		panic(err)
	}
	if err = os.Rename(path+".tmp", path); err != nil {
		panic(err)
	}
}

func main() {
	start := flag.Uint64("start", 201_648_873_037_097, "first upper integer (inclusive)")
	end := flag.Uint64("end", 201_678_873_037_097, "last upper integer (inclusive)")
	upperAnchor := flag.String("prime-sum", "626931566870117875357616295", "P(start-1)")
	upperCount := flag.Uint64("prime-count", 6_320_491_489_766, "pi(start-1)")
	upperEnd := flag.String("expected-prime-sum", "627115245372838337261172863", "P(end)")
	upperEndCount := flag.Uint64("expected-interval-count", 910_815_110, "upper primes in the interval")
	lowerAnchor := flag.Uint64("lower-anchor", 36_001_000_000_000, "lower endpoint with C(anchor) at or below the first upper target")
	lowerAnchorSum := flag.String("lower-prime-sum", "21104433629804421107097516", "P(lower-anchor)")
	lowerAnchorCount := flag.Uint64("lower-prime-count", 1_192_918_054_745, "pi(lower-anchor)")
	lowerEnd := flag.Uint64("expected-lower-right", 36_006_270_511_247, "last strict upper C bracket (zero disables check)")
	lowerEndSum := flag.String("expected-lower-prime-sum", "21110512691717467785294241", "P at last strict upper C bracket")
	lowerEndCount := flag.Uint64("expected-lower-prime-count", 1_193_086_900_526, "pi at last strict upper C bracket")
	upperBatch := flag.Uint64("batch", 137_000_003, "upper sieve batch width")
	lowerBatch := flag.Uint64("lower-batch", 53_000_011, "lower sieve batch width")
	dll := flag.String("dll", "work/msys-crivo/ucrt64/bin/libprimesieve.dll", "libprimesieve DLL")
	output := flag.String("output", "", "write JSON after each upper sieve batch")
	flag.Parse()
	runtime.GOMAXPROCS(1)
	if *start < 2 || *start > *end || *end > 1_000_000_000_000_000 || *lowerAnchor > 2*(*end+1) || *upperBatch == 0 || *lowerBatch == 0 {
		panic("invalid bounds")
	}
	y, u := parse(*upperAnchor), parse(*lowerAnchorSum)
	if !y.le(triangular(*start-1)) || !u.le(triangular(*lowerAnchor)) {
		panic("invalid anchor sum")
	}
	expectedY, expectedU := parse(*upperEnd), parse(*lowerEndSum)
	path, err := filepath.Abs(*dll)
	if err != nil {
		panic(err)
	}
	lib := syscall.MustLoadDLL(path)
	defer lib.Release()
	lib.MustFindProc("primesieve_set_num_threads").Call(1)
	s := sieve{lib.MustFindProc("primesieve_generate_primes"), lib.MustFindProc("primesieve_count_primes"), lib.MustFindProc("primesieve_free")}
	c := nonprimes{
		floorBand: floorBand{hiIndex: *lowerAnchor, hiValue: triangular(*lowerAnchor).sub(u)},
		stream:    primeStream{sieve: s, left: *lowerAnchor + 1, limit: 2 * (*end + 1), width: *lowerBatch, last: *lowerAnchor},
		primeSum:  u, count: *lowerAnchorCount,
	}
	defer c.stream.release()
	c.nextPrime = c.stream.next()
	c.step()
	t := triangleFloor(y)
	r := result{Start: *start, End: *end, Through: *start - 1, AnchorSum: *upperAnchor, AnchorCount: *upperCount,
		LowerAnchor: *lowerAnchor, LowerAnchorSum: *lowerAnchorSum, LowerAnchorCount: *lowerAnchorCount,
		UpperSieveBatch: *upperBatch, LowerSieveBatch: *lowerBatch}
	started, lastMessage := time.Now(), time.Now()
	for lo := *start; lo <= *end; {
		hi := lo + min(*upperBatch-1, *end-lo)
		ps, ptr := s.fill(lo, hi)
		for _, p := range ps {
			if p <= r.LastPrime || p < lo || p > hi {
				panic("upper prime out of order or outside batch")
			}
			y = y.add(p)
			if r.Visited == 0 {
				if !c.loValue.le(y) {
					panic("lower anchor is above the first upper target")
				}
				r.FirstPrime = p
			}
			r.LastPrime = p
			r.Visited++
			t.advanceTriangle(y)
			c.advance(y)
			tl, tr := t.gaps(y)
			cl, cr := c.gaps(y)
			dt, dc := min(tl, tr), min(cl, cr)
			joint := max(dt, dc)
			if r.MinimumTriangular.accepts(dt) || r.MinimumNonprime.accepts(dc) || r.MinimumJoint.accepts(joint) {
				w := witness{p, *upperCount + r.Visited, y.integer().String(), t.loIndex, tl, tr,
					c.loIndex, c.hiIndex, cl, cr, dt, dc, joint}
				r.MinimumTriangular.observe(dt, w)
				r.MinimumNonprime.observe(dc, w)
				r.MinimumJoint.observe(joint, w)
			}
		}
		if ptr != 0 {
			s.free.Call(ptr)
		}
		if t.loValue != triangular(t.loIndex) || t.hiValue != triangular(t.hiIndex) ||
			c.hiValue != triangular(c.hiIndex).sub(c.primeSum) || c.hiValue != c.loValue.add(c.hiIndex) ||
			(r.Visited != 0 && (!t.loValue.le(y) || t.hiValue.le(y) || !c.loValue.le(y) || c.hiValue.le(y))) {
			panic("floor bracket invariant failed")
		}
		r.Through = hi
		r.UpperSum, r.UpperCount = y.integer().String(), *upperCount+r.Visited
		r.LowerRight, r.LowerRightSum, r.LowerRightCount = c.hiIndex, c.primeSum.integer().String(), c.count
		r.Elapsed = time.Since(started).Seconds()
		lowerOK := *lowerEnd == 0 || (*lowerEnd == c.hiIndex && expectedU == c.primeSum && *lowerEndCount == c.count)
		r.Complete = hi == *end && y == expectedY && r.Visited == *upperEndCount && lowerOK
		save(*output, r)
		if hi == *end && !r.Complete {
			panic("final upper or lower anchors disagree")
		}
		if time.Since(lastMessage) > 30*time.Second && hi != *end {
			fmt.Fprintf(os.Stderr, "verified through %d (%d primes)\n", hi, r.Visited)
			lastMessage = time.Now()
		}
		lo = hi + 1
	}
	out := json.NewEncoder(os.Stdout)
	out.SetIndent("", "  ")
	if err := out.Encode(r); err != nil {
		panic(err)
	}
}
