// Exact distances to triangular and nonprime prefix sums, for Windows amd64.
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
	"time"
	"unsafe"
)

type wide struct{ hi, lo uint64 }

func product(x, y uint64) wide { hi, lo := bits.Mul64(x, y); return wide{hi, lo} }

func (x wide) add64(y uint64) wide {
	lo, c := bits.Add64(x.lo, y, 0)
	return wide{x.hi + c, lo}
}

func (x wide) add(y wide) wide {
	lo, c := bits.Add64(x.lo, y.lo, 0)
	return wide{x.hi + y.hi + c, lo}
}

func (x wide) sub(y wide) wide {
	lo, c := bits.Sub64(x.lo, y.lo, 0)
	hi, carry := bits.Sub64(x.hi, y.hi, c)
	if carry != 0 {
		panic("negative unsigned difference")
	}
	return wide{hi, lo}
}

func (x wide) cmp(y wide) int {
	if x == y {
		return 0
	}
	if x.hi < y.hi || (x.hi == y.hi && x.lo < y.lo) {
		return -1
	}
	return 1
}

func (x wide) decimal() string {
	hi := new(big.Int).Lsh(new(big.Int).SetUint64(x.hi), 64)
	return hi.Or(hi, new(big.Int).SetUint64(x.lo)).String()
}

func parse(s string) wide {
	n, ok := new(big.Int).SetString(s, 10)
	if !ok || n.Sign() < 0 || n.BitLen() > 116 {
		panic("invalid prime sum")
	}
	return wide{new(big.Int).Rsh(new(big.Int).Set(n), 64).Uint64(), n.Uint64()}
}

func triangle(b uint64) wide {
	if b%2 == 0 {
		return product(b/2, b+1)
	}
	return product(b, (b+1)/2)
}

type sieve struct{ generate, count, free *syscall.Proc }

func (s sieve) batch(left, right uint64) ([]uint64, uintptr) {
	var count uintptr
	const uint64Primes = 13
	address, _, _ := s.generate.Call(uintptr(left), uintptr(right), uintptr(unsafe.Pointer(&count)), uint64Primes)
	if address == 0 {
		confirm, _, _ := s.count.Call(uintptr(left), uintptr(right))
		if count != 0 || confirm != 0 {
			panic(fmt.Sprintf("prime generator failed on [%d,%d]", left, right))
		}
		return nil, 0
	}
	return unsafe.Slice((*uint64)(unsafe.Pointer(address)), int(count)), address
}

type lowerStream struct {
	sieve
	left, cap, width uint64
	primeCount       uint64
	address          uintptr
	remaining        []uint64
	last             uint64
}

func (s *lowerStream) close() {
	if s.address != 0 {
		s.free.Call(s.address)
		s.address = 0
	}
}

func (s *lowerStream) next() uint64 {
	for len(s.remaining) == 0 {
		s.close()
		if s.left > s.cap {
			return math.MaxUint64
		}
		right := s.left + min(s.width-1, s.cap-s.left)
		s.remaining, s.address = s.batch(s.left, right)
		if len(s.remaining) > 0 && (s.remaining[0] < s.left || s.remaining[len(s.remaining)-1] > right) {
			panic("lower prime outside sieve batch")
		}
		s.left = right + 1
	}
	p := s.remaining[0]
	s.remaining = s.remaining[1:]
	if p <= s.last {
		panic("lower primes out of order")
	}
	s.last = p
	return p
}

type lowerState struct {
	b, excess, nextPrime uint64
	upperSum, combined   wide
}

type triangularState struct{ a, excess uint64 }

func initTriangular(y wide, upperBound uint64) triangularState {
	lo, hi := uint64(0), upperBound
	for lo < hi {
		mid := lo + (hi-lo)/2
		if triangle(mid).cmp(y) < 0 {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return triangularState{lo, triangle(lo).sub(y).uint64Exact()}
}

func (s *triangularState) advance(p uint64) {
	if p <= s.excess {
		s.excess -= p
		return
	}
	need := p - s.excess
	for {
		s.a++
		if need <= s.a {
			s.excess = s.a - need
			return
		}
		need -= s.a
	}
}

func (x wide) uint64Exact() uint64 {
	if x.hi != 0 {
		panic("wide value exceeds uint64")
	}
	return x.lo
}

type bracket struct {
	PreviousIndex uint64 `json:"previous_index"`
	UpperIndex    uint64 `json:"upper_index"`
	Previous      string `json:"previous_value"`
	Upper         string `json:"upper_value"`
	Below         uint64 `json:"Y_minus_previous"`
	Above         uint64 `json:"upper_minus_Y"`
	Distance      uint64 `json:"distance"`
}

func makeBracket(y wide, index, excess uint64) bracket {
	return bracket{index - 1, index, y.sub(wide{0, index - excess}).decimal(), y.add64(excess).decimal(),
		index - excess, excess, min(excess, index-excess)}
}

type witness struct {
	Prime    uint64  `json:"p"`
	Y        string  `json:"Y"`
	LowerSum string  `json:"P_B"`
	T        bracket `json:"T"`
	C        bracket `json:"C"`
	Joint    uint64  `json:"max_distance"`
}

type minimum struct {
	Distance uint64    `json:"distance"`
	Witness  []witness `json:"witnesses"`
}

func (m *minimum) include(value uint64, point witness) {
	if value < m.Distance {
		m.Distance = value
		m.Witness = m.Witness[:0]
	}
	if value == m.Distance {
		m.Witness = append(m.Witness, point)
	}
}

type summary struct {
	Start            uint64  `json:"start_inclusive"`
	End              uint64  `json:"end_inclusive"`
	Through          uint64  `json:"verified_end_inclusive"`
	Complete         bool    `json:"complete"`
	PrimeCount       uint64  `json:"prime_count"`
	FirstPrime       uint64  `json:"first_prime"`
	LastPrime        uint64  `json:"last_prime"`
	Before           string  `json:"P_start_minus_one"`
	EndSum           string  `json:"P_at_verified_end"`
	LowerAnchor      uint64  `json:"lower_anchor"`
	LowerAnchorSum   string  `json:"P_lower_anchor"`
	LowerAnchorCount uint64  `json:"pi_lower_anchor"`
	FirstB           uint64  `json:"first_B"`
	FirstBSum        string  `json:"P_first_B"`
	LastB            uint64  `json:"last_B"`
	LastBSum         string  `json:"P_last_B"`
	LastBCount       uint64  `json:"pi_last_B"`
	LastBSlack       uint64  `json:"C_last_B_minus_last_Y"`
	UpperBatch       uint64  `json:"upper_batch_width"`
	LowerBatch       uint64  `json:"lower_batch_width"`
	Triangle         minimum `json:"triangular_minimum"`
	Nonprime         minimum `json:"nonprime_minimum"`
	Joint            minimum `json:"joint_minimum"`
	Elapsed          float64 `json:"elapsed_seconds"`
}

func (s summary) save(path string) {
	if path == "" {
		return
	}
	raw, err := json.MarshalIndent(s, "", "  ")
	if err != nil {
		panic(err)
	}
	if err := os.WriteFile(path+".tmp", append(raw, '\n'), 0644); err != nil {
		panic(err)
	}
	if err := os.Rename(path+".tmp", path); err != nil {
		panic(err)
	}
}

func main() {
	start := flag.Uint64("start", 201_648_873_037_097, "inclusive upper index")
	end := flag.Uint64("end", 201_678_873_037_097, "inclusive upper index")
	anchor := flag.String("prime-sum", "626931566870117875357616295", "P(start-1)")
	endSum := flag.String("expected-prime-sum", "627115245372838337261172863", "P(end)")
	endCount := flag.Uint64("expected-prime-count", 910_815_110, "number of primes in [start,end]")
	lowerAnchor := flag.Uint64("lower-anchor", 36_001_000_000_000, "index with P(start-1) <= C(index) < first prime prefix in the interval")
	lowerSum := flag.String("lower-prime-sum", "21104433629804421107097516", "P(lower-anchor)")
	lowerCount := flag.Uint64("lower-prime-count", 1_192_918_054_745, "pi(lower-anchor)")
	lastB := flag.Uint64("expected-last-B", 36_006_270_511_247, "final canonical nonprime index")
	lastBSum := flag.String("expected-last-B-sum", "21110512691717467785294241", "prime sum at final canonical nonprime index")
	lastBCount := flag.Uint64("expected-last-B-count", 1_193_086_900_526, "prime count at final canonical nonprime index")
	upperBatch := flag.Uint64("batch", 100_000_000, "upper sieve batch width")
	lowerBatch := flag.Uint64("lower-batch", 100_000_000, "lower sieve batch width")
	output := flag.String("output", "", "JSON checkpoint path")
	dll := flag.String("dll", "work/msys-crivo/ucrt64/bin/libprimesieve.dll", "libprimesieve DLL path")
	flag.Parse()
	runtime.GOMAXPROCS(1)
	if *start < 2 || *start > *end || *end > 1_000_000_000_000_000 || *lowerAnchor > *lastB ||
		*lastB > 2*(*end+1) || *endCount == 0 || *upperBatch == 0 || *lowerBatch == 0 {
		panic("invalid input bounds")
	}
	y, u := parse(*anchor), parse(*lowerSum)
	if y.cmp(triangle(*start-1)) > 0 || u.cmp(triangle(*lowerAnchor)) > 0 || parse(*endSum).cmp(y) < 0 {
		panic("invalid prime-sum anchors")
	}
	combined := y.add(u)
	initialSlack := triangle(*lowerAnchor).sub(combined).uint64Exact()
	tState := initTriangular(y, *start-1)
	path, err := filepath.Abs(*dll)
	if err != nil {
		panic(err)
	}
	library := syscall.MustLoadDLL(path)
	defer library.Release()
	library.MustFindProc("primesieve_set_num_threads").Call(1)
	s := sieve{library.MustFindProc("primesieve_generate_primes"), library.MustFindProc("primesieve_count_primes"), library.MustFindProc("primesieve_free")}
	lower := lowerStream{sieve: s, left: *lowerAnchor + 1, cap: *lastB, width: *lowerBatch, primeCount: *lowerCount, last: *lowerAnchor}
	defer lower.close()
	cState := lowerState{*lowerAnchor, initialSlack, lower.next(), y, combined}
	result := summary{
		Start: *start, End: *end, Through: *start - 1, Before: y.decimal(), LowerAnchor: *lowerAnchor,
		LowerAnchorSum: u.decimal(), LowerAnchorCount: *lowerCount, UpperBatch: *upperBatch, LowerBatch: *lowerBatch,
		Triangle: minimum{Distance: math.MaxUint64}, Nonprime: minimum{Distance: math.MaxUint64}, Joint: minimum{Distance: math.MaxUint64},
	}
	started := time.Now()
	for left := *start; left <= *end; {
		right := left + min(*upperBatch-1, *end-left)
		primes, address := s.batch(left, right)
		for _, p := range primes {
			if p < left || p > right || p <= result.LastPrime {
				panic("unsorted upper primes or invalid sieve endpoint")
			}
			if result.FirstPrime == 0 && p <= cState.excess {
				panic("upper first prefix must lie above the initial lower anchor")
			}
			tState.advance(p)
			cState.advance(p, &lower)
			if result.FirstPrime == 0 {
				result.FirstPrime, result.FirstB = p, cState.b
				result.FirstBSum = cState.combined.sub(cState.upperSum).decimal()
			}
			result.LastPrime = p
			dT := min(tState.excess, tState.a-tState.excess)
			dC := min(cState.excess, cState.b-cState.excess)
			dJoint := max(dT, dC)
			if dT <= result.Triangle.Distance || dC <= result.Nonprime.Distance || dJoint <= result.Joint.Distance {
				newWitness := witness{
					Prime: p, Y: cState.upperSum.decimal(), LowerSum: cState.combined.sub(cState.upperSum).decimal(),
					T: makeBracket(cState.upperSum, tState.a, tState.excess), C: makeBracket(cState.upperSum, cState.b, cState.excess),
					Joint: dJoint,
				}
				result.Triangle.include(dT, newWitness)
				result.Nonprime.include(dC, newWitness)
				result.Joint.include(dJoint, newWitness)
			}
		}
		if address != 0 {
			s.free.Call(address)
		}
		if result.FirstPrime != 0 && (cState.excess >= cState.b || triangle(cState.b) != cState.combined.add64(cState.excess) ||
			tState.excess >= tState.a || triangle(tState.a) != cState.upperSum.add64(tState.excess)) {
			panic("endpoint bracket invariant failed")
		}
		result.PrimeCount += uint64(len(primes))
		result.EndSum, result.Through = cState.upperSum.decimal(), right
		result.LastB, result.LastBCount, result.LastBSlack = cState.b, lower.primeCount, cState.excess
		result.LastBSum = cState.combined.sub(cState.upperSum).decimal()
		result.Elapsed = time.Since(started).Seconds()
		result.Complete = right == *end && result.EndSum == *endSum && result.PrimeCount == *endCount &&
			result.LastB == *lastB && result.LastBSum == *lastBSum && result.LastBCount == *lastBCount
		result.save(*output)
		if right == *end && !result.Complete {
			panic("interval disagrees with the expected endpoint anchors")
		}
		left = right + 1
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(result); err != nil {
		panic(err)
	}
}

func (s *lowerState) advance(p uint64, lower *lowerStream) {
	s.upperSum = s.upperSum.add64(p)
	s.combined = s.combined.add64(p)
	if p <= s.excess {
		s.excess -= p
		return
	}
	need := p - s.excess
	for {
		s.b++
		if s.b > lower.cap || s.b > s.nextPrime {
			panic("lower endpoint passed the limit or skipped a lower prime")
		}
		if s.b == s.nextPrime {
			s.combined = s.combined.add64(s.b)
			lower.primeCount++
			s.nextPrime = lower.next()
			continue
		}
		if need <= s.b {
			s.excess = s.b - need
			return
		}
		need -= s.b
	}
}
