// Exact same-squareclass scan of E=8(P(p)+P(B))+1, for Windows amd64.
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

func (x wide) disc() wide { return wide{x.hi<<3 | x.lo>>61, x.lo<<3 | 1} }

func (x wide) cmp(y wide) int {
	if x == y {
		return 0
	}
	if x.hi < y.hi || (x.hi == y.hi && x.lo < y.lo) {
		return -1
	}
	return 1
}

func (x wide) scale(y uint64) wide {
	hi, lo := bits.Mul64(x.lo, y)
	extra, middle := bits.Mul64(x.hi, y)
	hi, carry := bits.Add64(hi, middle, 0)
	if extra != 0 || carry != 0 {
		panic("uint128 overflow")
	}
	return wide{hi, lo}
}

func (x wide) real() float64 { return math.Ldexp(float64(x.hi), 64) + float64(x.lo) }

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

func quot(n, d wide, dFloat float64, ceiling bool) uint64 {
	e := n.real() / dFloat
	if e >= 1<<52 {
		panic("candidate N exceeds supported range")
	}
	q := uint64(e)
	for d.scale(q).cmp(n) > 0 {
		q--
	}
	for d.scale(q+1).cmp(n) <= 0 {
		q++
	}
	if ceiling && d.scale(q) != n {
		return q + 1
	}
	return q
}

func splitSquare(n uint64) (d, h uint64) {
	d, h = 1, 1
	for p := uint64(2); p <= n/p; {
		for n%(p*p) == 0 {
			n /= p * p
			h *= p
		}
		if n%p == 0 {
			n /= p
			d *= p
		}
		if p == 2 {
			p = 3
		} else {
			p += 2
		}
	}
	return d * n, h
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

type record struct {
	p, b, lowerCount uint64
	combined         wide
}

type option struct{ d, h, divisor uint64 }

type hit struct {
	LeftPrime   uint64 `json:"left_prime"`
	RightPrime  uint64 `json:"right_prime"`
	LeftB       uint64 `json:"left_B"`
	RightB      uint64 `json:"right_B"`
	Distance    int    `json:"distance"`
	LowerPrimes uint64 `json:"lower_primes_between"`
	Class       uint64 `json:"squarefree_class"`
	HalfGap     uint64 `json:"root_half_gap"`
	CrossBlock  bool   `json:"crosses_proof_block"`
}

type summary struct {
	Start                  uint64  `json:"start_inclusive"`
	End                    uint64  `json:"target_end_inclusive"`
	Through                uint64  `json:"verified_end_inclusive"`
	Complete               bool    `json:"complete"`
	UpperAnchor            string  `json:"P_start_minus_one"`
	UpperEndSum            string  `json:"P_at_verified_end"`
	UpperPrimes            uint64  `json:"upper_primes_in_interval"`
	ExpectedUpperEndSum    string  `json:"expected_P_at_end"`
	ExpectedUpperPrimes    uint64  `json:"expected_upper_primes"`
	FirstUpperPrime        uint64  `json:"first_upper_prime"`
	LastUpperPrime         uint64  `json:"last_upper_prime"`
	LowerAnchor            uint64  `json:"lower_anchor"`
	LowerAnchorSum         string  `json:"P_lower_anchor"`
	LowerAnchorCount       uint64  `json:"pi_lower_anchor"`
	FirstLowerEndpoint     uint64  `json:"first_B"`
	FirstLowerEndpointSum  string  `json:"P_first_B"`
	LastLowerEndpoint      uint64  `json:"last_B"`
	LastLowerEndpointSum   string  `json:"P_last_B"`
	LastLowerEndpointCount uint64  `json:"pi_last_B"`
	LastLowerEndpointSlack uint64  `json:"C_last_B_minus_Y"`
	AddedLowerPrimes       uint64  `json:"lower_primes_added"`
	MaxDistance            int     `json:"max_prime_index_distance"`
	LargestLowerGap        uint64  `json:"max_lower_prime_count_over_an_upper_pair"`
	SieveWidth             uint64  `json:"sieve_batch_width"`
	BlockWidth             uint64  `json:"proof_block_width"`
	LowerWidth             uint64  `json:"lower_sieve_batch_width"`
	Blocks                 uint64  `json:"nonempty_proof_blocks"`
	Pairs                  uint64  `json:"pairs_certified"`
	CrossPairs             uint64  `json:"pairs_crossing_proof_blocks"`
	RawCandidates          uint64  `json:"integer_candidates_before_mod8"`
	Candidates             uint64  `json:"integer_candidates_after_mod8"`
	PairBucketChecks       uint64  `json:"pairs_checked_against_nonempty_k"`
	PairCandidates         uint64  `json:"candidate_tests_matching_lower_prime_count"`
	SquaredTests           uint64  `json:"exact_square_tests"`
	Collisions             []hit   `json:"collisions"`
	Seconds                float64 `json:"elapsed_seconds"`
}

// Every window of at most K differences extends to a maximal-length window within these records.
func lowerCountCap(points []record, distance int) uint64 {
	k := min(len(points)-1, distance)
	cap := uint64(0)
	for j := k; j < len(points); j++ {
		cap = max(cap, points[j].lowerCount-points[j-k].lowerCount)
	}
	return cap
}

func (s *summary) scan(points []record, tail int, cap uint64) {
	s.Blocks++
	last := len(points) - 1
	s.LargestLowerGap = max(s.LargestLowerGap, cap)
	options := make([]option, 0, 2*cap+1)
	offsets := make([]int, cap+2)
	for k := 1; k <= s.MaxDistance && k <= last; k++ {
		first := max(tail, k)
		s.Pairs += uint64(len(points) - first)
		s.CrossPairs += uint64(min(len(points), tail+k) - first)
		early, late := points[first-k], points[last]
		dmin, dmax := early.combined.disc(), late.combined.disc()
		dminFloat, dmaxFloat := dmin.real(), dmax.real()
		options = options[:0]
		for r := uint64(0); r <= cap; r++ {
			offsets[r] = len(options)
			// S is the sum of k upper primes and r lower primes in the bracket.
			lower2S := 2 * (uint64(k)*early.p + r*early.b)
			upper2S := 2 * (uint64(k)*late.p + r*late.b)
			lo := quot(product(lower2S, lower2S), dmax, dmaxFloat, true)
			hi := quot(product(upper2S, upper2S), dmin, dminFloat, false)
			for n := max(1, lo); n <= hi; n++ {
				s.RawCandidates++
				d, h := splitSquare(n)
				if d%8 == 1 {
					options = append(options, option{d, h, d * h})
				}
			}
		}
		offsets[cap+1] = len(options)
		s.Candidates += uint64(len(options))
		if len(options) == 0 {
			continue
		}
		s.PairBucketChecks += uint64(len(points) - first)
		for j := first; j < len(points); j++ {
			a, b := points[j-k], points[j]
			r := b.lowerCount - a.lowerCount
			for _, candidate := range options[offsets[r]:offsets[r+1]] {
				s.PairCandidates++
				twice := 2 * (b.combined.lo - a.combined.lo)
				if twice%candidate.divisor != 0 || twice/candidate.divisor <= candidate.h {
					continue
				}
				root := twice/candidate.divisor - candidate.h
				s.SquaredTests++
				if a.combined.disc() == product(root, root).scale(candidate.d) {
					other := root + 2*candidate.h
					if b.combined.disc() != product(other, other).scale(candidate.d) {
						panic("upper square identity failed")
					}
					s.Collisions = append(s.Collisions, hit{a.p, b.p, a.b, b.b, k, r, candidate.d, candidate.h, j-k < tail})
				}
			}
		}
	}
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
	endCount := flag.Uint64("expected-prime-count", 910_815_110, "upper prime count in [start,end]")
	lowerAnchor := flag.Uint64("lower-anchor", 36_001_000_000_000, "index with P(start-1) <= C(index) < first prime prefix in the interval")
	lowerSum := flag.String("lower-prime-sum", "21104433629804421107097516", "P(lower-anchor)")
	lowerCount := flag.Uint64("lower-prime-count", 1_192_918_054_745, "pi(lower-anchor)")
	distance := flag.Int("max-distance", 100, "largest tested upper prime-index difference")
	sieveWidth := flag.Uint64("batch", 100_000_000, "upper sieve width")
	blockWidth := flag.Uint64("block", 4_000_000, "proof block width")
	lowerWidth := flag.Uint64("lower-batch", 100_000_000, "lower sieve width")
	output := flag.String("output", "", "JSON checkpoint path")
	dll := flag.String("dll", "work/msys-crivo/ucrt64/bin/libprimesieve.dll", "libprimesieve DLL path")
	flag.Parse()
	runtime.GOMAXPROCS(1)
	if *start < 2 || *start > *end || *end > 1_000_000_000_000_000 || *lowerAnchor > 2*(*end+1) ||
		*distance < 1 || *distance > 100 || *sieveWidth == 0 || *blockWidth == 0 || *lowerWidth == 0 {
		panic("invalid input bounds")
	}
	y, u := parse(*anchor), parse(*lowerSum)
	if y.cmp(triangle(*start-1)) > 0 || u.cmp(triangle(*lowerAnchor)) > 0 || parse(*endSum).cmp(y) < 0 {
		panic("invalid prime-sum anchors")
	}
	combined := y.add(u)
	initialSlack := triangle(*lowerAnchor).sub(combined)
	if initialSlack.hi != 0 {
		panic("initial lower anchor too far above the required prefix")
	}
	path, err := filepath.Abs(*dll)
	if err != nil {
		panic(err)
	}
	library := syscall.MustLoadDLL(path)
	defer library.Release()
	library.MustFindProc("primesieve_set_num_threads").Call(1)
	s := sieve{library.MustFindProc("primesieve_generate_primes"), library.MustFindProc("primesieve_count_primes"), library.MustFindProc("primesieve_free")}
	lower := lowerStream{sieve: s, left: *lowerAnchor + 1, cap: 2 * (*end + 1), width: *lowerWidth, primeCount: *lowerCount, last: *lowerAnchor}
	defer lower.close()
	state := lowerState{*lowerAnchor, initialSlack.lo, lower.next(), y, combined}
	result := summary{Start: *start, End: *end, Through: *start - 1, UpperAnchor: y.decimal(), ExpectedUpperEndSum: *endSum,
		ExpectedUpperPrimes: *endCount, LowerAnchor: *lowerAnchor, LowerAnchorSum: u.decimal(), LowerAnchorCount: *lowerCount,
		MaxDistance: *distance, SieveWidth: *sieveWidth, BlockWidth: *blockWidth, LowerWidth: *lowerWidth, Collisions: make([]hit, 0)}
	started, reportTime := time.Now(), time.Now()
	points := make([]record, 0, min(*blockWidth/14+128, 500_000))
	for left := *start; left <= *end; {
		right := left + min(*sieveWidth-1, *end-left)
		primes, address := s.batch(left, right)
		for at := 0; at < len(primes); {
			limit := primes[at] + min(*blockWidth-1, right-primes[at])
			tail := len(points)
			for at < len(primes) && primes[at] <= limit {
				p := primes[at]
				if p < left || p > right || p <= result.LastUpperPrime {
					panic("unsorted upper primes or invalid sieve endpoint")
				}
				if result.FirstUpperPrime == 0 && p <= state.excess {
					panic("upper first prefix must lie above the initial lower anchor")
				}
				state.advance(p, &lower)
				if result.FirstUpperPrime == 0 {
					result.FirstUpperPrime, result.FirstLowerEndpoint = p, state.b
					result.FirstLowerEndpointSum = state.combined.sub(state.upperSum).decimal()
				}
				result.LastUpperPrime = p
				points = append(points, record{p, state.b, lower.primeCount, state.combined})
				at++
			}
			if state.excess >= state.b || triangle(state.b) != state.combined.add64(state.excess) {
				panic("lower endpoint bracket invariant failed")
			}
			// guard the uint64 calculation 2S even at the most conservative bucket bound.
			newest := points[len(points)-1]
			r := lowerCountCap(points, *distance)
			if product(r, newest.b).add(product(uint64(*distance), newest.p)).cmp(wide{0, math.MaxInt64 / 2}) > 0 {
				panic("nearby difference outside uint64")
			}
			result.scan(points, tail, r)
			keep := min(len(points), *distance)
			copy(points, points[len(points)-keep:])
			points = points[:keep]
		}
		if address != 0 {
			s.free.Call(address)
		}
		result.UpperPrimes += uint64(len(primes))
		result.UpperEndSum = state.upperSum.decimal()
		result.Through = right
		result.LastLowerEndpoint, result.LastLowerEndpointCount = state.b, lower.primeCount
		result.LastLowerEndpointSum = state.combined.sub(state.upperSum).decimal()
		result.LastLowerEndpointSlack = state.excess
		result.AddedLowerPrimes = lower.primeCount - *lowerCount
		result.Seconds = time.Since(started).Seconds()
		if result.UpperPrimes >= 2 {
			k := min(result.UpperPrimes-1, uint64(*distance))
			if result.Pairs != k*result.UpperPrimes-k*(k+1)/2 {
				panic("prime pair coverage failed")
			}
		}
		result.Complete = right == *end && result.UpperEndSum == result.ExpectedUpperEndSum && result.UpperPrimes == *endCount
		result.save(*output)
		if right == *end && !result.Complete {
			panic("upper interval disagrees with the specified endpoint anchors")
		}
		if time.Since(reportTime) >= 30*time.Second && right != *end {
			fmt.Fprintf(os.Stderr, "verified through %d with %d upper and %d new lower primes\n", right, result.UpperPrimes, result.AddedLowerPrimes)
			reportTime = time.Now()
		}
		left = right + 1
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(result); err != nil {
		panic(err)
	}
}
