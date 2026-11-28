// Exact same-squareclass scan of nearby prime prefixes, for Windows amd64.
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

type wide struct{ high, low uint64 }

func square(x uint64) wide {
	high, low := bits.Mul64(x, x)
	return wide{high, low}
}

func (n wide) add(x uint64) wide {
	low, carry := bits.Add64(n.low, x, 0)
	return wide{n.high + carry, low}
}

func (n wide) discriminant() wide {
	return wide{n.high<<3 | n.low>>61, n.low<<3 | 1}
}

func (n wide) scale(x uint64) wide {
	h1, lo := bits.Mul64(n.low, x)
	h2, l2 := bits.Mul64(n.high, x)
	hi, carry := bits.Add64(h1, l2, 0)
	if h2 != 0 || carry != 0 {
		panic("uint128 overflow")
	}
	return wide{hi, lo}
}

func (n wide) cmp(other wide) int {
	if n.high < other.high || (n.high == other.high && n.low < other.low) {
		return -1
	}
	if n == other {
		return 0
	}
	return 1
}

func (n wide) integer() *big.Int {
	hi := new(big.Int).Lsh(new(big.Int).SetUint64(n.high), 64)
	return hi.Or(hi, new(big.Int).SetUint64(n.low))
}

func (n wide) real() float64 { return math.Ldexp(float64(n.high), 64) + float64(n.low) }

// The floating point estimate just seeds the exact uint128 comparisons.
func floorQuotient(numerator, denominator wide) (uint64, bool) {
	estimate := numerator.real() / denominator.real()
	if estimate >= 1<<52 {
		panic("candidate index outside supported range")
	}
	q := uint64(estimate)
	for denominator.scale(q).cmp(numerator) > 0 {
		q--
	}
	for denominator.scale(q+1).cmp(numerator) <= 0 {
		q++
	}
	return q, denominator.scale(q) == numerator
}

// Split n=d*h*h with d squarefree. The remaining factor after the loop is prime.
func squarefreeParts(n uint64) (d, h uint64) {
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

type point struct {
	prime uint64
	sum   wide
}

type collision struct {
	LeftPrime  uint64 `json:"left_prime"`
	RightPrime uint64 `json:"right_prime"`
	Distance   int    `json:"distance"`
	Class      uint64 `json:"squarefree_class"`
	HalfGap    uint64 `json:"root_half_gap"`
	CrossBlock bool   `json:"crosses_proof_block"`
}

type certificate struct {
	Start                uint64      `json:"start_inclusive"`
	End                  uint64      `json:"target_end_inclusive"`
	Through              uint64      `json:"verified_end_inclusive"`
	Complete             bool        `json:"complete"`
	Anchor               string      `json:"prime_sum_at_start_minus_one"`
	ExpectedSum          string      `json:"expected_prime_sum_at_end"`
	ExpectedCount        uint64      `json:"expected_primes_in_interval"`
	FirstPrime           uint64      `json:"first_prime_in_interval"`
	LastPrime            uint64      `json:"last_prime_in_interval"`
	EndSum               string      `json:"prime_sum_at_verified_end"`
	Primes               uint64      `json:"primes_in_interval"`
	MaxDistance          int         `json:"max_prime_index_distance"`
	SieveBatchWidth      uint64      `json:"sieve_batch_width"`
	ProofBlockWidth      uint64      `json:"proof_block_width"`
	SieveBatches         uint64      `json:"sieve_batches"`
	ProofBlocks          uint64      `json:"nonempty_proof_blocks"`
	Pairs                uint64      `json:"pairs_certified"`
	PairsCrossing        uint64      `json:"pairs_crossing_proof_blocks"`
	CandidateIntegers    uint64      `json:"candidate_integers_before_squareclass_filter"`
	AdmissibleCandidates uint64      `json:"candidate_integers_after_squareclass_filter"`
	PairCandidateTests   uint64      `json:"pair_candidate_tests"`
	ExactSquareTests     uint64      `json:"exact_square_tests"`
	ElapsedSeconds       float64     `json:"elapsed_seconds"`
	Collisions           []collision `json:"collisions"`
}

// For D_i=d*a² and D_j=d*(a+2h)², with a,h positive, let S=P_j-P_i.
// Then 2S=d*h*(a+h) and 4S²/(d*h²)=d*(a+h)² lies between D_i and D_j.
// Process just the pairs with a right endpoint among this block's new records.
func (c *certificate) scanBlock(points []point, tail int) {
	c.ProofBlocks++
	pmin, pmax := points[0].prime, points[len(points)-1].prime
	dmin, dmax := points[0].sum.discriminant(), points[len(points)-1].sum.discriminant()
	for k := 1; k <= c.MaxDistance && k < len(points); k++ {
		firstRight := max(k, tail)
		c.Pairs += uint64(len(points) - firstRight)
		c.PairsCrossing += uint64(min(len(points), tail+k) - firstRight)
		lo, exact := floorQuotient(square(2*uint64(k)*pmin), dmax)
		if !exact {
			lo++
		}
		hi, _ := floorQuotient(square(2*uint64(k)*pmax), dmin)
		for n := max(lo, 1); n <= hi; n++ {
			c.CandidateIntegers++
			d, h := squarefreeParts(n)
			if d%8 != 1 {
				continue
			}
			c.AdmissibleCandidates++
			divisor := d * h
			c.PairCandidateTests += uint64(len(points) - firstRight)
			for j := firstRight; j < len(points); j++ {
				lower, upper := points[j-k], points[j]
				// The actual difference is at most k*pmax, so low-word
				// subtraction yields that full difference even across a carry.
				twice := 2 * (upper.sum.low - lower.sum.low)
				if twice%divisor != 0 || twice/divisor <= h {
					continue
				}
				a := twice/divisor - h
				c.ExactSquareTests++
				if square(a).scale(d) == lower.sum.discriminant() {
					if square(a+2*h).scale(d) != upper.sum.discriminant() {
						panic("upper-root identity failed")
					}
					c.Collisions = append(c.Collisions, collision{lower.prime, upper.prime, k, d, h, j-k < tail})
				}
			}
		}
	}
}

func (c certificate) save(path string) error {
	if path == "" {
		return nil
	}
	encoded, err := json.MarshalIndent(c, "", "  ")
	if err != nil {
		return err
	}
	temporary := path + ".tmp"
	if err := os.WriteFile(temporary, append(encoded, '\n'), 0644); err != nil {
		return err
	}
	return os.Rename(temporary, path)
}

func possiblePairs(primes uint64, distance int) uint64 {
	if primes < 2 {
		return 0
	}
	k := min(primes-1, uint64(distance))
	return k*primes - k*(k+1)/2
}

func main() {
	start := flag.Uint64("start", 201_648_873_037_097, "inclusive first index")
	end := flag.Uint64("end", 201_678_873_037_097, "inclusive last index")
	anchor := flag.String("prime-sum", "626931566870117875357616295", "P(start-1)")
	expectedSum := flag.String("expected-prime-sum", "627115245372838337261172863", "required P(end)")
	expectedCount := flag.Uint64("expected-prime-count", 910_815_110, "required count of primes in the interval")
	maxDistance := flag.Int("max-distance", 100, "largest distance between prime indices tested")
	batch := flag.Uint64("batch", 100_000_000, "libprimesieve batch width")
	blockWidth := flag.Uint64("block", 4_000_000, "logical proof block width")
	timeout := flag.Duration("timeout", 0, "stop between sieve batches after this time (zero disables)")
	dll := flag.String("dll", "work/msys-crivo/ucrt64/bin/libprimesieve.dll", "path to libprimesieve DLL")
	output := flag.String("output", "", "write the certificate after each sieve batch")
	flag.Parse()
	runtime.GOMAXPROCS(1)
	if *start < 2 || *start > *end || *end >= 1<<56 || *maxDistance < 1 || *maxDistance > 1000 ||
		*end > math.MaxInt64/(2*uint64(*maxDistance)) || *batch == 0 || *blockWidth == 0 || *timeout < 0 {
		panic("invalid interval, distance, batch, proof block, or timeout")
	}
	anchorBig, valid := new(big.Int).SetString(*anchor, 10)
	anchorBound := new(big.Int).Rsh(new(big.Int).Mul(new(big.Int).SetUint64(*start-1), new(big.Int).SetUint64(*start)), 1)
	if !valid || anchorBig.Sign() < 0 || anchorBig.Cmp(anchorBound) > 0 {
		panic("invalid anchor")
	}
	checkSum, valid := new(big.Int).SetString(*expectedSum, 10)
	if !valid || checkSum.Cmp(anchorBig) < 0 {
		panic("invalid expected final prime sum")
	}
	sum := wide{new(big.Int).Rsh(new(big.Int).Set(anchorBig), 64).Uint64(), anchorBig.Uint64()}
	result := certificate{Start: *start, End: *end, Through: *start - 1, Anchor: anchorBig.String(),
		ExpectedSum: checkSum.String(), ExpectedCount: *expectedCount, MaxDistance: *maxDistance,
		SieveBatchWidth: *batch, ProofBlockWidth: *blockWidth, Collisions: make([]collision, 0)}

	fullPath, err := filepath.Abs(*dll)
	if err != nil {
		panic(err)
	}
	library := syscall.MustLoadDLL(fullPath)
	defer library.Release()
	generate := library.MustFindProc("primesieve_generate_primes")
	countPrimes := library.MustFindProc("primesieve_count_primes")
	free := library.MustFindProc("primesieve_free")
	library.MustFindProc("primesieve_set_num_threads").Call(1)
	const uint64Primes = 13 // libprimesieve UINT64_PRIMES
	points := make([]point, 0, min(*blockWidth/16+uint64(*maxDistance)+1, 500_000))
	started, lastMessage := time.Now(), time.Now()
	for left := *start; left <= *end; {
		if *timeout > 0 && left != *start && time.Since(started) >= *timeout {
			break
		}
		right := left + min(*batch-1, *end-left)
		var count uintptr
		address, _, _ := generate.Call(uintptr(left), uintptr(right), uintptr(unsafe.Pointer(&count)), uint64Primes)
		if address == 0 {
			known, _, _ := countPrimes.Call(uintptr(left), uintptr(right))
			if count != 0 || known != 0 {
				panic(fmt.Sprintf("failed to sieve [%d,%d]", left, right))
			}
		} else {
			primes := unsafe.Slice((*uint64)(unsafe.Pointer(address)), int(count))
			for pos := 0; pos < len(primes); {
				limit := primes[pos] + min(*blockWidth-1, right-primes[pos])
				tail := len(points)
				for pos < len(primes) && primes[pos] <= limit {
					p := primes[pos]
					if p < left || p > right || p <= result.LastPrime {
						panic("unsorted prime or invalid sieve endpoint")
					}
					if result.FirstPrime == 0 {
						result.FirstPrime = p
					}
					result.LastPrime = p
					sum = sum.add(p)
					points = append(points, point{p, sum})
					pos++
				}
				result.scanBlock(points, tail)
				keep := min(len(points), *maxDistance)
				copy(points, points[len(points)-keep:])
				points = points[:keep]
			}
			free.Call(address)
		}
		result.SieveBatches++
		result.Primes += uint64(count)
		result.Through = right
		result.EndSum = sum.integer().String()
		result.ElapsedSeconds = time.Since(started).Seconds()
		if result.Pairs != possiblePairs(result.Primes, *maxDistance) {
			panic("prime-pair coverage failed")
		}
		result.Complete = right == *end && result.EndSum == result.ExpectedSum && result.Primes == *expectedCount
		if err := result.save(*output); err != nil {
			panic(err)
		}
		if right == *end && !result.Complete {
			panic("prime sum or prime count at requested endpoint differs from its anchor")
		}
		if time.Since(lastMessage) > 30*time.Second && right != *end {
			fmt.Fprintf(os.Stderr, "verified through %d (%d primes)\n", right, result.Primes)
			lastMessage = time.Now()
		}
		left = right + 1
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(result); err != nil {
		panic(err)
	}
}
