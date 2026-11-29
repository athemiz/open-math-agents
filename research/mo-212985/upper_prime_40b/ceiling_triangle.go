// Varredura de somas iniciais de primos triangulares. Windows amd64.
// Da raiz: go build -o work/auditar_prefixos_superiores_36001t.exe work/auditar_prefixos_superiores_36001t.go.
// De work/msys-crivo/ucrt64/bin: ..\..\..\auditar_prefixos_superiores_36001t.exe
//
//	-dll libprimesieve.dll -output ..\..\..\prefixos_superiores_36001t.json.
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

type wide struct{ high, low uint64 }

func triangularProduct(k, twiceBasePlusStep uint64) wide {
	high, low := bits.Mul64(k, twiceBasePlusStep)
	return wide{high >> 1, high<<63 | low>>1}
}

func (value wide) add64(n uint64) wide {
	low, carry := bits.Add64(value.low, n, 0)
	return wide{value.high + carry, low}
}

func (value wide) bigInt() *big.Int {
	high := new(big.Int).Lsh(new(big.Int).SetUint64(value.high), 64)
	return high.Or(high, new(big.Int).SetUint64(value.low))
}

func triangularDifference(a, k uint64) wide {
	return triangularProduct(k, 2*a+k+1)
}

func initialCeiling(sum *big.Int) (uint64, uint64) {
	discriminant := new(big.Int).Lsh(new(big.Int).Set(sum), 3)
	discriminant.Add(discriminant, big.NewInt(1))
	root := new(big.Int).Sqrt(discriminant)
	root.Sub(root, big.NewInt(1)).Rsh(root, 1)
	if !root.IsUint64() {
		panic("initial triangular index outside uint64")
	}
	a := root.Uint64()
	value := triangularDifference(0, a).bigInt()
	if value.Cmp(sum) < 0 {
		a++
		value = triangularDifference(0, a).bigInt()
	}
	return a, value.Sub(value, sum).Uint64()
}

// Given slack r=T(a)-P, choose the smallest triangular advance whose
// difference is at least p-r. All comparisons and updates are exact.
func advance(a, r, p uint64) (uint64, uint64, uint64) {
	if p <= r {
		return a, r - p, 0
	}
	need := p - r
	if a < 1<<60 && need > 4*a+10 && need <= 6*a+21 {
		if need <= 5*a+15 {
			return a + 5, 5*a + 15 - need, 5
		}
		return a + 6, 6*a + 21 - need, 6
	}
	// k(a+1) is a lower bound on T(a+k)-T(a), so the ceiling
	// of need/(a+1) is a valid upper endpoint for binary search.
	left, right := uint64(1), (need-1)/(a+1)+1
	for left < right {
		mid := left + (right-left)/2
		value := triangularDifference(a, mid)
		if value.high != 0 || value.low >= need {
			right = mid
		} else {
			left = mid + 1
		}
	}
	value := triangularDifference(a, left)
	if value.high != 0 || value.low < need {
		panic("triangular step outside uint64")
	}
	return a + left, value.low - need, left
}

type match struct {
	Prime      uint64 `json:"prime"`
	PrimeCount uint64 `json:"prime_count"`
	Value      string `json:"Y"`
	Triangle   uint64 `json:"triangular_index"`
}

type certificate struct {
	Start            uint64  `json:"start_inclusive"`
	TargetEnd        uint64  `json:"target_end_inclusive"`
	VerifiedEnd      uint64  `json:"verified_end_inclusive"`
	Complete         bool    `json:"complete"`
	AnchorIndex      uint64  `json:"anchor_index"`
	AnchorPrimeSum   string  `json:"anchor_prime_sum"`
	AnchorPrimeCount uint64  `json:"anchor_prime_count"`
	AnchorCeiling    uint64  `json:"anchor_triangular_ceiling"`
	AnchorSlack      uint64  `json:"anchor_triangular_slack"`
	FirstPrime       uint64  `json:"first_prime_in_interval"`
	FirstPrimeSum    string  `json:"first_prime_sum_in_interval"`
	LastPrime        uint64  `json:"last_prime_in_interval"`
	PrimeSumAtEnd    string  `json:"prime_sum_at_end"`
	PrimeCountAtEnd  uint64  `json:"prime_count_at_end"`
	PrimesInInterval uint64  `json:"primes_in_interval"`
	CeilingAtEnd     uint64  `json:"triangular_ceiling_at_end"`
	SlackAtEnd       uint64  `json:"triangular_slack_at_end"`
	AdvancesOfFive   uint64  `json:"triangular_advances_of_five"`
	AdvancesOfSix    uint64  `json:"triangular_advances_of_six"`
	OtherAdvances    uint64  `json:"other_triangular_advances"`
	TriangularHits   []match `json:"triangular_hits"`
}

func (c certificate) save(path string) error {
	if path == "" {
		return nil
	}
	encoded, err := json.MarshalIndent(c, "", "  ")
	if err != nil {
		return err
	}
	scratch := path + ".tmp"
	if err := os.WriteFile(scratch, append(encoded, '\n'), 0644); err != nil {
		return err
	}
	return os.Rename(scratch, path)
}

func main() {
	start := flag.Uint64("start", 201_648_873_037_097, "inclusive first index")
	end := flag.Uint64("end", 201_658_873_037_097, "inclusive last index")
	anchor := flag.String("prime-sum", "626931566870117875357616295", "P(start-1)")
	anchorCount := flag.Uint64("prime-count", 6_320_491_489_766, "pi(start-1)")
	batch := flag.Uint64("batch", 100_000_000, "sieving batch width")
	timeout := flag.Duration("timeout", 4*time.Minute+20*time.Second, "stop between batches after this time; 0 disables")
	dllPath := flag.String("dll", "work/msys-crivo/ucrt64/bin/libprimesieve.dll", "path to libprimesieve")
	output := flag.String("output", "", "write the current certificate after each finished batch")
	flag.Parse()
	runtime.GOMAXPROCS(1)
	if *start < 3 || *start > *end || *end >= 1<<62 || *batch == 0 || *timeout < 0 {
		panic("invalid interval, batch size, or timeout")
	}
	anchorBig, valid := new(big.Int).SetString(*anchor, 10)
	if !valid || anchorBig.Sign() <= 0 || anchorBig.Cmp(triangularDifference(0, *start-1).bigInt()) > 0 {
		panic("invalid anchor")
	}
	sum := wide{new(big.Int).Rsh(anchorBig, 64).Uint64(), anchorBig.Uint64()}
	a, r := initialCeiling(anchorBig)
	answer := certificate{
		Start: *start, TargetEnd: *end, VerifiedEnd: *start - 1, AnchorIndex: *start - 1,
		AnchorPrimeSum: anchorBig.String(), AnchorPrimeCount: *anchorCount,
		AnchorCeiling: a, AnchorSlack: r, TriangularHits: make([]match, 0),
	}
	resolved, err := filepath.Abs(*dllPath)
	if err != nil {
		panic(err)
	}
	library := syscall.MustLoadDLL(resolved)
	defer library.Release()
	generate := library.MustFindProc("primesieve_generate_primes")
	countBatch := library.MustFindProc("primesieve_count_primes")
	free := library.MustFindProc("primesieve_free")
	library.MustFindProc("primesieve_set_num_threads").Call(1)
	const uint64Primes = 13 // C enum UINT64_PRIMES, libprimesieve 12.18
	startTime := time.Now()
	progressTime := startTime
	for left := *start; left <= *end; {
		if *timeout > 0 && time.Since(startTime) >= *timeout && left != *start {
			break
		}
		right := left + min(*batch-1, *end-left)
		var count uintptr
		pointer, _, _ := generate.Call(uintptr(left), uintptr(right), uintptr(unsafe.Pointer(&count)), uint64Primes)
		if pointer == 0 {
			knownCount, _, _ := countBatch.Call(uintptr(left), uintptr(right))
			if count != 0 || knownCount != 0 {
				panic(fmt.Sprintf("could not sieve batch [%d,%d]", left, right))
			}
		} else {
			primes := unsafe.Slice((*uint64)(unsafe.Pointer(pointer)), int(count))
			for _, p := range primes {
				if p < left || p > right || p <= answer.LastPrime {
					panic("unsorted prime or invalid batch endpoint")
				}
				var steps uint64
				a, r, steps = advance(a, r, p)
				sum = sum.add64(p)
				answer.PrimesInInterval++
				answer.LastPrime = p
				if answer.FirstPrime == 0 {
					answer.FirstPrime = p
					answer.FirstPrimeSum = sum.bigInt().String()
				}
				switch steps {
				case 5:
					answer.AdvancesOfFive++
				case 6:
					answer.AdvancesOfSix++
				default:
					answer.OtherAdvances++
				}
				if r == 0 {
					answer.TriangularHits = append(answer.TriangularHits, match{p, *anchorCount + answer.PrimesInInterval, sum.bigInt().String(), a})
				}
			}
			free.Call(pointer)
		}
		if r >= a || triangularDifference(0, a) != sum.add64(r) {
			panic(fmt.Sprintf("independent triangular/slack check failed at %d", right))
		}
		answer.VerifiedEnd = right
		answer.Complete = right == *end
		answer.PrimeSumAtEnd = sum.bigInt().String()
		answer.PrimeCountAtEnd = *anchorCount + answer.PrimesInInterval
		answer.CeilingAtEnd, answer.SlackAtEnd = a, r
		if err := answer.save(*output); err != nil {
			panic(err)
		}
		if time.Since(progressTime) >= 30*time.Second && !answer.Complete {
			fmt.Fprintf(os.Stderr, "verified through %d (%d primes)\n", right, answer.PrimesInInterval)
			progressTime = time.Now()
		}
		left = right + 1
	}
	out := json.NewEncoder(os.Stdout)
	out.SetIndent("", "  ")
	if err := out.Encode(answer); err != nil {
		panic(err)
	}
}
