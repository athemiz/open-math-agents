// Check the small-cutoff part of separation of lower coincidences in prime jumps.
package main

import (
	"crypto/sha256"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
)

const lowerCutoff uint64 = 400_000_000
const upperLimit uint64 = 1_400_000_000

// For each odd n, its composite flag is bit n/2 of this array.
type oddSieve []uint64

func (s oddSieve) composite(n uint64) bool {
	return s[n>>7]&(uint64(1)<<((n>>1)&63)) != 0
}

func (s oddSieve) prime(n uint64) bool {
	return n == 2 || (n > 2 && n&1 != 0 && !s.composite(n))
}

func eratosthenes(limit uint64) oddSieve {
	s := make(oddSieve, (limit>>7)+1)
	for p := uint64(3); p*p <= limit; p += 2 {
		if s.composite(p) {
			continue
		}
		for n := p * p; n <= limit; n += 2 * p {
			s[n>>7] |= uint64(1) << ((n >> 1) & 63)
		}
	}
	return s
}

type hit struct {
	B             uint64 `json:"B"`
	T             uint64 `json:"t"`
	Value         uint64 `json:"value"`
	Prime         uint64 `json:"first_prime_reaching_value"`
	PreviousPrime uint64 `json:"previous_prime"`
	PrimeCount    uint64 `json:"prime_count_at_jump"`
	JumpLower     uint64 `json:"jump_lower_exclusive"`
	JumpUpper     uint64 `json:"jump_upper_inclusive"`
}

type cutoffRecord struct {
	Cutoff      uint64 `json:"cutoff"`
	PrimeCount  uint64 `json:"prime_count"`
	PrimeSum    uint64 `json:"prime_sum"`
	NonprimeSum uint64 `json:"nonprime_sum"`
}

type upperRecord struct {
	Limit      uint64 `json:"sieved_and_scanned_through"`
	LastPrime  uint64 `json:"last_prime"`
	PrimeCount uint64 `json:"prime_count"`
	PrimeSum   uint64 `json:"prime_sum"`
}

type archiveRecord struct {
	File   string `json:"file"`
	SHA256 string `json:"sha256"`
	Count  int    `json:"matching_records"`
}

type report struct {
	GoVersion    string         `json:"go_version"`
	Workers      int            `json:"workers"`
	SieveBytes   uint64         `json:"sieve_bytes"`
	SmallCutoffs [2]uint64      `json:"small_cutoffs_inclusive"`
	Boundary     cutoffRecord   `json:"boundary"`
	Upper        upperRecord    `json:"upper_scan"`
	Hits         []hit          `json:"hits"`
	MinTopGap    uint64         `json:"min_C_at_boundary_minus_small_jump_top"`
	Archive      *archiveRecord `json:"archive_crosscheck,omitempty"`
}

func scanLower(s oddSieve) ([]hit, cutoffRecord) {
	var hits []hit
	var rank, triangular uint64
	anchor := cutoffRecord{Cutoff: lowerCutoff}
	for b := uint64(1); b <= lowerCutoff; b++ {
		if s.prime(b) {
			anchor.PrimeCount++
			anchor.PrimeSum += b
			continue
		}
		anchor.NonprimeSum += b
		if b == lowerCutoff {
			break
		}
		for triangular < anchor.NonprimeSum {
			rank++
			triangular += rank
		}
		if triangular == anchor.NonprimeSum {
			hits = append(hits, hit{B: b, T: rank, Value: triangular})
		}
	}
	return hits, anchor
}

func scanUpper(s oddSieve, hits []hit, anchor cutoffRecord) (upperRecord, error) {
	upper := upperRecord{Limit: upperLimit}
	var anchorCount, anchorSum uint64
	nextHit := 0
	for p := uint64(2); p <= upperLimit; {
		if s.prime(p) {
			if p <= lowerCutoff {
				anchorCount++
				anchorSum += p
			}
			previous := upper.PrimeSum
			upper.PrimeCount++
			upper.PrimeSum += p
			if nextHit < len(hits) && hits[nextHit].Value <= upper.PrimeSum {
				entry := &hits[nextHit]
				if entry.Value <= previous {
					return upper, fmt.Errorf("value %d missed its first prime jump", entry.Value)
				}
				entry.Prime = p
				entry.PreviousPrime = upper.LastPrime
				entry.PrimeCount = upper.PrimeCount
				entry.JumpLower = previous
				entry.JumpUpper = upper.PrimeSum
				nextHit++
				if nextHit < len(hits) && hits[nextHit].Value <= upper.PrimeSum {
					return upper, fmt.Errorf("two lower coincidences occur in the jump at %d", p)
				}
			}
			upper.LastPrime = p
		}
		if p == 2 {
			p = 3
		} else {
			p += 2
		}
	}
	if nextHit != len(hits) {
		return upper, fmt.Errorf("upper scan assigned %d of %d hits", nextHit, len(hits))
	}
	if anchor.PrimeCount != anchorCount || anchor.PrimeSum != anchorSum {
		return upper, fmt.Errorf("lower and upper scans disagree at cutoff %d", lowerCutoff)
	}
	return upper, nil
}

func crosscheckArchive(path string, hits []hit) (*archiveRecord, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var coverage struct {
		Rows []struct {
			Endpoint   uint64
			Index      uint64
			Sum        string
			UpperPrime uint64
			Below      uint64
			Above      uint64
		} `json:"all_triangular_nonprime_pairs"`
	}
	if err := json.Unmarshal(data, &coverage); err != nil {
		return nil, err
	}
	i := 0
	for _, row := range coverage.Rows {
		if row.Endpoint >= lowerCutoff {
			continue
		}
		if i == len(hits) {
			return nil, fmt.Errorf("archive has an extra hit at %d", row.Endpoint)
		}
		h := hits[i]
		if row.Endpoint != h.B || row.Index != h.T || row.Sum != strconv.FormatUint(h.Value, 10) ||
			row.UpperPrime != h.Prime || row.Below != h.Value-h.JumpLower || row.Above != h.JumpUpper-h.Value {
			return nil, fmt.Errorf("archive mismatch at row %d (computed cutoff %d)", i+1, h.B)
		}
		i++
	}
	if i != len(hits) {
		return nil, fmt.Errorf("archive matched %d of %d computed hits", i, len(hits))
	}
	return &archiveRecord{File: filepath.Base(path), SHA256: fmt.Sprintf("%x", sha256.Sum256(data)), Count: i}, nil
}

func run() error {
	archivePath := flag.String("archive", "", "optional archived JSON for comparison after the native computation")
	outputPath := flag.String("out", "", "write JSON results to this path; default is stdout")
	flag.Parse()
	runtime.GOMAXPROCS(1)
	if upperLimit*(upperLimit+1)/2 > uint64(1<<63-1) {
		return fmt.Errorf("scan limit exceeds the checked arithmetic range")
	}
	sieve := eratosthenes(upperLimit)
	hits, boundary := scanLower(sieve)
	if len(hits) == 0 || boundary.PrimeSum+boundary.NonprimeSum != lowerCutoff*(lowerCutoff+1)/2 {
		return fmt.Errorf("lower scan failed its boundary check")
	}
	upper, err := scanUpper(sieve, hits, boundary)
	if err != nil {
		return err
	}
	lastTop := hits[len(hits)-1].JumpUpper
	if lastTop >= boundary.NonprimeSum {
		return fmt.Errorf("last small jump top %d reaches C(%d)=%d", lastTop, lowerCutoff, boundary.NonprimeSum)
	}
	result := report{
		GoVersion: runtime.Version(), Workers: runtime.GOMAXPROCS(0), SieveBytes: uint64(len(sieve)) * 8,
		SmallCutoffs: [2]uint64{1, lowerCutoff - 1}, Boundary: boundary, Upper: upper, Hits: hits,
		MinTopGap: boundary.NonprimeSum - lastTop,
	}
	if *archivePath != "" {
		result.Archive, err = crosscheckArchive(*archivePath, hits)
		if err != nil {
			return err
		}
	}
	out := os.Stdout
	if *outputPath != "" {
		out, err = os.Create(*outputPath)
		if err != nil {
			return err
		}
		defer out.Close()
	}
	encoder := json.NewEncoder(out)
	encoder.SetIndent("", "  ")
	return encoder.Encode(result)
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
