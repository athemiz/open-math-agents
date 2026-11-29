// Check 5-smooth forms at every triangular nonprime cutoff in the finite range.
package main

import (
	"crypto/sha256"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
)

const limit uint64 = 1_500_000_000
const firstChecked uint64 = 4
const segmentOdds = 1 << 20

type hit struct {
	B           uint64   `json:"B"`
	T           uint64   `json:"t"`
	PrimeSum    uint64   `json:"prime_sum"`
	NonprimeSum uint64   `json:"nonprime_sum"`
	GCD         uint64   `json:"gcd"`
	M           uint64   `json:"m"`
	N           uint64   `json:"n"`
	Difference  uint64   `json:"m_minus_n"`
	Sum         uint64   `json:"m_plus_n"`
	Smooth      []string `json:"five_smooth_forms"`
}

type boundary struct {
	PrimeCount  uint64 `json:"prime_count"`
	LastPrime   uint64 `json:"last_prime"`
	PrimeSum    uint64 `json:"prime_sum"`
	NonprimeSum uint64 `json:"nonprime_sum"`
}

type archiveCheck struct {
	File   string `json:"file"`
	SHA256 string `json:"sha256"`
	Count  int    `json:"matching_records"`
}

type primeSumCheck struct {
	Algorithm string `json:"algorithm"`
	Threads   int    `json:"threads"`
	Cutoff    uint64 `json:"cutoff"`
	Value     uint64 `json:"prime_sum"`
}

type report struct {
	GoVersion      string         `json:"go_version"`
	Workers        int            `json:"workers"`
	Range          [2]uint64      `json:"cutoffs_inclusive"`
	SegmentBytes   int            `json:"segment_bytes"`
	SievePrimes    int            `json:"odd_base_primes"`
	CheckedCutoffs uint64         `json:"nonprime_cutoffs_checked"`
	Boundary       boundary       `json:"boundary"`
	SmoothCounts   [5]int         `json:"histogram_by_number_of_five_smooth_forms"`
	Hits           []hit          `json:"hits"`
	Violations     []uint64       `json:"violating_cutoffs"`
	Archive        *archiveCheck  `json:"archive_crosscheck,omitempty"`
	PrimeSum       *primeSumCheck `json:"primesum_crosscheck,omitempty"`
}

func sievePrimes() []uint64 {
	root := uint64(1)
	for (root+1)*(root+1) <= limit {
		root++
	}
	composite := make([]bool, (root>>1)+1)
	var primes []uint64
	for p := uint64(3); p <= root; p += 2 {
		if composite[p>>1] {
			continue
		}
		primes = append(primes, p)
		for n := p * p; n <= root; n += 2 * p {
			composite[n>>1] = true
		}
	}
	return primes
}

func markSegment(composite []uint64, primes []uint64, low, high uint64) {
	clear(composite)
	for _, p := range primes {
		first := p * p
		if first > high {
			break
		}
		if first < low {
			first = (low + p - 1) / p * p
			if first&1 == 0 {
				first += p
			}
		}
		for n := first; n <= high; n += 2 * p {
			slot := (n - low) >> 1
			composite[slot>>6] |= uint64(1) << (slot & 63)
		}
	}
}

func gcd(x, y uint64) uint64 {
	for y != 0 {
		x, y = y, x%y
	}
	return x
}

func fiveSmooth(n uint64) bool {
	if n == 0 {
		return false
	}
	for _, p := range [...]uint64{2, 3, 5} {
		for n%p == 0 {
			n /= p
		}
	}
	return n == 1
}

func classify(b, t, primeSum, nonprimeSum uint64) (hit, error) {
	if t >= b {
		return hit{}, fmt.Errorf("hit at B=%d has invalid triangular index %d", b, t)
	}
	x, y := b+t+1, b-t
	if x*y != 2*primeSum || t*(t+1)/2 != nonprimeSum {
		return hit{}, fmt.Errorf("hit at B=%d failed its exact identities", b)
	}
	g := gcd(x, y)
	m, n := x/g, y/g
	h := hit{
		B: b, T: t, PrimeSum: primeSum, NonprimeSum: nonprimeSum,
		GCD: g, M: m, N: n, Difference: m - n, Sum: m + n, Smooth: make([]string, 0, 4),
	}
	for _, form := range [...]struct {
		name  string
		value uint64
	}{{"m", h.M}, {"n", h.N}, {"m-n", h.Difference}, {"m+n", h.Sum}} {
		if fiveSmooth(form.value) {
			h.Smooth = append(h.Smooth, form.name)
		}
	}
	return h, nil
}

func scan() (report, error) {
	primes := sievePrimes()
	composite := make([]uint64, segmentOdds/64)
	result := report{
		GoVersion: runtime.Version(), Workers: runtime.GOMAXPROCS(0), Range: [2]uint64{firstChecked, limit},
		SegmentBytes: len(composite) * 8, SievePrimes: len(primes),
		Boundary: boundary{PrimeCount: 1, LastPrime: 2, PrimeSum: 2, NonprimeSum: 1},
		Hits:     make([]hit, 0), Violations: make([]uint64, 0),
	}
	var rank, triangular uint64 = 1, 1
	for low := uint64(3); low <= limit; low += 2 * segmentOdds {
		high := min(low+2*segmentOdds-1, limit)
		markSegment(composite, primes, low, high)
		for b := low; b <= high; b++ {
			slot := (b - low) >> 1
			if b&1 != 0 && composite[slot>>6]&(uint64(1)<<(slot&63)) == 0 {
				result.Boundary.PrimeCount++
				result.Boundary.LastPrime = b
				result.Boundary.PrimeSum += b
				continue
			}
			result.Boundary.NonprimeSum += b
			if b < firstChecked {
				continue
			}
			result.CheckedCutoffs++
			// The first triangular number at or above the running sum is a hit exactly at equality.
			for triangular < result.Boundary.NonprimeSum {
				rank++
				triangular += rank
			}
			if triangular != result.Boundary.NonprimeSum {
				continue
			}
			h, err := classify(b, rank, result.Boundary.PrimeSum, triangular)
			if err != nil {
				return report{}, err
			}
			result.Hits = append(result.Hits, h)
			result.SmoothCounts[len(h.Smooth)]++
			if len(h.Smooth) > 2 {
				result.Violations = append(result.Violations, b)
			}
		}
	}
	if result.Boundary.PrimeSum+result.Boundary.NonprimeSum != limit*(limit+1)/2 ||
		result.Boundary.PrimeCount+result.CheckedCutoffs+1 != limit {
		return report{}, fmt.Errorf("the scan boundary failed its partition checks")
	}
	return result, nil
}

func compareArchive(path string, hits []hit) (*archiveCheck, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var archive struct {
		Rows []struct {
			Endpoint uint64
			Index    uint64
			Sum      string
		} `json:"all_triangular_nonprime_pairs"`
	}
	if err := json.Unmarshal(data, &archive); err != nil {
		return nil, err
	}
	i := 0
	for _, row := range archive.Rows {
		if row.Endpoint < firstChecked || row.Endpoint > limit {
			continue
		}
		if i == len(hits) || row.Endpoint != hits[i].B || row.Index != hits[i].T ||
			row.Sum != strconv.FormatUint(hits[i].NonprimeSum, 10) {
			return nil, fmt.Errorf("archive disagrees at B=%d", row.Endpoint)
		}
		i++
	}
	if i != len(hits) {
		return nil, fmt.Errorf("archive matched %d out of %d computed hits", i, len(hits))
	}
	return &archiveCheck{File: filepath.Base(path), SHA256: fmt.Sprintf("%x", sha256.Sum256(data)), Count: i}, nil
}

func comparePrimeSum(path string, expected uint64) (*primeSumCheck, error) {
	cmd := exec.Command(path, strconv.FormatUint(limit, 10), "--deleglise_rivat", "--threads=1")
	output, err := cmd.CombinedOutput()
	if err != nil {
		return nil, fmt.Errorf("primesum failed: %w: %s", err, strings.TrimSpace(string(output)))
	}
	value, err := strconv.ParseUint(strings.TrimSpace(string(output)), 10, 64)
	if err != nil {
		return nil, err
	}
	if value != expected {
		return nil, fmt.Errorf("primesum gave %d at the boundary, expected %d", value, expected)
	}
	return &primeSumCheck{Algorithm: "Deleglise-Rivat", Threads: 1, Cutoff: limit, Value: value}, nil
}

func run() error {
	archivePath := flag.String("archive", "", "compare with this archive after computing the hits")
	primeSumPath := flag.String("primesum", "", "optional primesum executable for a boundary comparison")
	outputPath := flag.String("out", "", "write the JSON report to this file instead of stdout")
	flag.Parse()
	runtime.GOMAXPROCS(1)
	result, err := scan()
	if err != nil {
		return err
	}
	if *archivePath != "" {
		result.Archive, err = compareArchive(*archivePath, result.Hits)
		if err != nil {
			return err
		}
	}
	if *primeSumPath != "" {
		result.PrimeSum, err = comparePrimeSum(*primeSumPath, result.Boundary.PrimeSum)
		if err != nil {
			return err
		}
	}
	data, err := json.MarshalIndent(result, "", "  ")
	if err != nil {
		return err
	}
	data = append(data, '\n')
	if *outputPath == "" {
		_, err = os.Stdout.Write(data)
	} else {
		err = os.WriteFile(*outputPath, data, 0644)
	}
	if err != nil {
		return err
	}
	if len(result.Violations) != 0 {
		return fmt.Errorf("found more than two 5-smooth forms at %v", result.Violations)
	}
	return nil
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
