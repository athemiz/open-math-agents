// Scan prime partial sums strictly after a known endpoint. 128-bit sums
// and products are stored in two uint64 limbs, with a separate final check.
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"os"
	"os/exec"
	"strconv"
	"strings"
)

type wide struct{ hi, lo uint64 }

func split(n *big.Int) wide {
	if n.Sign() < 0 || n.BitLen() > 128 {
		panic("outside uint128")
	}
	return wide{new(big.Int).Rsh(new(big.Int).Set(n), 64).Uint64(), n.Uint64()}
}
func (a wide) integer() *big.Int {
	h := new(big.Int).Lsh(new(big.Int).SetUint64(a.hi), 64)
	return h.Or(h, new(big.Int).SetUint64(a.lo))
}
func (a wide) plus(n uint64) wide {
	lo, c := bits.Add64(a.lo, n, 0)
	hi, v := bits.Add64(a.hi, 0, c)
	if v != 0 {
		panic("sum overflow")
	}
	return wide{hi, lo}
}
func (a wide) cmp(b wide) int {
	if a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo) {
		return -1
	}
	if a == b {
		return 0
	}
	return 1
}
func triangular(n uint64) wide {
	var a, b uint64
	if n%2 == 0 {
		a, b = n/2, n+1
	} else {
		a, b = n, (n+1)/2
	}
	hi, lo := bits.Mul64(a, b)
	return wide{hi, lo}
}
func (a wide) index() (uint64, bool) {
	n := uint64(math.Sqrt(2 * (math.Ldexp(float64(a.hi), 64) + float64(a.lo))))
	for triangular(n).cmp(a) > 0 {
		n--
	}
	for triangular(n+1).cmp(a) <= 0 {
		n++
	}
	return n, triangular(n) == a
}
func exact(exe string, n uint64) wide {
	raw, err := exec.Command(exe, strconv.FormatUint(n, 10), "-t2").Output()
	if err != nil {
		panic(err)
	}
	val, ok := new(big.Int).SetString(strings.TrimSpace(string(raw)), 10)
	if !ok {
		panic("invalid primesum output")
	}
	return split(val)
}
func main() {
	start := flag.Uint64("start", 20000000000000, "exclusive lower prime endpoint")
	end := flag.Uint64("end", 20020000000000, "inclusive upper prime endpoint")
	exe := flag.String("primesum", "", "absolute path to primesum executable")
	flag.Parse()
	if *start < 2 || *end <= *start || *end > 1_000_000_000_000_000 {
		panic("supported endpoint range: 2 to 10^15")
	}
	initial := exact(*exe, *start)
	sum := initial
	capBase := uint64(math.Sqrt(float64(*end))) + 1
	for capBase*capBase < *end {
		capBase++
	}
	sieve := make([]bool, capBase+1)
	base := []uint64{}
	for p := uint64(3); p <= capBase; p += 2 {
		if sieve[p] {
			continue
		}
		base = append(base, p)
		for n := p * p; n <= capBase; n += 2 * p {
			sieve[n] = true
		}
	}
	const slots = uint64(1 << 20)
	marks := make([]bool, slots)
	lo := *start + 1
	if lo%2 == 0 {
		lo++
	}
	type hit struct {
		Prime uint64
		Index uint64
		Sum   string
	}
	hits := []hit{}
	count := uint64(0)
	for ; lo <= *end; lo += 2 * slots {
		top := min(*end+1, lo+2*slots)
		size := (top - lo + 1) / 2
		clear(marks)
		for _, p := range base {
			if p*p >= top {
				break
			}
			first := max(p*p, ((lo+p-1)/p)*p)
			if first%2 == 0 {
				first += p
			}
			for j := (first - lo) / 2; j < size; j += p {
				marks[j] = true
			}
		}
		for i := uint64(0); i < size; i++ {
			if marks[i] {
				continue
			}
			p := lo + 2*i
			sum = sum.plus(p)
			count++
			if n, ok := sum.index(); ok {
				hits = append(hits, hit{p, n, sum.integer().String()})
			}
		}
	}
	if sum != exact(*exe, *end) {
		panic("prime sum differs from independent primesum endpoint")
	}
	data := map[string]any{"start_exclusive": *start, "end_inclusive": *end,
		"sum_at_start": initial.integer().String(), "sum_at_end": sum.integer().String(),
		"primes_examined": count, "triangular_prime_sums": hits}
	if err := json.NewEncoder(os.Stdout).Encode(data); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
