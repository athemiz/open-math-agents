package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"os/exec"
	"strconv"
	"strings"
)

const blockWidth = uint64(1 << 18)

type weightedBlock struct {
	count uint64
	mass  big.Int
}

func natural(n uint64) *big.Int { return new(big.Int).SetUint64(n) }

func triangle(n uint64) *big.Int {
	return new(big.Int).Rsh(new(big.Int).Mul(natural(n), natural(n+1)), 1)
}

func nonprimeSum(n uint64, mass *big.Int) *big.Int {
	return new(big.Int).Sub(triangle(n), mass)
}

func streamPrimes(executable string, low, high uint64, visit func(uint64)) {
	if low >= high {
		return
	}
	cmd := exec.Command(executable, strconv.FormatUint(low+1, 10), strconv.FormatUint(high, 10), "-p", "-q", "-t1")
	output, err := cmd.StdoutPipe()
	if err != nil {
		panic(err)
	}
	cmd.Stderr = os.Stderr
	if err := cmd.Start(); err != nil {
		panic(err)
	}
	last := low
	scanner := bufio.NewScanner(output)
	for scanner.Scan() {
		p, err := strconv.ParseUint(scanner.Text(), 10, 64)
		if err != nil || p <= last || p > high {
			panic(fmt.Sprintf("unexpected primesieve output %q", scanner.Text()))
		}
		visit(p)
		last = p
	}
	if err := scanner.Err(); err != nil {
		panic(err)
	}
	if err := cmd.Wait(); err != nil {
		panic(err)
	}
}

var mrBases = [...]uint64{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}

func mulMod(a, b, modulus uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	_, remainder := bits.Div64(hi, lo, modulus)
	return remainder
}

func expMod(b, e, modulus uint64) uint64 {
	v := uint64(1)
	for e != 0 {
		if e&1 != 0 {
			v = mulMod(v, b, modulus)
		}
		b = mulMod(b, b, modulus)
		e >>= 1
	}
	return v
}

// The first twelve prime bases are deterministic on uint64 by Sorenson–Webster.
func isPrime(n uint64) bool {
	if n < 2 {
		return false
	}
	for _, p := range mrBases {
		if n%p == 0 {
			return n == p
		}
	}
	doublings := bits.TrailingZeros64(n - 1)
	odd := (n - 1) >> doublings
	for _, p := range mrBases {
		v := expMod(p, odd, n)
		if v == 1 || v == n-1 {
			continue
		}
		for i := 1; i < doublings && v != n-1; i++ {
			v = mulMod(v, v, n)
		}
		if v != n-1 {
			return false
		}
	}
	return true
}

func smallPrimes() []uint64 {
	const limit = 8192
	var composite [limit + 1]bool
	var primes []uint64
	for j := uint64(2); j <= limit; j++ {
		if composite[j] {
			continue
		}
		primes = append(primes, j)
		for multiple := j * j; multiple <= limit; multiple += j {
			composite[multiple] = true
		}
	}
	return primes
}

func independentPrimes(low, high uint64, visit func(uint64)) {
	primes := smallPrimes()
	composite := make([]bool, blockWidth)
	for left := low; left < high; {
		right := min(left+blockWidth, high)
		width := right - left
		clear(composite[:width])
		for _, p := range primes {
			first := max(p*p, (left/p+1)*p)
			for multiple := first; multiple <= right; multiple += p {
				composite[multiple-left-1] = true
			}
		}
		for offset := uint64(0); offset < width; offset++ {
			position := left + offset + 1
			if !composite[offset] && isPrime(position) {
				visit(position)
			}
		}
		left = right
	}
}

func bracketWindow(a uint64, target, anchorMass *big.Int) (uint64, uint64) {
	residual := new(big.Int).Sub(target, nonprimeSum(a, anchorMass))
	magnitude := new(big.Int).Abs(residual)
	span := new(big.Int).Quo(magnitude, natural(a))
	if !span.IsUint64() || span.Uint64() >= a/8 {
		panic("anchor is too far from the target")
	}
	width := 4*(span.Uint64()+1) + 64
	if residual.Sign() <= 0 {
		return a - width, a
	}
	return a, a + width
}

func computeBracket(executable string, target, anchorMass *big.Int, a uint64) map[string]any {
	low, high := bracketWindow(a, target, anchorMass)
	blocks := make([]weightedBlock, (high-low+blockWidth-1)/blockWidth)
	var full, term big.Int
	streamPrimes(executable, low, high, func(p uint64) {
		block := &blocks[(p-low-1)/blockWidth]
		block.count++
		block.mass.Add(&block.mass, term.SetUint64(p))
		full.Add(&full, &term)
	})
	prefixAtLow := new(big.Int).Set(anchorMass)
	if a == high {
		prefixAtLow.Sub(prefixAtLow, &full)
	}
	prefixAtHigh := new(big.Int).Add(prefixAtLow, &full)
	if nonprimeSum(low, prefixAtLow).Cmp(target) >= 0 || nonprimeSum(high, prefixAtHigh).Cmp(target) < 0 {
		panic("the computed interval does not bracket the target")
	}
	for rank, block := range blocks {
		left := low + uint64(rank)*blockWidth
		right := min(left+blockWidth, high)
		blockEnd := new(big.Int).Add(prefixAtLow, &block.mass)
		if nonprimeSum(right, blockEnd).Cmp(target) < 0 {
			prefixAtLow.Set(blockEnd)
			continue
		}
		result := recoverCutoff(left, right, &block, prefixAtLow, target)
		b := result["cutoff"].(uint64)
		pAt, ok := new(big.Int).SetString(result["prime_sum_at"].(string), 10)
		if !ok {
			panic("invalid weighted endpoint")
		}
		var independentSum big.Int
		var independentCount uint64
		transferLow, transferHigh := min(a, b), max(a, b)
		independentPrimes(transferLow, transferHigh, func(p uint64) {
			independentSum.Add(&independentSum, term.SetUint64(p))
			independentCount++
		})
		var native weightedBlock
		streamPrimes(executable, transferLow, transferHigh, func(p uint64) {
			native.mass.Add(&native.mass, term.SetUint64(p))
			native.count++
		})
		primarySum := new(big.Int).Sub(anchorMass, pAt)
		primarySum.Abs(primarySum)
		if primarySum.Cmp(&independentSum) != 0 || native.mass.Cmp(&independentSum) != 0 || native.count != independentCount {
			panic("independent sum between anchor and cutoff disagrees")
		}
		result["anchor"] = a
		result["anchor_prime_sum"] = anchorMass.String()
		result["anchor_residual"] = new(big.Int).Sub(target, nonprimeSum(a, anchorMass)).String()
		result["interval_start_exclusive"] = low
		result["interval_end_inclusive"] = high
		result["interval_prime_sum"] = full.String()
		result["independent_prime_sum_anchor_to_cutoff"] = independentSum.String()
		result["independent_prime_count_anchor_to_cutoff"] = independentCount
		result["primesieve_prime_sum_anchor_to_cutoff"] = native.mass.String()
		result["primesieve_prime_count_anchor_to_cutoff"] = native.count
		return result
	}
	panic("no crossing block")
}

func recoverCutoff(left, right uint64, block *weightedBlock, prefixAtLow, target *big.Int) map[string]any {
	mask := make([]bool, right-left)
	var count uint64
	var mass, term big.Int
	independentPrimes(left, right, func(p uint64) {
		mask[p-left-1] = true
		count++
		mass.Add(&mass, term.SetUint64(p))
	})
	if count != block.count || mass.Cmp(&block.mass) != 0 {
		panic("independent check of the crossing block disagrees")
	}
	var at, before, p big.Int
	at.Set(nonprimeSum(left, prefixAtLow))
	p.Set(prefixAtLow)
	for i, isPrime := range mask {
		n := left + uint64(i) + 1
		term.SetUint64(n)
		if isPrime {
			p.Add(&p, &term)
			continue
		}
		before.Set(&at)
		at.Add(&at, &term)
		if at.Cmp(target) >= 0 {
			if nonprimeSum(n, &p).Cmp(&at) != 0 || before.Cmp(target) >= 0 {
				panic("failed arithmetic check at the cutoff")
			}
			return map[string]any{
				"target": target.String(), "cutoff": n, "prime_sum_at": p.String(),
				"nonprime_sum_before": before.String(), "nonprime_sum_at": at.String(),
				"lower_gap":                      new(big.Int).Sub(target, &before).String(),
				"upper_gap":                      new(big.Int).Sub(&at, target).String(),
				"crossing_block_start_exclusive": left, "crossing_block_end_inclusive": right,
				"crossing_block_prime_count": count, "crossing_block_prime_sum": mass.String(),
			}
		}
	}
	panic("the cut cannot be found in the crossing block")
}

func pellValue(n int) (*big.Int, *big.Int, *big.Int) {
	u, a := big.NewInt(1), big.NewInt(0)
	for i := 0; i < n; i++ {
		nextU := new(big.Int).Add(new(big.Int).Mul(u, big.NewInt(15)), new(big.Int).Mul(a, big.NewInt(224)))
		a.Add(u, new(big.Int).Mul(a, big.NewInt(15)))
		u = nextU
	}
	t := new(big.Int).Rsh(new(big.Int).Sub(u, big.NewInt(1)), 1)
	y := new(big.Int).Mul(new(big.Int).Mul(a, a), big.NewInt(28))
	return t, a, y
}

func main() {
	primesieve := flag.String("primesieve", "", "path to the primesieve command")
	anchorFile := flag.String("anchor-output", "", "primesum stdout file with the weighted sum on its first line")
	anchor := flag.Uint64("anchor", 3975806887723900000, "even anchor for the weighted prime sum")
	index := flag.Uint64("index", 0, "optional triangular index for a separate test case")
	flag.Parse()
	if *primesieve == "" || *anchorFile == "" || *anchor < 256 || *anchor%2 != 0 {
		panic("provide primesieve, the anchor output file and an even anchor above 256")
	}
	raw, err := os.ReadFile(*anchorFile)
	if err != nil {
		panic(err)
	}
	values := strings.Fields(string(raw))
	if len(values) == 0 {
		panic("empty anchor output")
	}
	mass, ok := new(big.Int).SetString(values[0], 10)
	if !ok || mass.Sign() <= 0 || mass.Cmp(triangle(*anchor)) >= 0 {
		panic("invalid anchor output")
	}
	t := *index
	if t == 0 {
		expected, _, _ := pellValue(13)
		t = expected.Uint64()
	}
	target := triangle(t)
	result := computeBracket(*primesieve, target, mass, *anchor)
	result["triangular_index"] = t
	if *index == 0 {
		_, a, expected := pellValue(13)
		if target.Cmp(expected) != 0 {
			panic("the Pell formula disagrees with the triangular value")
		}
		next, _, nextValue := pellValue(14)
		result["pell_index"] = 13
		result["pell_square_root_of_quotient"] = a.String()
		result["next_triangular_index"] = next.String()
		result["next_value"] = nextValue.String()
	}
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(result); err != nil {
		panic(err)
	}
}
