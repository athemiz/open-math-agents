// Search an inclusive window around a prime of known exact prefix sum.
// "gaps" uses primesieve and divisor pairs. "steps" uses an independent
// odd-only segmented sieve and updates the triangular ceiling at each step.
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
	"sort"
	"strconv"
)

type wide struct{ hi, lo uint64 }

func multiply(a, b uint64) wide {
	hi, lo := bits.Mul64(a, b)
	return wide{hi, lo}
}

func (x wide) add(n uint64) wide {
	lo, carry := bits.Add64(x.lo, n, 0)
	return wide{x.hi + carry, lo}
}

func (x wide) sub(n uint64) wide {
	lo, borrow := bits.Sub64(x.lo, n, 0)
	hi, overflow := bits.Sub64(x.hi, 0, borrow)
	if overflow != 0 {
		panic("negative prime sum")
	}
	return wide{hi, lo}
}

func (x wide) doubled() wide { return wide{x.hi<<1 | x.lo>>63, x.lo << 1} }
func (x wide) gt(y wide) bool {
	return x.hi > y.hi || (x.hi == y.hi && x.lo > y.lo)
}

func (x wide) big() *big.Int {
	return new(big.Int).Add(new(big.Int).Lsh(new(big.Int).SetUint64(x.hi), 64),
		new(big.Int).SetUint64(x.lo))
}

func triangle(n uint64) *big.Int {
	return new(big.Int).Rsh(multiply(n, n+1).big(), 1)
}

func ceiling(b uint64, sum wide) (uint64, uint64) {
	c := new(big.Int).Sub(triangle(b), sum.big())
	d := new(big.Int).Add(new(big.Int).Lsh(new(big.Int).Set(c), 3), big.NewInt(1))
	t := (d.Sqrt(d).Uint64() - 1) / 2
	excess := new(big.Int).Sub(triangle(t), c)
	if excess.Sign() < 0 {
		t++
		excess.Add(excess, new(big.Int).SetUint64(t))
	}
	if excess.Uint64() >= t || t >= b {
		panic("invalid triangular ceiling")
	}
	return t, excess.Uint64()
}

type hit struct {
	Endpoint uint64
	Index    uint64
	Sum      string
}

type result struct {
	Method       string
	Start        uint64
	Anchor       uint64
	End          uint64
	RangeSize    uint64
	LeftPrimes   uint64 // [Start, Anchor]
	RightPrimes  uint64 // (Anchor, End]
	PBeforeStart string
	PAtAnchor    string
	PAtEnd       string
	Hits         []hit
}

func record(hits *[]hit, b, t uint64) {
	*hits = append(*hits, hit{b, t, triangle(t).String()})
}

func eachPrime(exe string, lo, hi uint64, visit func(uint64)) {
	if lo > hi {
		return
	}
	command := exec.Command(exe, strconv.FormatUint(lo, 10), strconv.FormatUint(hi, 10),
		"--print", "--threads=1")
	command.Stderr = os.Stderr
	pipe, err := command.StdoutPipe()
	if err != nil {
		panic(err)
	}
	if err := command.Start(); err != nil {
		panic(err)
	}
	reader := bufio.NewScanner(pipe)
	reader.Split(bufio.ScanWords)
	var previous uint64
	for reader.Scan() {
		var prime uint64
		for _, ch := range reader.Bytes() {
			if ch < '0' || ch > '9' {
				panic("unexpected primesieve output")
			}
			prime = 10*prime + uint64(ch-'0')
		}
		if prime < lo || prime > hi || prime <= previous {
			panic("invalid or unordered prime from primesieve")
		}
		previous = prime
		visit(prime)
	}
	if err := reader.Err(); err != nil {
		panic(err)
	}
	if err := command.Wait(); err != nil {
		panic(err)
	}
}

func scanGaps(out *result, atAnchor wide, exe string) {
	before := atAnchor
	var leftPrimes []uint64
	eachPrime(exe, out.Start, out.Anchor, func(p uint64) {
		leftPrimes = append(leftPrimes, p)
		before = before.sub(p)
	})
	if len(leftPrimes) == 0 || leftPrimes[len(leftPrimes)-1] != out.Anchor {
		panic("anchor is not prime")
	}
	out.LeftPrimes = uint64(len(leftPrimes))
	out.PBeforeStart = before.big().String()
	sum := before
	position := out.Start - 1
	t, _ := ceiling(position, sum)
	h := position - t
	gap := func(end uint64) {
		if end <= position {
			return
		}
		doubleSum := sum.doubled()
		upper := h
		// In a prime gap the real smaller factor is decreasing in b.
		for h > 0 && multiply(h, 2*end+1-h).gt(doubleSum) {
			h--
		}
		for factor := upper; factor >= h && factor != 0; factor-- {
			if doubleSum.hi >= factor {
				continue
			}
			other, rem := bits.Div64(doubleSum.hi, doubleSum.lo, factor)
			if rem != 0 || other <= factor || other > 2*end || (factor+other)%2 == 0 {
				continue
			}
			b := (factor + other - 1) / 2
			if position < b && b <= end {
				record(&out.Hits, b, b-factor)
			}
		}
		position = end
	}
	advance := func(p uint64) {
		gap(p - 1)
		position = p
		h++ // The triangular ceiling stays fixed when the endpoint is prime.
		sum = sum.add(p)
	}
	for _, p := range leftPrimes {
		advance(p)
	}
	if sum != atAnchor {
		panic("gap scan did not reproduce the anchor")
	}
	anchorIndex, _ := ceiling(out.Anchor, sum)
	if h != out.Anchor-anchorIndex {
		panic("gap state does not match the anchor ceiling")
	}
	eachPrime(exe, out.Anchor+1, out.End, func(p uint64) {
		advance(p)
		out.RightPrimes++
	})
	gap(out.End)
	endIndex, _ := ceiling(out.End, sum)
	if h != out.End-endIndex {
		panic("gap state does not match the final ceiling")
	}
	out.PAtEnd = sum.big().String()
}

func basePrimes(end uint64) []uint32 {
	radius := new(big.Int).Sqrt(new(big.Int).SetUint64(end)).Uint64()
	marked := make([]bool, radius/2+1)
	var primes []uint32
	for p := uint64(3); p <= radius; p += 2 {
		if marked[p/2] {
			continue
		}
		primes = append(primes, uint32(p))
		for j := p * p; j <= radius; j += 2 * p {
			marked[j/2] = true
		}
	}
	return primes
}

// The sieve only stores the odd numbers of a segment.
func markOdds(lo, hi uint64, base []uint32, buffer []bool) (uint64, []bool) {
	first := lo | 1
	if first > hi {
		return first, buffer[:0]
	}
	marked := buffer[:(hi-first)/2+1]
	clear(marked)
	for _, small := range base {
		p := uint64(small)
		if p*p > hi {
			break
		}
		begin := max(p*p, (first+p-1)/p*p)
		if begin%2 == 0 {
			begin += p
		}
		for j := (begin - first) / 2; j < uint64(len(marked)); j += p {
			marked[j] = true
		}
	}
	return first, marked
}

func scanSteps(out *result, atAnchor wide) {
	const segment = 1 << 24
	base := basePrimes(out.End)
	buffer := make([]bool, segment/2)
	anchorIndex, anchorExcess := ceiling(out.Anchor, atAnchor)
	sum, t, excess := atAnchor, anchorIndex, anchorExcess
	for hi := out.Anchor; hi >= out.Start; {
		lo := out.Start
		if hi-out.Start+1 > segment {
			lo = hi - segment + 1
		}
		first, marked := markOdds(lo, hi, base, buffer)
		for b := hi; b >= lo; b-- {
			prime := b%2 == 1 && !marked[(b-first)/2]
			if b == out.Anchor && !prime {
				panic("anchor is not prime")
			}
			if prime {
				sum = sum.sub(b)
				out.LeftPrimes++
				continue
			}
			if excess == 0 {
				record(&out.Hits, b, t)
			}
			excess += b
			for excess >= t {
				excess -= t
				t--
			}
		}
		hi = lo - 1
	}
	wantT, wantE := ceiling(out.Start-1, sum)
	if t != wantT || excess != wantE {
		panic("backward state does not match the ceiling")
	}
	out.PBeforeStart = sum.big().String()

	sum, t, excess = atAnchor, anchorIndex, anchorExcess
	for lo := out.Anchor + 1; lo <= out.End; {
		hi := min(out.End, lo+segment-1)
		first, marked := markOdds(lo, hi, base, buffer)
		for b := lo; b <= hi; b++ {
			prime := b%2 == 1 && !marked[(b-first)/2]
			if prime {
				sum = sum.add(b)
				out.RightPrimes++
				continue
			}
			for excess < b {
				t++
				excess += t
			}
			excess -= b
			if excess == 0 {
				record(&out.Hits, b, t)
			}
		}
		lo = hi + 1
	}
	wantT, wantE = ceiling(out.End, sum)
	if t != wantT || excess != wantE {
		panic("forward state does not match the ceiling")
	}
	out.PAtEnd = sum.big().String()
}

func main() {
	lo := flag.Uint64("start", 0, "inclusive first integer")
	hi := flag.Uint64("end", 0, "inclusive last integer")
	q := flag.Uint64("anchor", 0, "prime in the window with known exact sum")
	sumArg := flag.String("sum", "", "decimal sum of primes up to and including anchor")
	method := flag.String("method", "gaps", "gaps or steps")
	exe := flag.String("primesieve", "primesieve", "path to primesieve for gaps")
	flag.Parse()
	if *lo < 6 || *q < *lo || *q > *hi || *hi >= 1<<60 {
		panic("require 6 <= start <= anchor <= end < 2^60")
	}
	qsum, ok := new(big.Int).SetString(*sumArg, 10)
	if !ok || qsum.Sign() <= 0 || qsum.Cmp(triangle(*q)) >= 0 {
		panic("invalid prime sum")
	}
	atAnchor := wide{new(big.Int).Rsh(new(big.Int).Set(qsum), 64).Uint64(), qsum.Uint64()}
	out := result{Method: *method, Start: *lo, Anchor: *q, End: *hi, RangeSize: *hi - *lo + 1,
		PAtAnchor: qsum.String(), Hits: []hit{}}
	switch *method {
	case "gaps":
		scanGaps(&out, atAnchor, *exe)
	case "steps":
		scanSteps(&out, atAnchor)
	default:
		panic("unknown scan method")
	}
	sort.Slice(out.Hits, func(i, j int) bool { return out.Hits[i].Endpoint < out.Hits[j].Endpoint })
	encoder := json.NewEncoder(os.Stdout)
	encoder.SetIndent("", "  ")
	if err := encoder.Encode(out); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
