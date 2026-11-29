// Recount both anchor tables by Eratosthenes, independently of libprimesieve.
package main

import (
	"encoding/json"
	"fmt"
	"math/big"
	"math/bits"
	"os"
	"strconv"
)

type row [3]json.Number

func number(n json.Number) uint64 {
	v, err := strconv.ParseUint(n.String(), 10, 64)
	if err != nil {
		panic(err)
	}
	return v
}

func sum(n json.Number) *big.Int {
	v, ok := new(big.Int).SetString(n.String(), 10)
	if !ok {
		panic("invalid sum")
	}
	return v
}

func audit(rows []row) {
	ends := make([]uint64, len(rows))
	for i, r := range rows {
		ends[i] = number(r[0])
		if i > 0 && ends[i] <= ends[i-1] {
			panic("unordered cutoffs")
		}
	}
	start := ends[0]
	stop := ends[len(ends)-1]
	if start < 3 || stop <= start || stop > 1_000_000_000_000_000 {
		panic("unsupported span")
	}
	var root uint64 = 1
	for (root+1)*(root+1) <= stop {
		root++
	}
	baseMarks := make([]bool, root+1)
	var base, next []uint64
	for p := uint64(3); p <= root; p += 2 {
		if baseMarks[p] {
			continue
		}
		for n := p * p; n <= root; n += 2 * p {
			baseMarks[n] = true
		}
		base = append(base, p)
		first := max(p*p, ((start+1+p-1)/p)*p)
		if first%2 == 0 {
			first += p
		}
		next = append(next, first)
	}
	var count, upper, lower uint64
	checkpoint := 1
	check := func() {
		got := new(big.Int).Lsh(new(big.Int).SetUint64(upper), 64)
		got.Add(got, new(big.Int).SetUint64(lower))
		expected := new(big.Int).Sub(sum(rows[checkpoint][2]), sum(rows[checkpoint-1][2]))
		if got.Cmp(expected) != 0 || count != number(rows[checkpoint][1])-number(rows[checkpoint-1][1]) {
			panic(fmt.Sprintf("checkpoint mismatch at %s", rows[checkpoint][0]))
		}
		count, upper, lower = 0, 0, 0
		checkpoint++
	}
	const slots = uint64(1 << 20)
	marks := make([]bool, slots)
	for lo := (start + 1) | 1; lo <= stop; lo += 2 * slots {
		hi := min(stop+1, lo+2*slots)
		size := (hi - lo + 1) / 2
		clear(marks[:size])
		for i, p := range base {
			n := next[i]
			for ; n < hi; n += 2 * p {
				marks[(n-lo)/2] = true
			}
			next[i] = n
		}
		for i := uint64(0); i < size; i++ {
			n := lo + 2*i
			for checkpoint < len(rows) && ends[checkpoint] < n {
				check()
			}
			if !marks[i] {
				count++
				var carry uint64
				lower, carry = bits.Add64(lower, n, 0)
				upper += carry
			}
		}
	}
	for checkpoint < len(rows) {
		check()
	}
	fmt.Println(len(rows)-1, "verified intervals through", stop)
}

func main() {
	if len(os.Args) != 2 {
		panic("usage: audit_prefix_anchor_table table.json")
	}
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	defer f.Close()
	var table struct{ Upper, Lower []row }
	if err := json.NewDecoder(f).Decode(&table); err != nil {
		panic(err)
	}
	audit(table.Upper)
	audit(table.Lower)
}
