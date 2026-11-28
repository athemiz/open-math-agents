// An independent count of primes, used to verify the segmented sieve totals.
package main

import (
	"fmt"
	"math"
	"os"
	"strconv"
)

func sqrt(n int64) int64 {
	r := int64(math.Sqrt(float64(n)))
	for (r+1)*(r+1) <= n {
		r++
	}
	for r*r > n {
		r--
	}
	return r
}

func cbrt(n int64) int64 {
	r := int64(math.Cbrt(float64(n)))
	for (r+1)*(r+1)*(r+1) <= n {
		r++
	}
	for r*r*r > n {
		r--
	}
	return r
}

type counter struct {
	primes []int64
	small  []int32
	table  [][]int32
	cache  map[int64]int64
}

func newCounter(limit int64) *counter {
	c := &counter{small: make([]int32, limit+1), cache: make(map[int64]int64)}
	composite := make([]bool, limit+1)
	for n := int64(2); n <= limit; n++ {
		if !composite[n] {
			c.primes = append(c.primes, n)
			for m := n * n; m <= limit; m += n {
				composite[m] = true
			}
		}
		c.small[n] = int32(len(c.primes))
	}
	const width = 65536
	c.table = make([][]int32, 80)
	c.table[0] = make([]int32, width)
	for n := 0; n < width; n++ {
		c.table[0][n] = int32(n)
	}
	for a := 1; a < len(c.table); a++ {
		p := c.primes[a-1]
		c.table[a] = make([]int32, width)
		for n := 0; n < width; n++ {
			c.table[a][n] = c.table[a-1][n] - c.table[a-1][int64(n)/p]
		}
	}
	return c
}

func (c *counter) phi(n, a int64) int64 {
	if a == 0 {
		return n
	}
	if a < int64(len(c.table)) && n < int64(len(c.table[0])) {
		return int64(c.table[a][n])
	}
	if n < int64(len(c.small)) && c.primes[a-1]*c.primes[a-1] >= n {
		if n == 0 {
			return 0
		}
		return 1 + max(int64(c.small[n])-a, 0)
	}
	return c.phi(n, a-1) - c.phi(n/c.primes[a-1], a-1)
}

func (c *counter) count(n int64) int64 {
	if n < int64(len(c.small)) {
		return int64(c.small[n])
	}
	if cached, ok := c.cache[n]; ok {
		return cached
	}
	a, b, h := c.count(sqrt(sqrt(n))), c.count(sqrt(n)), c.count(cbrt(n))
	count := c.phi(n, a) + (b+a-2)*(b-a+1)/2
	for i := a; i < b; i++ {
		w := n / c.primes[i]
		count -= c.count(w)
		if i < h {
			limit := c.count(sqrt(w))
			for j := i; j < limit; j++ {
				count -= c.count(w/c.primes[j]) - j
			}
		}
	}
	c.cache[n] = count
	return count
}

func main() {
	var args []int64
	for _, raw := range os.Args[1:] {
		n, err := strconv.ParseInt(raw, 10, 64)
		if err != nil || n < 0 || n > 300_000_000_000_000 {
			panic("invalid endpoint")
		}
		args = append(args, n)
	}
	var limit int64 = 1000
	for _, n := range args {
		limit = max(limit, sqrt(n))
	}
	c := newCounter(limit)
	for _, n := range args {
		fmt.Println(n, c.count(n))
	}
}
