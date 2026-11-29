#include "crivo_em_blocos.c"

#ifdef _WIN32
int rank_dll_entry(void *module, unsigned long reason, void *reserved) {
    (void) module;
    (void) reason;
    (void) reserved;
    return 1;
}
#endif

/* Does (a+i*b) mod modulus ever lie in [0, high], for 0 <= i < count?
   After reversing if necessary, residues increase between wraps. Only the
   first residue after each wrap needs testing, on a smaller modulus. */
EXPORT int has_small_residue(uint64_t count, uint64_t modulus, uint64_t a,
                            uint64_t b, uint64_t high) {
    while (count) {
        if (a <= high) return 1;
        if (!b || count == 1) return 0;
        if (b > modulus / 2) {
            a = (a + (count - 1) * b) % modulus;
            b = modulus - b;
            if (a <= high) return 1;
        }
        count = (a + (count - 1) * b) / modulus;
        if (!count) return 0;
        if (high >= b - 1) return 1;
        uint64_t old_mod = modulus % b;
        a = (a % b + b - old_mod) % b;
        modulus = b;
        b = old_mod ? b - old_mod : 0;
    }
    return 0;
}

/* The j-th prime (zero-based) has exactly prime[j]-base-j-1 nonprimes
   to its left inside this block. Those ranks are monotone, with repeats. */
static uint64_t nonprime_offset(uint64_t base, const uint64_t *primes,
                               uint64_t k, uint64_t rank, uint64_t *preceding) {
    uint64_t lo = 0, hi = k;
    while (lo < hi) {
        uint64_t middle = lo + (hi - lo) / 2;
        if (primes[middle] - base - middle - 1 < rank)
            lo = middle + 1;
        else
            hi = middle;
    }
    *preceding = lo;
    return rank + lo;
}

static uint64_t partial_offsets(uint64_t base, const uint64_t *primes,
                                uint64_t k, uint64_t offsets, uint64_t count) {
    if (count <= k - count) {
        uint64_t result = 0;
        for (uint64_t i = 0; i < count; ++i) result += primes[i] - base;
        return result;
    }
    for (uint64_t i = count; i < k; ++i) offsets -= primes[i] - base;
    return offsets;
}

/* After rank m, let t+m+d be the first index whose triangular value reaches
   the prefix. Each nonprime increases that index by at least one, so d is
   nondecreasing. Thus its final value bounds d throughout the block.

   With nonprime offsets x_1,...,x_m, put e=sum(x_i)-T(m). At most k primes
   precede each x_i, so 0 <= e <= m*k. Equality requires

       r+d*t-m*gap = e-d*m-T(d).

   Because the right side lies in [-neg,pos] with neg+pos < gap, each d
   gives at most one rank. Check that rank with its exact offsets. */
static void rank_block(uint64_t base, uint64_t width, const uint64_t *primes,
                       uint64_t k, uint64_t offsets, scan_state *s, record_hit hit,
                       uint64_t *tested_ranks) {
    uint64_t t = s->index, r = s->residual, gap = base - t, total = width-k;
    if (!t || !gap || gap > t || k > t - gap) {
        inspect(base, width, primes, k, s, hit, 0, 0);
        ++s->inspected_blocks;
        return;
    }

    advance(base, width, k, offsets, s);
    uint64_t last_d = s->index - t - total;
    uint64_t pos = total * k;
    uint64_t neg = total * last_d + tri(last_d);
    if (pos + neg + 1 >= gap) {
        s->index = t;
        s->residual = r;
        inspect(base, width, primes, k, s, hit, 0, 0);
        ++s->inspected_blocks;
        return;
    }

    uint64_t step = t % gap;
    if (!has_small_residue(last_d + 1, gap, (r + neg) % gap, step, pos + neg)) {
        ++s->rejected_blocks;
        return;
    }

    ++s->inspected_blocks;
    uint64_t residue = r % gap;
    for (uint64_t d = 0, v = r; d <= last_d; ++d, v += t) {
        if (residue <= pos || residue >= gap - neg) {
            uint64_t rank = v / gap + (residue >= gap - neg);
            if (rank > 0 && rank <= total) {
                uint64_t count;
                uint64_t cutoff = nonprime_offset(base, primes, k, rank, &count);
                uint64_t sum = partial_offsets(base, primes, k, offsets, count);
                uint64_t error = tri(cutoff) - sum - tri(rank);
                ++*tested_ranks;
                if (v + d * rank + tri(d) == rank * gap + error)
                    hit(base + cutoff, t + rank + d);
            }
        }
        residue += step;
        if (residue >= gap) residue -= gap;
    }
}

EXPORT int scan_rank_blocks(uint64_t start, uint64_t stop, uint64_t width,
                            uint64_t *scratch, scan_state *s, record_hit hit,
                            uint64_t *tested_ranks) {
    if (start >= stop || !width || width > 131072 || s->index > start ||
        stop > (UINT64_MAX - 4 * width * width) / (width + 3) ||
        (s->index ? s->residual >= s->index : s->residual != 0))
        return 1;

    primesieve_iterator it;
    primesieve_init(&it);
    primesieve_jump_to(&it, start + 1, stop);
    uint64_t prime = primesieve_next_prime(&it);
    for (uint64_t base = start; base < stop;) {
        uint64_t length = stop - base < width ? stop - base : width;
        uint64_t k = 0, offsets = 0;
        while (prime <= base + length) {
            scratch[k++] = prime;
            offsets += prime - base;
            prime = primesieve_next_prime(&it);
        }
        if (it.is_error) {
            primesieve_free_iterator(&it);
            return 2;
        }
        s->primes += k;
        rank_block(base, length, scratch, k, offsets, s, hit, tested_ranks);
        base += length;
    }
    primesieve_free_iterator(&it);
    return 0;
}

/* Use the iterator's contiguous buffer directly. The block stops where the
   buffer stops, so adding the prime offsets never requires moving the primes. */
EXPORT int scan_rank_buffer(uint64_t start, uint64_t stop, uint64_t width,
                            scan_state *s, record_hit hit, uint64_t *tested_ranks) {
    if (start >= stop || !width || width > 131072 || s->index > start ||
        stop > (UINT64_MAX - 4 * width * width) / (width + 3) ||
        (s->index ? s->residual >= s->index : s->residual != 0))
        return 1;

    primesieve_iterator it;
    primesieve_init(&it);
    primesieve_jump_to(&it, start + 1, stop);
    uint64_t base = start;
    while (base < stop) {
        primesieve_generate_next_primes(&it);
        if (it.is_error) {
            primesieve_free_iterator(&it);
            return 2;
        }
        uint64_t last = it.primes[it.size - 1];
        uint64_t ceiling = last < stop ? last : stop;
        size_t begin = 0;
        while (base < ceiling) {
            uint64_t length = ceiling - base < width ? ceiling - base : width;
            uint64_t end = base + length;
            size_t finish = it.size;
            if (end < last) {
                size_t lo = begin, hi = finish;
                while (lo < hi) {
                    size_t middle = lo + (hi - lo) / 2;
                    if (it.primes[middle] <= end) lo = middle + 1;
                    else hi = middle;
                }
                finish = lo;
            }
            uint64_t offsets = 0;
            for (size_t i = begin; i < finish; ++i) offsets += it.primes[i] - base;
            uint64_t count = finish - begin;
            s->primes += count;
            rank_block(base, length, it.primes + begin, count, offsets, s, hit, tested_ranks);
            base = end;
            begin = finish;
        }
    }
    primesieve_free_iterator(&it);
    return 0;
}
