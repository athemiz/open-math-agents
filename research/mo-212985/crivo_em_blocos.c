/* Exact search for triangular nonprime prefix sums. Link against libprimesieve.
   The caller supplies the exact state at start and checks it again at stop. */
#include <stdint.h>
#include <primesieve/iterator.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

typedef struct {
    uint64_t index, residual, primes, rejected_blocks, inspected_blocks;
} scan_state;

typedef void (*record_hit)(uint64_t endpoint, uint64_t index);
typedef void (*record_close)(uint64_t endpoint, uint64_t index, int64_t error);

/* All scalar triangular numbers here have argument <= 8192, except
   in advance(), where d <= 8193 by the bounds in reject(). */
static uint64_t tri(uint64_t n) { return n * (n + 1) / 2; }

static int reject(uint64_t base, uint64_t width, uint64_t k, const scan_state *s,
                  uint64_t radius) {
    uint64_t t = s->index, r = s->residual;
    if (!t || t > base || base - t > t) return 0;
    uint64_t g = base - t, m = width - k;
    if (!g || k > t - g) return 0;
    uint64_t dmax = (m * (g + k) + radius) / t;
    uint64_t pos = m * k + radius, neg = m * dmax + tri(dmax) + radius;
    /* For positive radius d=-1 can also approach the target. Its -d*m
       contribution to the upper residue bound is at most m. */
    if (radius) pos += m;
    if (g <= pos + neg + 1) return 0;
    uint64_t residue = r % g, step = t % g;
    if (radius) {
        uint64_t previous = residue >= step ? residue-step : g-(step-residue);
        if (previous <= pos || previous >= g-neg) return 0;
    }
    for (uint64_t d = 0; d <= dmax; ++d) {
        if (residue <= pos || residue >= g - neg) return 0;
        residue += step;
        if (residue >= g) residue -= g;
    }
    return 1;
}

/* At the end T(t+m+d)-C = r + d*(t+m) + T(d) - m*g - e. */
static void advance(uint64_t base, uint64_t width, uint64_t k,
                    uint64_t offsets, scan_state *s) {
    uint64_t m = width - k, t = s->index, g = base - t;
    uint64_t e = tri(width) - offsets - tri(m);
    uint64_t cost = m * g + e, tm = t + m, d = 0;
    if (cost > s->residual) {
        uint64_t need = cost - s->residual;
        d = 1 + (need - 1) / tm;
        while (d && (d - 1) * tm + tri(d - 1) >= need) --d;
        s->residual = d * tm + tri(d) - need;
    } else {
        s->residual -= cost;
    }
    s->index = tm + d;
}

/* Compare every positive nonprime endpoint in a surviving block. */
static void inspect(uint64_t base, uint64_t width, const uint64_t *primes,
                    uint64_t k, scan_state *s, record_hit hit,
                    uint64_t radius, record_close close) {
    uint64_t j = 0;
    for (uint64_t n = base + 1; n <= base + width; ++n) {
        if (j < k && n == primes[j]) { ++j; continue; }
        uint64_t left = n;
        while (s->residual < left) {
            left -= s->residual;
            s->residual = ++s->index;
        }
        s->residual -= left;
        if (close) {
            if (s->residual <= radius) close(n,s->index,(int64_t)s->residual);
            uint64_t below = s->index - s->residual;
            if (below <= radius) close(n,s->index-1,-(int64_t)below);
        } else if (!s->residual) hit(n, s->index);
    }
}

static int scan_interval(uint64_t start, uint64_t stop, uint64_t width,
                         uint64_t *scratch, scan_state *s, record_hit hit,
                         uint64_t radius, record_close close) {
    /* Includes headroom for the residual, one extra index step and offsets. */
    if (start >= stop || stop > 8000000000000000ULL || !width || width > 8192 ||
        stop > (UINT64_MAX - 4*width*width)/(width+3) ||
        s->index > start || (s->index ? s->residual >= s->index : s->residual != 0))
        return 1;
    primesieve_iterator it;
    primesieve_init(&it);
    primesieve_jump_to(&it, start + 1, stop);
    uint64_t p = primesieve_next_prime(&it);
    for (uint64_t base = start; base < stop;) {
        uint64_t w = stop - base < width ? stop - base : width;
        uint64_t k = 0, offsets = 0;
        while (p <= base + w) {
            scratch[k++] = p;
            offsets += p - base;
            p = primesieve_next_prime(&it);
        }
        if (it.is_error) { primesieve_free_iterator(&it); return 2; }
        s->primes += k;
        if (reject(base, w, k, s, radius)) {
            advance(base, w, k, offsets, s);
            ++s->rejected_blocks;
        } else {
            inspect(base, w, scratch, k, s, hit, radius, close);
            ++s->inspected_blocks;
        }
        base += w;
    }
    primesieve_free_iterator(&it);
    return 0;
}

EXPORT int scan_blocks(uint64_t start, uint64_t stop, uint64_t width,
                       uint64_t *scratch, scan_state *s, record_hit hit) {
    return scan_interval(start,stop,width,scratch,s,hit,0,0);
}

EXPORT int scan_blocks_near(uint64_t start, uint64_t stop, uint64_t width,
                            uint64_t *scratch, scan_state *s, uint64_t radius,
                            record_close close) {
    if (!close || radius >= s->index/2) return 1;
    return scan_interval(start,stop,width,scratch,s,0,radius,close);
}
