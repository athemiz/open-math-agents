#include <stdint.h>
#include <primesieve.h>

#ifdef _WIN32
#define PUBLIC __declspec(dllexport)
int scan_entry(void *module, unsigned long reason, void *reserved) {
    (void)module;
    (void)reason;
    (void)reserved;
    return 1;
}
#else
#define PUBLIC
#endif

typedef __uint128_t wide;
typedef __int128_t signed_wide;

typedef struct {
    uint64_t prime, index, t;
} hit;

typedef struct {
    uint64_t first, last, primes, sum_high, sum_low, t, slack;
    uint64_t blocks, candidates, fallbacks, hit_count;
} result;

static wide triangle(uint64_t t) {
    return (wide)t * (t + 1) / 2;
}

static wide increment(uint64_t t, uint64_t u) {
    return (wide)u * t + triangle(u);
}

/* Track the exact ceiling of an old triangular ceiling plus a mass increment.
   After the first estimate, binary search is needed only for small anchors. */
static void advance(uint64_t *t, uint64_t *slack, uint64_t mass) {
    if (mass <= *slack) {
        *slack -= mass;
        return;
    }
    const uint64_t required = mass - *slack;
    uint64_t hi = required / *t + 1;
    if (increment(*t, hi - 1) >= required) {
        --hi;
        if (increment(*t, hi - 1) >= required) {
            uint64_t lo = 0;
            while (hi - lo > 1) {
                uint64_t mid = lo + (hi - lo) / 2;
                if (increment(*t, mid) >= required) hi = mid;
                else lo = mid;
            }
        }
    }
    *slack = (uint64_t)(increment(*t, hi) - required);
    *t += hi;
}

/* Last convergent a/q to p/t with q at most max_q; inv=a^{-1} modulo q.
   For consecutive convergents, a*q_old - a_old*q alternates +1 and -1. */
static void convergent(uint64_t p, uint64_t t, uint64_t max_q,
                       uint64_t *a, uint64_t *q, uint64_t *inv) {
    uint64_t old_a = 0, old_q = 1;
    *a = 1;
    *q = 0;
    int positive = 1;
    while (t) {
        const uint64_t term = p / t;
        if (*q && term > (max_q - old_q) / *q) break;
        const uint64_t next_a = term * *a + old_a;
        const uint64_t next_q = term * *q + old_q;
        const uint64_t remainder = p % t;
        p = t;
        t = remainder;
        old_a = *a;
        old_q = *q;
        *a = next_a;
        *q = next_q;
        positive = !positive;
    }
    *inv = positive ? old_q : *q - old_q;
}

static int64_t floor_div(int64_t n, int64_t d) {
    return n / d - (n % d < 0);
}

static int64_t ceil_div(int64_t n, int64_t d) {
    return n / d + (n % d > 0);
}

static int add_hit(result *out, hit *hits, uint64_t capacity, uint64_t p,
                   uint64_t rank, uint64_t t) {
    if (out->hit_count == capacity) return 3;
    hits[out->hit_count++] = (hit){p, rank, t};
    return 0;
}

static int direct(const uint64_t *primes, size_t length, uint64_t rank,
                  result *out, hit *hits, uint64_t capacity) {
    uint64_t t = out->t, slack = out->slack;
    const uint64_t end_t_bound = t + 6 * length;
    if (t && (wide)primes[0] > 5 * (wide)end_t_bound + 10 &&
        (wide)primes[length - 1] <= 6 * (wide)t + 21) {
        for (size_t k = 0; k < length; ++k) {
            const uint64_t five = 5 * t + 15;
            const uint64_t need_six = primes[k] - slack > five;
            slack += five + need_six * (t + 6) - primes[k];
            t += 5 + need_six;
            if (slack == 0 && add_hit(out, hits, capacity, primes[k], rank + k + 1, t))
                return 3;
        }
    } else {
        for (size_t k = 0; k < length; ++k) {
            if (!t) {
                t = 1;
                slack = 1;
            }
            advance(&t, &slack, primes[k]);
            if (slack == 0 && add_hit(out, hits, capacity, primes[k], rank + k + 1, t))
                return 3;
        }
    }
    out->t = t;
    out->slack = slack;
    return 0;
}

static uint64_t block_sum(const uint64_t *primes, size_t length) {
    uint64_t mass = 0;
    for (size_t k = 0; k < length; ++k) mass += primes[k];
    return mass;
}

static int filtered(const uint64_t *primes, size_t length, uint64_t rank,
                    uint64_t mass, result *out, hit *hits, uint64_t capacity) {
    ++out->blocks;
    const uint64_t t = out->t;
    const uint64_t p = primes[0], slack = out->slack;
    if (t < 1000 || p / t >= 32) goto fallback;
    const uint64_t max_u = mass / t;
    const uint64_t offsets = mass - length * p;
    uint64_t a, q, inv;
    convergent(p, t, 262144, &a, &q, &inv);
    if (q <= length) goto fallback;
    const signed_wide delta = (signed_wide)q * p - (signed_wide)a * t;
    const signed_wide drift = delta * length;
    const signed_wide n = (signed_wide)q * slack;
    const signed_wide error_lo = (drift < 0 ? drift : 0)
                               - (signed_wide)q * (signed_wide)triangle(max_u);
    const signed_wide error_hi = (drift > 0 ? drift : 0) + (signed_wide)q * offsets;
    if (n - error_hi < INT64_MIN || n - error_lo > INT64_MAX) goto fallback;
    const int64_t lo = ceil_div((int64_t)(n - error_hi), (int64_t)t);
    const int64_t hi = floor_div((int64_t)(n - error_lo), (int64_t)t);
    if (hi - lo > 3) goto fallback;

    for (int64_t z = lo; z <= hi; ++z) {
        int64_t mod_z = z % (int64_t)q;
        if (mod_z < 0) mod_z += (int64_t)q;
        const uint64_t k = ((uint64_t)mod_z * inv) % q;
        if (k == 0 || k > length) continue;
        ++out->candidates;
        uint64_t candidate_t = t, candidate_slack = slack;
        advance(&candidate_t, &candidate_slack, block_sum(primes, k));
        if (candidate_slack == 0 &&
            add_hit(out, hits, capacity, primes[k - 1], rank + k, candidate_t))
            return 3;
    }
    advance(&out->t, &out->slack, mass);
    return 0;

fallback:
    out->fallbacks += length;
    return direct(primes, length, rank, out, hits, capacity);
}

/* Scan the half-open index interval (left, right]. Both paths recompute the
   endpoint mass from the prime stream, separately from the ceiling state. */
PUBLIC int upper_scan(uint64_t left, uint64_t right, uint64_t rank, uint64_t high,
                      uint64_t low, uint64_t t, uint64_t slack, int use_filter,
                      hit *hits, uint64_t capacity, result *out) {
    const wide start_sum = ((wide)high << 64) | low;
    if (left >= right || right >= 1000000000000000ULL ||
        (t ? slack >= t : slack != 0) || triangle(t) != start_sum + slack) return 1;
    *out = (result){0, 0, 0, high, low, t, slack, 0, 0, 0, 0};
    wide sum = start_sum;
    primesieve_iterator iterator;
    primesieve_init(&iterator);
    primesieve_jump_to(&iterator, left + 1, right);
    int error = 0;
    for (;;) {
        primesieve_generate_next_primes(&iterator);
        if (iterator.is_error || !iterator.size) {
            error = 2;
            break;
        }
        size_t size = iterator.size;
        const int finished = iterator.primes[size - 1] > right;
        while (size && iterator.primes[size - 1] > right) --size;
        for (size_t start = 0; start < size; start += 2048) {
            const size_t length = size - start < 2048 ? size - start : 2048;
            const uint64_t *primes = iterator.primes + start;
            const uint64_t mass = block_sum(primes, length);
            if (!out->primes) out->first = primes[0];
            out->last = primes[length - 1];
            error = use_filter
                ? filtered(primes, length, rank + out->primes, mass, out, hits, capacity)
                : direct(primes, length, rank + out->primes, out, hits, capacity);
            if (error) break;
            out->primes += length;
            sum += mass;
        }
        if (error || finished) break;
    }
    primesieve_free_iterator(&iterator);
    out->sum_high = (uint64_t)(sum >> 64);
    out->sum_low = (uint64_t)sum;
    if (!error && (triangle(out->t) != sum + out->slack ||
                   (out->t && out->slack >= out->t)))
        return 4;
    return error;
}
