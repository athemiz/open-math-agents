#include <stdint.h>
#include <primesieve.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
int scan_dll_entry(void *module, unsigned long reason, void *reserved)
{
    (void)module;
    (void)reason;
    (void)reserved;
    return 1;
}
#else
#define EXPORT
#endif

typedef __uint128_t wide;

struct result {
    uint64_t tested;
    uint64_t primes;
    uint64_t hits;
    uint64_t first_hit;
    uint64_t positive;
    uint64_t final_hi;
    uint64_t final_lo;
    uint64_t closest_cut;
    uint64_t closest_hi;
    uint64_t closest_lo;
    uint64_t closest_positive;
};

/* P(lo) is supplied in two limbs. Test the ray on the inclusive range
   [lo, hi] and sum all primes in (lo, hi] for an endpoint check. */
EXPORT int scan_ray31(uint64_t lo, uint64_t hi, uint64_t sum_hi,
                      uint64_t sum_lo, struct result *out)
{
    if (lo <= 31 || hi <= lo || hi >= UINT64_C(1000000000000000) ||
        sum_hi >= (UINT64_C(1) << 54))
        return 2;

    wide sum = ((wide)sum_hi << 64) | sum_lo;
    wide closest = ~(wide)0;
    uint64_t b = lo + ((93 - lo % 62) % 62);
    uint64_t tested = 0, count = 0, hits = 0, first = 0, positive = 0;
    uint64_t closest_cut = 0, closest_positive = 0;
    primesieve_iterator it;
    primesieve_init(&it);
    primesieve_jump_to(&it, lo + 1, hi);
    uint64_t p = primesieve_next_prime(&it);

    for (; b <= hi; b += 62) {
        while (p <= b) {
            sum += p;
            ++count;
            p = primesieve_next_prime(&it);
        }
        uint64_t g = b / 31;
        wide expected = (wide)123 * g * g + (wide)124 * g + 1;
        wide actual = 8 * sum;
        wide distance = actual >= expected ? actual - expected : expected - actual;
        ++tested;
        positive += actual > expected;
        if (distance < closest) {
            closest = distance;
            closest_cut = b;
            closest_positive = actual > expected;
        }
        if (distance == 0) {
            if (!hits)
                first = b;
            ++hits;
        }
    }

    while (p <= hi) {
        sum += p;
        ++count;
        p = primesieve_next_prime(&it);
    }
    int error = it.is_error || p == PRIMESIEVE_ERROR;
    primesieve_free_iterator(&it);
    if (error)
        return 1;

    out->tested = tested;
    out->primes = count;
    out->hits = hits;
    out->first_hit = first;
    out->positive = positive;
    out->final_hi = (uint64_t)(sum >> 64);
    out->final_lo = (uint64_t)sum;
    out->closest_cut = closest_cut;
    out->closest_hi = (uint64_t)(closest >> 64);
    out->closest_lo = (uint64_t)closest;
    out->closest_positive = closest_positive;
    return 0;
}
