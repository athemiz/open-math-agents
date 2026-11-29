#include <stdint.h>
#include <primesieve.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
int scan_dll_entry(void *module, unsigned long reason, void *reserved) {
    (void)module;
    (void)reason;
    (void)reserved;
    return 1;
}
#else
#define EXPORT
#endif

typedef __uint128_t wide;
typedef void (*report_hit)(uint64_t, uint64_t);

struct result {
    uint64_t tested, primes, positive, matches, final_hi, final_lo;
    uint64_t closest_cut, closest_hi, closest_lo, closest_positive;
};

/* Check only B=m*g with g odd in (lo,hi], with exact prime mass P(lo). */
EXPORT int scan_ray(uint64_t m, uint64_t lo, uint64_t hi, uint64_t sum_hi,
                    uint64_t sum_lo, struct result *out, report_hit hit) {
    if (m < 2 || m > 1000 || lo < m || hi <= lo || hi > UINT64_C(8000000000000000))
        return 2;
    wide mass = ((wide)sum_hi << 64) | sum_lo;
    if (mass > ((wide)lo * (lo + 1)) / 2)
        return 2;

    uint64_t candidate = lo + 1;
    candidate += (3 * m - candidate % (2 * m)) % (2 * m);
    wide closest = ~(wide)0;
    uint64_t closest_cut = 0, closest_positive = 0;
    uint64_t tested = 0, count = 0, positive = 0, matches = 0;
    primesieve_iterator it;
    primesieve_init(&it);
    primesieve_jump_to(&it, lo + 1, hi);
    uint64_t p = primesieve_next_prime(&it);

    for (; candidate <= hi; candidate += 2 * m) {
        while (p <= candidate) {
            mass += p;
            ++count;
            p = primesieve_next_prime(&it);
        }
        uint64_t g = candidate / m;
        wide expected = (wide)(4 * m - 1) * g * g + (wide)4 * candidate + 1;
        wide actual = 8 * mass;
        wide distance = actual >= expected ? actual - expected : expected - actual;
        ++tested;
        positive += actual > expected;
        if (distance < closest) {
            closest = distance;
            closest_cut = candidate;
            closest_positive = actual > expected;
        }
        if (!distance) {
            ++matches;
            hit(candidate, ((2 * m - 1) * g - 1) / 2);
        }
    }

    while (p <= hi) {
        mass += p;
        ++count;
        p = primesieve_next_prime(&it);
    }
    int error = it.is_error || p == PRIMESIEVE_ERROR;
    primesieve_free_iterator(&it);
    if (error) return 1;

    out->tested = tested;
    out->primes = count;
    out->positive = positive;
    out->matches = matches;
    out->final_hi = (uint64_t)(mass >> 64);
    out->final_lo = (uint64_t)mass;
    out->closest_cut = closest_cut;
    out->closest_hi = (uint64_t)(closest >> 64);
    out->closest_lo = (uint64_t)closest;
    out->closest_positive = closest_positive;
    return 0;
}
