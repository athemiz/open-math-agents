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

typedef struct {
    uint64_t count, prime_count, below, above, hits, first_hit_g;
    uint64_t closest_g, gap_hi, gap_lo, sum_hi, sum_lo;
} result;

PUBLIC int scan_ray(uint64_t first_g, uint64_t last_g, uint64_t d, uint64_t h,
                    uint64_t start_hi, uint64_t start_lo, result *out) {
    if (!h || h > (UINT64_MAX - d) / 2) return 2;
    const uint64_t c = d + 2 * h;
    if (!first_g || first_g > last_g || !(first_g & last_g & d & 1)) return 1;
    if (last_g > UINT64_MAX / c || d + h > UINT64_MAX / h) return 2;
    const uint64_t coefficient = h * (d + h) / 2;
    const uint64_t first_B = (c * first_g - 1) / 2;
    const uint64_t last_B = (c * last_g - 1) / 2;
    wide sum = ((wide)start_hi << 64) | start_lo;
    wide best_gap = (wide)-1;
    primesieve_iterator iterator;
    primesieve_init(&iterator);
    primesieve_jump_to(&iterator, first_B, last_B);
    uint64_t prime = primesieve_next_prime(&iterator);
    uint64_t B = first_B;
    for (uint64_t g = first_g; ; g += 2, B += c) {
        while (prime <= B) {
            sum += prime;
            ++out->prime_count;
            prime = primesieve_next_prime(&iterator);
        }
        if (prime == PRIMESIEVE_ERROR) {
            primesieve_free_iterator(&iterator);
            return 3;
        }
        const wide target = (wide)coefficient * g * g;
        const wide gap = sum < target ? target - sum : sum - target;
        ++out->count;
        if (sum < target) {
            ++out->below;
        } else if (sum > target) {
            ++out->above;
        } else {
            if (!out->hits) out->first_hit_g = g;
            ++out->hits;
        }
        if (gap < best_gap) {
            best_gap = gap;
            out->closest_g = g;
        }
        if (g == last_g) break;
    }
    primesieve_free_iterator(&iterator);
    out->gap_hi = (uint64_t)(best_gap >> 64);
    out->gap_lo = (uint64_t)best_gap;
    out->sum_hi = (uint64_t)(sum >> 64);
    out->sum_lo = (uint64_t)sum;
    return 0;
}
