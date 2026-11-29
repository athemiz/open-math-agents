#include <stdint.h>
#include <primesieve.h>

#ifdef _WIN32
#define PUBLIC __declspec(dllexport)
int scan_entry(void *module, unsigned long reason, void *reserved) {
    (void)module; (void)reason; (void)reserved;
    return 1;
}
#else
#define PUBLIC
#endif

typedef __uint128_t wide;
typedef struct { uint64_t k, b, p, delta, a0, upper_sum; } survivor;
typedef struct {
    uint64_t levels, rational, exact, survivors, lower_count, lower_sum, prime, prime_sum;
} counts;

static uint64_t triangle(uint64_t t) { return t * (t + 1) / 2; }

/* The floating estimate only seeds the exact integer comparisons. */
static uint64_t scaled_root(uint64_t b, uint64_t delta) {
    wide n = (wide)b * b * delta;
    uint64_t r = (uint64_t)((double)b * __builtin_sqrt((double)delta));
    while ((wide)r * r > n) --r;
    while ((wide)(r + 1) * (r + 1) <= n) ++r;
    return r;
}

PUBLIC int scan_levels(uint64_t stop, survivor *rows, uint64_t capacity, counts *out) {
    if (!stop || stop > 800000000) return 1;
    *out = (counts){0, 0, 0, 0, 0, 0, 0, 0};
    primesieve_iterator low, high;
    primesieve_init(&low);
    primesieve_init(&high);
    primesieve_jump_to(&low, 2, stop);
    primesieve_jump_to(&high, 2, 6*stop);
    uint64_t q = primesieve_next_prime(&low), k = 0, j = 0, c = 0;
    uint64_t p = 0, upper = 0;
    int error = 0;
    for (uint64_t b = 1; b <= stop; ++b) {
        if (b == q) {
            q = primesieve_next_prime(&low);
            if (low.is_error) { error = 2; break; }
            continue;
        }
        ++j;
        c += b;
        if (triangle(j + k + 1) > c) continue;
        ++k;
        if (triangle(j + k + 1) <= c || b - j <= k) { error = 3; break; }
        uint64_t h = b - j - k, prime_mass = triangle(b) - c;
        if (b*h < prime_mass) { error = 4; break; }
        uint64_t delta = 1 + 8 * (b*h - prime_mass);
        uint64_t a0 = 2*c + b*(2*h - 1);
        uint64_t root = scaled_root(b, delta);
        if (root > a0) { error = 5; break; }
        uint64_t target = (a0 - root + 1) / 2;
        if (target <= c-b || target > c) { error = 6; break; }
        while (upper < target) {
            p = primesieve_next_prime(&high);
            if (high.is_error || p >= (1ULL<<32)) { error = 7; break; }
            upper += p;
        }
        if (error) break;
        if (upper-p >= target || b % p == 0 || delta >= p*p) { error = 8; break; }
        uint64_t lower_root = root / b;
        if (lower_root*lower_root == delta) {
            ++out->rational;
            if (target != c) { error = 9; break; }
            if (target == upper) ++out->exact;
        }
        uint64_t a = (a0 % p + p - (2*upper) % p) % p;
        uint64_t b2 = (b % p) * (b % p) % p;
        if (a*a % p == b2 * (delta % p) % p) {
            if (out->survivors == capacity) { error = 10; break; }
            rows[out->survivors++] = (survivor){k, b, p, delta, a0, upper};
        }
    }
    out->levels = k;
    out->lower_count = j;
    out->lower_sum = c;
    out->prime = p;
    out->prime_sum = upper;
    primesieve_free_iterator(&low);
    primesieve_free_iterator(&high);
    return error;
}
