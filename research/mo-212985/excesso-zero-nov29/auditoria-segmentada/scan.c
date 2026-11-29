#include <stddef.h>
#include <stdint.h>

#include <primesieve.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)

/* The Windows build is freestanding and needs no C runtime initialization. */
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

struct snapshot {
    uint64_t count, high, low;
};

/* Each result is the prime count and exact prime mass in (lo, cuts[i]]. */
EXPORT int scan_prime_prefixes(uint64_t lo, const uint64_t *cuts, size_t length,
                               struct snapshot *results)
{
    uint64_t previous = lo;
    for (size_t i = 0; i < length; ++i) {
        if (cuts[i] <= previous || cuts[i] == UINT64_MAX)
            return 2;
        previous = cuts[i];
    }
    if (length == 0)
        return 2;

    primesieve_iterator primes;
    primesieve_init(&primes);
    primesieve_jump_to(&primes, lo + 1, cuts[length - 1]);
    uint64_t prime = primesieve_next_prime(&primes);
    uint64_t count = 0, low = 0, high = 0;
    for (size_t i = 0; i < length; ++i) {
        while (prime <= cuts[i]) {
            ++count;
            low += prime;
            high += low < prime;
            prime = primesieve_next_prime(&primes);
        }
        if (prime == PRIMESIEVE_ERROR || primes.is_error) {
            primesieve_free_iterator(&primes);
            return 1;
        }
        results[i].count = count;
        results[i].high = high;
        results[i].low = low;
    }
    primesieve_free_iterator(&primes);
    return 0;
}
