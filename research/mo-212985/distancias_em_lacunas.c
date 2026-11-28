/* Enumerate all |T(t)-C(b)| <= radius in (start, stop]. The state tracks
   the least t with T(t) >= C(b). Compile as a shared library against primesieve. */
#include <stdint.h>
#include <primesieve/iterator.h>

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

typedef struct { uint64_t t, r, primes; } near_state;
typedef void (*near_hit)(uint64_t, uint64_t, int64_t);

static void check_neighbors(uint64_t b, const near_state* s, uint64_t radius, near_hit hit) {
    if (s->r <= radius) hit(b, s->t, (int64_t)s->r);
    uint64_t below = s->t - s->r;
    if (below <= radius) hit(b, s->t - 1, -(int64_t)below);
}

static void nonprime_run(uint64_t a, uint64_t b, uint64_t radius, near_state* s, near_hit hit) {
    while (a < b) {
        uint64_t g = a - s->t;
        if (s->t > a || g <= radius || g >= s->t) {
            uint64_t amount = ++a;
            while (s->r < amount) {
                amount -= s->r;
                s->r = ++s->t;
            }
            s->r -= amount;
            check_neighbors(a, s, radius, hit);
            continue;
        }
        uint64_t length = b - a;
        __uint128_t change = (__uint128_t)length * g;
        if (change <= s->r) {
            s->t += length;
            s->r -= (uint64_t)change;
            if (s->r <= radius) hit(b, s->t, (int64_t)s->r);
            return;
        }
        uint64_t steps = s->r / g;
        uint64_t rest = s->r - steps*g;
        if (steps && rest <= radius) hit(a+steps, s->t+steps, (int64_t)rest);
        a += steps + 1;
        s->t += steps + 2;
        s->r = s->t - (g-rest);
        check_neighbors(a, s, radius, hit);
    }
}

EXPORT int scan_near(uint64_t start, uint64_t stop, uint64_t radius, near_state* s, near_hit hit) {
    if (start >= stop || stop > 8000000000000000ULL || s->t > start ||
        s->r >= s->t || radius >= s->t/2) return 1;
    primesieve_iterator it;
    primesieve_init(&it);
    primesieve_jump_to(&it, start+1, stop);
    uint64_t base = start;
    for (;;) {
        uint64_t p = primesieve_next_prime(&it);
        if (it.is_error) { primesieve_free_iterator(&it); return 2; }
        if (p > stop) break;
        nonprime_run(base, p-1, radius, s, hit);
        base = p;
        ++s->primes;
    }
    nonprime_run(base, stop, radius, s, hit);
    primesieve_free_iterator(&it);
    return 0;
}

/* Bracket the target between two consecutive prime prefix sums. Magnitude
   is |target-P(anchor)|. A downward search includes anchor if it is prime. */
EXPORT int bracket_prime(uint64_t anchor, int up, uint64_t high, uint64_t low,
                         uint64_t* prime, uint64_t* below, uint64_t* above) {
    if (anchor < 2 || anchor >= 60000000000000000ULL) return 1;
    __uint128_t left = ((__uint128_t)high << 64) | low;
    if (up && left == 0) return 1;
    primesieve_iterator it;
    primesieve_init(&it);
    primesieve_jump_to(&it, up ? anchor+1 : anchor, up ? UINT64_MAX : 0);
    int status = 3;
    for (uint64_t i=0; i<10000000; ++i) {
        uint64_t p = up ? primesieve_next_prime(&it) : primesieve_prev_prime(&it);
        if (p < 2 || it.is_error) { status = 2; break; }
        if ((up && left <= p) || (!up && left < p)) {
            *prime = p;
            *below = up ? (uint64_t)left : p-(uint64_t)left;
            *above = p-*below;
            status = 0;
            break;
        }
        left -= p;
    }
    primesieve_free_iterator(&it);
    return status;
}
