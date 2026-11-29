#include <stdint.h>
#include <primesieve.h>

#ifdef _WIN32
#define PUBLIC __declspec(dllexport)
int scan_entry(void *module, unsigned long reason, void *reserved) {
    (void) module;
    (void) reason;
    (void) reserved;
    return 1;
}
#else
#define PUBLIC
#endif

/* d = P_i - C_j. The limbs hold P_i so either end can be checked directly. */
typedef struct {
    uint64_t i, j, p, b, high, low;
    int64_t d;
} point;

typedef struct {
    point last;
    uint64_t equal, first_equal_i, first_equal_j;
    uint64_t closest, closest_i, closest_j;
} result;

static uint64_t step_prime(primesieve_iterator *it, int direction) {
    return direction > 0 ? primesieve_next_prime(it) : primesieve_prev_prime(it);
}

/* Inputs start with adjacent bracketing prefixes (one of the two may be equal).
   In the forward pass, move to the first C_j >= P_i. In the backward pass,
   move to the last C_j <= P_i. Endpoints stay strictly between 3 and 2^60. */
PUBLIC int walk(point *start, uint64_t steps, int direction, result *out) {
    if ((direction != 1 && direction != -1) || start->p >= (1ULL << 60)
        || start->b >= (1ULL << 60) || start->b <= 3) return 1;
    point s = *start;
    const uint64_t hint = direction > 0 ? UINT64_MAX : 0;
    primesieve_iterator upper, lower;
    primesieve_init(&upper);
    primesieve_init(&lower);
    primesieve_jump_to(&upper, s.p + direction, hint);
    primesieve_jump_to(&lower, s.b + direction, hint);
    uint64_t boundary_prime = step_prime(&lower, direction);
    out->equal = 0;
    out->first_equal_i = out->first_equal_j = 0;
    out->closest = UINT64_MAX;
    int error = 0;
    for (uint64_t row = 0; ; ++row) {
        while ((direction > 0 && s.d > 0) || (direction < 0 && s.d < 0)) {
            if (direction < 0) s.d += (int64_t)s.b;
            s.j += direction;
            s.b += direction;
            while (s.b == boundary_prime) {
                s.b += direction;
                boundary_prime = step_prime(&lower, direction);
            }
            if (lower.is_error || s.b <= 3 || s.b >= (1ULL << 60)) {
                error = 2;
                goto done;
            }
            if (direction > 0) s.d -= (int64_t)s.b;
        }
        if (s.d == 0) {
            if (out->equal == 0) {
                out->first_equal_i = s.i;
                out->first_equal_j = s.j;
            }
            ++out->equal;
        }
        uint64_t distance = direction > 0 ? (uint64_t)(-s.d) : (uint64_t)s.d;
        if (distance < out->closest) {
            out->closest = distance;
            out->closest_i = s.i;
            out->closest_j = s.j;
        }
        /* The previous nonprime sum is exactly C_j - b_j. */
        if (direction > 0 && (uint64_t)(s.d + (int64_t)s.b) < out->closest) {
            out->closest = (uint64_t)(s.d + (int64_t)s.b);
            out->closest_i = s.i;
            out->closest_j = s.j - 1;
        }
        if (row == steps) break;
        const uint64_t p_next = step_prime(&upper, direction);
        if (upper.is_error || p_next <= 3 || p_next >= (1ULL << 60)) {
            error = 3;
            goto done;
        }
        if (direction > 0) {
            s.d += (int64_t)p_next;
            s.low += p_next;
            s.high += s.low < p_next;
        } else {
            s.d -= (int64_t)s.p;
            s.high -= s.low < s.p;
            s.low -= s.p;
        }
        s.p = p_next;
        s.i += direction;
    }
done:
    out->last = s;
    primesieve_free_iterator(&upper);
    primesieve_free_iterator(&lower);
    return error;
}
