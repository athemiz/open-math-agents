#include <stdint.h>
#include <primesieve.h>

#ifdef _WIN32
#define PUBLIC __declspec(dllexport)
#else
#define PUBLIC
#endif

typedef __uint128_t wide;
typedef struct {
    uint64_t i, j, p, b, high, low;
    int64_t d;
} point;
typedef struct {
    point last;
    uint64_t equal, first_equal_i, first_equal_j, closest, closest_i, closest_j;
} result;

/* Additional nonprime mass in an interval containing no prime. */
static wide added(uint64_t base, uint64_t m) {
    return (wide)m * base + (wide)m * (m+1) / 2;
}

/* Independent increasing scan. The lower stream visits prime gaps. For each
   upper prefix it inverts the quadratic mass inside the current gap. */
PUBLIC int gap_walk(point *first, uint64_t steps, result *out) {
    if (first->d < 0 || first->p >= (1ULL<<60) || first->b >= (1ULL<<60)) return 1;
    primesieve_iterator high_it, low_it;
    primesieve_init(&high_it);
    primesieve_init(&low_it);
    primesieve_jump_to(&high_it, first->p+1, UINT64_MAX);
    primesieve_jump_to(&low_it, first->b+1, UINT64_MAX);
    wide mass = ((wide)first->high << 64) + first->low;
    wide base_sum = mass - (uint64_t)first->d;
    uint64_t base = first->b, rank = first->j, p = first->p;
    uint64_t previous_nonprime = base;
    uint64_t boundary = primesieve_next_prime(&low_it);
    out->equal = out->first_equal_i = out->first_equal_j = 0;
    out->closest = UINT64_MAX;
    int error = 0;
    for (uint64_t row = 0; ; ++row) {
        uint64_t width = boundary-base-1;
        while (!low_it.is_error && mass >= base_sum + added(base, width)) {
            base_sum += added(base, width);
            rank += width;
            if (width) previous_nonprime = boundary-1;
            base = boundary;
            boundary = primesieve_next_prime(&low_it);
            width = boundary-base-1;
        }
        if (low_it.is_error || boundary >= (1ULL<<60)) {
            error = 2;
            break;
        }
        wide residual = mass-base_sum;
        uint64_t m;
        if (residual <= UINT64_MAX && (wide)width*(width+1)/2 < base) {
            m = (uint64_t)residual / base;
            if (added(base, m) > residual) --m;
        } else {
            uint64_t lo = 0, hi = width;
            while (hi-lo > 1) {
                uint64_t mid = lo+(hi-lo)/2;
                if (added(base, mid) <= residual) lo = mid;
                else hi = mid;
            }
            m = lo;
        }
        const uint64_t below = (uint64_t)(residual-added(base, m));
        const uint64_t above = base+m+1-below;
        uint64_t i = first->i+row;
        if (below == 0) {
            if (!out->equal) {
                out->first_equal_i = i;
                out->first_equal_j = rank+m;
            }
            ++out->equal;
        }
        uint64_t distance = below < above ? below : above;
        if (distance < out->closest) {
            out->closest = distance;
            out->closest_i = i;
            out->closest_j = rank+m+(below >= above);
        }
        if (row == steps) {
            point *s = &out->last;
            s->p = p;
            s->i = i;
            s->high = (uint64_t)(mass>>64);
            s->low = (uint64_t)mass;
            s->j = rank+m+(below != 0);
            s->b = below ? base+m+1 : (m ? base+m : previous_nonprime);
            s->d = below ? -(int64_t)above : 0;
            break;
        }
        p = primesieve_next_prime(&high_it);
        if (high_it.is_error || p >= (1ULL<<60)) {
            error = 3;
            break;
        }
        mass += p;
    }
    primesieve_free_iterator(&high_it);
    primesieve_free_iterator(&low_it);
    return error;
}
