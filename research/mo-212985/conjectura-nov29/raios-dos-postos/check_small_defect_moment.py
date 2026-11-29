"""Check the low primitive-defect windows with a joint prime moment."""

import argparse
from decimal import Context, Decimal as D, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from fractions import Fraction as F
from functools import cache
import json
from pathlib import Path

from check_joint_moment import DIRECTIONS, log_bounds, separation, sqrt_hi, sqrt_lo, square

HERE = Path(__file__).resolve().parent
DOWN = Context(prec=46, rounding=ROUND_FLOOR)
UP = Context(prec=46, rounding=ROUND_CEILING)
EVEN = Context(prec=46, rounding=ROUND_HALF_EVEN)
TINY = F(1, 10**13)


def as_decimal(value, context):
    return context.divide(D(value.numerator), D(value.denominator))


def elementary(value, operation, context):
    rounded = getattr(EVEN, operation)(as_decimal(value, context))
    return context.next_minus(rounded) if context is DOWN else context.next_plus(rounded)


@cache
def smooth_li_at(w, context):
    """Bound exp(-w) times Ei(w) with its Euler constant omitted."""
    assert 31 <= w <= 124
    z = as_decimal(w, context)
    term = D(1)
    total = elementary(w, "ln", context)
    for k in range(1, 401):
        term = context.divide(context.multiply(term, z), D(k))
        total = context.add(total, context.divide(term, D(k)))
    if context is UP:
        next_term = UP.divide(UP.multiply(term, z), D(401**2))
        total = UP.add(total, UP.multiply(2, next_term))
    return F(context.multiply(elementary(-w, "exp", context), total))


def inverse_exp(w):
    return F(elementary(-w, "exp", UP))


@cache
def envelopes(a, b):
    """Return intervals for P(x)/x^2 and for pi(x)/x-P(x)/x^2."""
    assert 31 <= a <= b <= 62
    mass_lo = smooth_li_at(2*b, DOWN)
    mass_hi = smooth_li_at(2*a, UP)
    joint_lo = smooth_li_at(b, DOWN) - smooth_li_at(2*b, UP)
    joint_hi = smooth_li_at(a, UP) - smooth_li_at(2*a, DOWN)
    inv, root_inv = inverse_exp(a), inverse_exp(a/2)

    if b <= F(87, 2):
        coefficients = tuple(map(F, ("1.95", "3.9", "19.5")))
        endpoint = root_inv * sum(c / a**j for j, c in enumerate(coefficients, 1))
        integral = root_inv * sum(c / ((F(3, 2) - F(j, 7))*a**j)
                                  for j, c in enumerate(coefficients, 1))
        integral += 2*10**7 * inv**2
        endpoint_lo, endpoint_hi = -endpoint, F(0)
        integral_lo, integral_hi = -integral, F(0)
    else:
        coefficient = F(1, 24) if b <= 59 else F(1)
        endpoint = coefficient * a * root_inv
        integral = F(2, 3)*endpoint + 2*10**7 * inv**2
        endpoint_lo, endpoint_hi = -endpoint, endpoint
        integral_lo, integral_hi = -integral, integral

    # li(e^w)=Ei(w). The omitted constant is between zero and one.
    # The lower limit in the integration-by-parts identity costs <20/x^2.
    constant = 20 * inv**2
    mass = (mass_lo + endpoint_lo - integral_hi - constant,
            mass_hi + endpoint_hi - integral_lo + constant)
    joint = (joint_lo + integral_lo - constant,
             joint_hi + integral_hi + inv + constant)
    return mass, joint


def test_cell(a, b, n, k, w):
    rho, kappa = F(n, w), F(k, w)
    (mass_lo, mass_hi), joint = envelopes(a, b)
    v_lo, v_hi = 1 - 2*mass_hi, 1 + TINY - 2*mass_lo
    alpha_lo = sqrt_lo(v_lo) - TINY
    alpha_hi = sqrt_hi(v_hi + TINY**2 / 4)
    sq_lo, sq_hi = square(alpha_lo - (1-rho), alpha_hi - (1-rho))
    center = rho - rho**2/2
    wanted = center + sq_lo/2 - 10*TINY, center + sq_hi/2 + 10*TINY
    gap = separation(joint, wanted)
    if gap > 0:
        return "B", gap

    # Axler's lower sum bound gives 2P(10B)/B^2 > 100/log(10B).
    q_lo, q_hi = F(1), F(10)
    assert 0 < mass_lo <= mass_hi < F(1, 4)
    assert log_bounds(q_hi)[1] < 3 and b+3 <= 62
    assert 100/(b+3) > 1 + TINY
    for _ in range(6):
        p_lo = a + log_bounds(q_lo)[0]
        p_hi = b + log_bounds(q_hi)[1]
        (mass_lo, mass_hi), _ = envelopes(p_lo, p_hi)
        q_lo = max(q_lo, sqrt_lo(v_lo/(2*mass_hi)))
        q_hi = min(q_hi, sqrt_hi(v_hi/(2*mass_lo)))
        assert q_lo <= q_hi
    p_lo = a + log_bounds(q_lo)[0]
    p_hi = b + log_bounds(q_hi)[1]
    (mass_lo, mass_hi), joint = envelopes(p_lo, p_hi)
    u_lo = sqrt_lo(2*mass_lo) - TINY
    u_hi = sqrt_hi(2*mass_hi + TINY**2/4)
    sq_lo, sq_hi = square(u_lo-kappa, u_hi-kappa)
    center = kappa**2/2
    wanted = center - sq_hi/2 - 13*TINY, center - sq_lo/2 + 13*TINY
    gap = separation(joint, wanted)
    return ("p", gap) if gap > 0 else (None, F(0))


def verify_constants():
    lower, _ = log_bounds(F(10**19))
    assert lower > F(87, 2)
    lower, _ = log_bounds(F(1101*10**23))
    assert lower > 59
    lower, _ = log_bounds(F(2165*10**27))
    assert lower > 62
    assert log_bounds(F(10**13))[1] < 31
    assert smooth_li_at(F(31), DOWN) > F(1, 31)
    assert smooth_li_at(F(62), DOWN) > F(1, 62)
    assert smooth_li_at(F(31), DOWN) > 2*smooth_li_at(F(62), UP)


def calculate(source, max_depth):
    verify_constants()
    directions = {}
    for a, b, rows in source["data"]["remaining"]:
        for direction in rows:
            intervals = directions.setdefault(tuple(direction), [])
            if intervals and intervals[-1][1] == F(a):
                intervals[-1] = intervals[-1][0], F(b)
            else:
                intervals.append((F(a), F(b)))
    answer = []
    for (n, k, w), intervals in directions.items():
        cuts = {"B": 0, "p": 0}
        remaining = []
        minimum = None

        def visit(a, b, depth):
            nonlocal minimum
            cut, gap = test_cell(a, b, n, k, w)
            if cut:
                cuts[cut] += 1
                minimum = min(minimum, gap) if minimum is not None else gap
            elif depth == max_depth:
                if remaining and remaining[-1][1] == a:
                    remaining[-1] = remaining[-1][0], b
                else:
                    remaining.append((a, b))
            else:
                midpoint = (a+b)/2
                visit(a, midpoint, depth+1)
                visit(midpoint, b, depth+1)

        for a, b in intervals:
            visit(a, b, 0)
        row = dict(direction=[n,k,w], cuts=cuts, minimum_gap_scaled=minimum*10**20//1 if minimum else 0,
                   remaining=[[str(a), str(b)] for a,b in remaining])
        answer.append(row)
    return dict(defect_limit=source["defect_limit"], max_depth=max_depth, directions=answer)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--input", type=Path, default=DIRECTIONS/"defect-low.json")
    cli.add_argument("--max-depth", type=int, default=9)
    cli.add_argument("--write", action="store_true")
    opts = cli.parse_args()
    got = calculate(json.loads(opts.input.read_text(encoding="utf8")), opts.max_depth)
    output = HERE/"small-defect-moment.json"
    if opts.write:
        output.write_text(json.dumps(got, indent=2)+"\n", encoding="utf8")
    else:
        assert got == json.loads(output.read_text(encoding="utf8"))
    print(json.dumps(got, indent=2))
