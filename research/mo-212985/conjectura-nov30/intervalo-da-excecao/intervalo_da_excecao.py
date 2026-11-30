"""Refine the exceptional interval using published, finite-height theta bounds."""

from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path


path = Path(__file__).resolve().parent.parent / "norma-excepcional/check_exceptional_norm.py"
spec = spec_from_file_location("exceptional_norm", path)
cert = module_from_spec(spec)
spec.loader.exec_module(cert)

# Upper roundings of the last column of Fiori–Kadiri–Swidinsky, supplementary Table 2.
theta_errors = {j: Q(e) for j, e in [
    (45, "1.108e-8"), (50, "1.134e-9"), (55, "1.137e-10"),
    (58, "2.840e-11"), (60, "1.195e-11"), (62, "5.869e-12"),
    (63, "4.469e-12"), (64, "3.615e-12"), (65, "3.091e-12"),
    (66, "2.769e-12"), (67, "2.568e-12"),
]}


def reciprocal_error(lo, hi):
    levels = [j for j in theta_errors if j < lo]
    last = levels[-1]
    # Bound the error in 2 P(exp(z))/exp(2z), with lo <= z <= hi.
    err = 4 / cert.exp_lower(2*(lo-45)) + 2*cert.COEFF[24] / lo**25
    err += 2*theta_errors[last]/lo
    for left, right in zip(levels, levels[1:]):
        err += (2*theta_errors[left] / ((2-Q(1,left))*right)
                / cert.exp_lower(2*(lo-right)))
    # w'=d(x/log x)/dx. Integrate x/log x over the final segment.
    # The endpoint subtraction reduces the otherwise overlapping segment bounds.
    # exp(2*(hi-last)) <= 1/(1-(hi-last)/10)^20 for hi-last < 10.
    tail_weight = (1 - (1-(hi-last)/10)**20 * lo/last)
    assert 0 < tail_weight < 1
    err += 2*theta_errors[last]*tail_weight/((2-Q(1,last))*lo)
    return hi**2*err + hi/cert.exp_lower(lo)


def main():
    lo_b, hi_b = Q("65.44932"), Q("65.44933")
    lo_m, hi_m = Q("67.54"), Q("67.56")
    assert lo_b < Q("65.449323814751") < Q("65.449324280044") < hi_b
    d0 = cert.log_bounds(cert.K * cert.RHO_LO)[0]/2
    d1 = cert.log_bounds(cert.K * cert.RHO_HI)[1]/2
    assert lo_m < lo_b+d0-Q("1e-20") and hi_b+d1+Q("1e-20") < hi_m
    eb = reciprocal_error(lo_b, hi_b)
    em = reciprocal_error(lo_m, hi_m)
    residual_error = (eb+em+Q("3e-20"))/Q(".999") + Q("1e-20")
    # Keep the output rational. Print a safely enlarged interval including both root bounds.
    mid = Q("63.94541373")
    for width in range(1,31):
        radius = Q(width, 10**8)
        low, high = mid-radius, mid+radius
        if cert.residual_bounds(low)[1] < -residual_error and cert.residual_bounds(high)[0] > residual_error:
            print("Z errors in units 1e-12:", cert.ceil(eb*10**12), cert.ceil(em*10**12))
            print("Residual error in units 1e-12:", cert.ceil(residual_error*10**12))
            print("rho bounds in units 1e-8:", low*10**8, high*10**8)
            return
    raise AssertionError("exceptional root not enclosed")


if __name__ == "__main__":
    main()
