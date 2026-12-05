"""Certify the optimal number of tosses for q=10^-digits, p=2q.

A Bessel-series Newton approximation proposes the candidate. Every reported
sign is proved independently by integer interval arithmetic on the exact
finite indicator of Addona, Wagon and Wilf. Run with Python 3.
"""

import argparse
from decimal import Decimal, localcontext


def crossing_estimate(digits):
    """Solve sum_j (2 t^2)^j/(j!)^2 (1-2t/(j+1)) = 0."""
    with localcontext() as ctx:
        ctx.prec = digits + 20
        tolerance = Decimal(10) ** -(digits + 12)
        t = Decimal("0.73")
        for _ in range(2 * (digits + 20).bit_length() + 8):
            term = Decimal(1)
            value = Decimal(0)
            derivative = Decimal(0)
            j = 0
            while term > tolerance:
                factor = 1 - 2 * t / (j + 1)
                value += term * factor
                derivative += term * (2 * j * factor / t - Decimal(2) / (j + 1))
                j += 1
                term *= 2 * t * t / (j * j)
            step = value / derivative
            t -= step
            if abs(step) <= tolerance:
                return int(t * (10**digits))
    raise ArithmeticError("The candidate approximation did not converge.")


def ceil_div(a, b):
    return -((-a) // b)


def signed_indicator(n, denominator, digits):
    """Return a rigorous strict sign and the number of included terms."""
    qden = denominator
    product = (qden - 1) * (qden - 2)
    for extra in (12, 32, 96):
        scale = 10 ** (digits + extra)
        term_lo = term_hi = scale
        sum_lo = sum_hi = 0
        for j in range(min(n + 1, 4 * (digits + extra) + 64)):
            divisor = (qden - 2) * (j + 1)
            factor = divisor - 2 * (n - j)
            lower, upper = (term_lo, term_hi) if factor >= 0 else (term_hi, term_lo)
            sum_lo += (factor * lower) // divisor
            sum_hi += ceil_div(factor * upper, divisor)
            num = 2 * (n - j) ** 2
            den = product * (j + 1) ** 2
            term_lo = (term_lo * num) // den
            term_hi = ceil_div(term_hi * num, den)
            # All remaining factors increase to 1. The ratios of consecutive
            # terms decrease, so the remaining tail is at most 2*term_hi.
            if factor >= 0 and 2 * num <= den:
                if sum_lo > 0:
                    return 1, j + 1
                if sum_hi + 2 * term_hi < 0:
                    return -1, j + 1
    raise ArithmeticError("The available precision did not separate the sign.")


def certify(digits):
    if digits < 1:
        raise ValueError("Use a positive number of decimal places.")
    denominator = 10**digits
    n = crossing_estimate(digits)
    count = 0
    terms = 0
    sign = 1
    while sign > 0:
        n += 1
        sign, length = signed_indicator(n, denominator, digits)
        count += 1
        terms = max(terms, length)
    while sign < 0:
        n -= 1
        sign, length = signed_indicator(n, denominator, digits)
        count += 1
        terms = max(terms, length)
    return n + 1, count, terms


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digits", type=int, nargs="?", default=100)
    result, evaluations, longest = certify(parser.parse_args().digits)
    print(result)
    print(f"{evaluations} certified indicator signs; at most {longest} terms each.")
