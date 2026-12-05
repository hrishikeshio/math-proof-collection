"""Enclose the marked broken-stick probability using exact Jacobi root brackets.

Run with Python 3.11+ and Node.js on PATH. The optional argument is the
one-dimensional quadrature order. No third-party modules are required.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
from math import comb, gcd, lcm, prod
from pathlib import Path
import json
import subprocess
import sys


@cache
def jacobi(degree, exponent):
    coefficients = []
    for k in range(degree + 1):
        factor = prod((exponent + k + i) / i for i in range(1, degree + 1))
        coefficients.append((-1)**(degree-k) * comb(degree, k) * factor)
    return coefficients


def primitive_polynomial(coefficients):
    denominator = lcm(*(c.denominator for c in coefficients))
    integers = [int(c * denominator) for c in coefficients]
    content = gcd(*integers)
    return [i // content for i in integers]


def sign_at(polynomial, numerator, denominator):
    value = polynomial[-1]
    scale = 1
    for coefficient in reversed(polynomial[:-1]):
        scale *= denominator
        value = value * numerator + coefficient * scale
    return (value > 0) - (value < 0)


def root_intervals(degree, exponent):
    if not degree:
        return []
    polynomial = primitive_polynomial(jacobi(degree, exponent))
    grid = 16
    while True:
        brackets = []
        left_sign = sign_at(polynomial, 0, grid)
        for i in range(1, grid + 1):
            right_sign = sign_at(polynomial, i, grid)
            if not right_sign:
                brackets.append((i, i))
            elif left_sign * right_sign < 0:
                brackets.append((i-1, i))
            left_sign = right_sign
        if len(brackets) == degree:
            break
        grid *= 2

    answer = []
    for lo, hi in brackets:
        den = grid
        left_sign = sign_at(polynomial, lo, den)
        while lo != hi and den.bit_length() < 145:
            mid = lo + hi
            lo, hi, den = 2*lo, 2*hi, 2*den
            mid_sign = sign_at(polynomial, mid, den)
            if not mid_sign:
                lo = hi = mid
            elif mid_sign == left_sign:
                lo = mid
            else:
                hi = mid
        answer.append((Q(lo, den), Q(hi, den)))
    return answer


def interval_value(polynomial, lo, hi):
    lower = upper = polynomial[-1]
    for c in reversed(polynomial[:-1]):
        lower, upper = min(lower*lo, lower*hi) + c, max(upper*lo, upper*hi) + c
    return lower, upper


def dyadic(value, upwards):
    scale = 2**48
    if upwards:
        return -((-value*scale).__floor__())
    return (value*scale).__floor__()


def check_pi_bounds():
    def atan_bounds(q):
        partial = sum(Q((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(20))
        return partial, partial+Q(1, 41*q**41)
    a_lo, a_hi = atan_bounds(5)
    b_lo, b_hi = atan_bounds(239)
    assert Q(3141592653589793238, 10**18) < 16*a_lo-4*b_hi
    assert 16*a_hi-4*b_lo < Q(3141592653589793239, 10**18)


def rule(order, exponent, upper):
    nodes = ([(Q(0), Q(0))] + root_intervals(order-1, exponent+1)
             if upper else root_intervals(order, exponent))
    data = []
    for lo, hi in nodes:
        norm_low = norm_high = Q(0)
        for k in range(order):
            a, b = interval_value(jacobi(k, exponent), lo, hi)
            low_square = 0 if a <= 0 <= b else min(a*a, b*b)
            factor = 2*k+exponent+1
            norm_low += factor * low_square
            norm_high += factor * max(a*a, b*b)
        weight = 1 / (norm_low if upper else norm_high)
        data.append([dyadic(lo if upper else hi, not upper), dyadic(weight, upper)])
    return data


def sectors():
    edges = list(combinations(range(4), 2))
    totals = {}
    for order in permutations(edges):
        powers = []
        for triple in combinations(range(6), 3):
            # A complement is a spanning tree unless these three edges form a star.
            if set.intersection(*(set(order[i]) for i in triple)):
                continue
            powers.append([sum(i >= j for i in triple) for j in range(1, 6)])
        minima = [min(p[j] for p in powers) for j in range(5)]
        monomials = tuple(sorted(tuple(v-m for v,m in zip(p,minima)) for p in powers))
        assert (0,)*5 in monomials and len(monomials) == 16
        exponents2 = tuple(2*(5-j)+(6-j)-4*minima[j-1] for j in range(1, 6))
        key = (exponents2, monomials)
        totals[key] = totals.get(key, 0) + 1
    return [dict(exponents=d, monomials=m, multiplicity=c) for (d,m),c in totals.items()]


def main(order):
    check_pi_bounds()
    regions = sectors()
    exponents = sorted({d for region in regions for d in region["exponents"]})
    inputs = {"sectors": regions, "rules": {}, "order": order}
    for upper, key in ((False, "lower"), (True, "upper")):
        inputs["rules"][key] = {d: rule(order, Q(d, 2), upper) for d in exponents}
    subprocess.run(["node", str(Path(__file__).with_name("sum_sectors.js"))],
                   input=json.dumps(inputs), text=True, check=True)


if __name__ == "__main__":
    order = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    if not 2 <= order <= 24:
        sys.exit("Choose an order between 2 and 24.")
    main(order)
