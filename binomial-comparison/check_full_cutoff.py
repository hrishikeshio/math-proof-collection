"""Certificate for the exact two-coin cutoff at every positive index."""

from math import comb

from check_quadratic_cutoff import (ONE, Poly, T, Y, at_odds, endpoint_test,
                                    field_sign, fraction_test, strip_monomial,
                                    transform)


def map_t(poly, left, right):
    """Clear (1+w)^d after substituting t=(left(y)+right(y)*w)/(1+w)."""
    degree = max(j for i, j in poly)
    numerator = left + right*T
    result = Poly()
    for j in reversed(range(degree+1)):
        coeff = Poly({(i, 0): c for (i, k), c in poly.items() if k == j})
        power = Poly({(0, i): comb(degree-j, i) for i in range(degree-j+1)})
        result = numerator*result + coeff*power
    return result


def grid_sign(poly, sign, cap=125):
    coefficients = transform(strip_monomial(poly), 0, 1, cap).values()
    assert all(sign*v > 0 for v in coefficients)
    return len(coefficients)


def n_comparison(t, twice_b):
    """Sign of N(y,t) - (2j^2+5j/2+b) after clearing positive factors."""
    a = (1-Y)*(1-Y)
    r = 1-Y*t
    return (8*(1+Y)*(r*r+Y) -
            2*t*(1+r)*(a*a+7*a*Y+(4*twice_b-4)*Y*Y))


def large_indices():
    lower_t = 2-8*Y+3*Y*Y
    upper_t = 2-8*Y+7*Y*Y
    grid_sign(n_comparison(lower_t, 9), -1)
    grid_sign(n_comparison(upper_t, 8), 1)
    grid_sign(n_comparison(2*ONE, 7), -1)
    plus = grid_sign(map_t(fraction_test(12, 2), 0*ONE, lower_t), 1)
    minus = grid_sign(map_t(fraction_test(12, 0), upper_t, 2*ONE), -1)
    print(f"All j>=31: {plus} positive and {minus} negative coefficients")


def fixed_y_coefficients(poly, j):
    """Specialize y=2j+1-2*sqrt(j(j+1)), retaining t as a variable."""
    rad = j*(j+1)
    a = 2*j+1
    powers = [(1, 0)]
    for _ in range(max(i for i, k in poly)):
        u, v = powers[-1]
        powers.append((a*u-2*rad*v, a*v-2*u))
    result = [[0, 0] for _ in range(1+max(k for i, k in poly))]
    for (i, k), c in poly.items():
        u, v = powers[i]
        result[k][0] += c*u
        result[k][1] += c*v
    return result


def interval_sign(coeff, lo, hi, den, rad, sign):
    """Check the sign on [lo/den,hi/den] by a linear fractional substitution."""
    degree = len(coeff)-1
    out = [[0, 0]]
    for k in reversed(range(degree+1)):
        nxt = [[0, 0] for _ in range(degree-k+1)]
        if k < degree:
            for i, (u, v) in enumerate(out):
                nxt[i][0] += lo*u
                nxt[i][1] += lo*v
                nxt[i+1][0] += hi*u
                nxt[i+1][1] += hi*v
        u, v = coeff[k]
        for i, entry in enumerate(nxt):
            scale = den**(degree-k)*comb(degree-k, i)
            entry[0] += scale*u
            entry[1] += scale*v
        out = nxt
    assert all(field_sign(u, v, rad) == sign for u, v in out)


def enclose_t(j, n, den):
    """Enclose t(n) by adjacent multiples of 1/den using exact comparisons."""
    lo, hi = 0, 3*den
    while hi-lo > 1:
        mid = (hi+lo)//2
        if at_odds(endpoint_test(mid, den, n, j), j) == [1]:
            hi = mid
        else:
            lo = mid
    assert at_odds(endpoint_test(lo, den, n, j), j)[0] <= 0
    assert at_odds(endpoint_test(hi, den, n, j), j) == [1]
    return lo, hi


def small_indices():
    plus = fraction_test(24, 2)
    minus = fraction_test(24, 0)
    den = 1_000_000
    exceptions = []
    for j in range(6, 31):
        m = 2*j*j+5*j//2+5
        n = m+int(j in (6, 7, 9, 11))
        _, hi = enclose_t(j, n, den)
        interval_sign(fixed_y_coefficients(plus, j), 0, hi, den, j*(j+1), 1)
        lo, hi = enclose_t(j, n-1, den)
        interval_sign(fixed_y_coefficients(minus, j), lo, hi, den, j*(j+1), -1)
        if n != m:
            exceptions.append((j, n))
    print(f"6<=j<=30: only corrections to the formula are {exceptions}")


if __name__ == "__main__":
    large_indices()
    small_indices()
