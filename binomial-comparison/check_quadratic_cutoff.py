"""Exact polynomial signs for the Addona--Wagon--Wilf intersection cutoff."""

from collections import defaultdict
from math import comb


class Poly(dict):
    """Sparse integer polynomial in y,t. Keys are pairs of exponents."""

    def __add__(self, other):
        if isinstance(other, int):
            other = Poly({(0, 0): other})
        terms = defaultdict(int, self)
        for key, value in other.items():
            terms[key] += value
        return Poly({key: value for key, value in terms.items() if value})

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly({key: value * other for key, value in self.items() if other})
        terms = defaultdict(int)
        for (i, j), x in self.items():
            for (k, l), z in other.items():
                terms[i+k, j+l] += x*z
        return Poly({key: value for key, value in terms.items() if value})

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return other + (-1)*self


Y = Poly({(1, 0): 1})
T = Poly({(0, 1): 1})
ONE = Poly({(0, 0): 1})


def transform(poly, coordinate, num, den):
    """Homogenize after replacing x by num*z/(den*(1+z))."""
    degree = max(index[coordinate] for index in poly)
    terms = defaultdict(int)
    for (i, j), value in poly.items():
        k = (i, j)[coordinate]
        scaled = value * num**k * den**(degree-k)
        for h in range(degree-k+1):
            index = (i+h, j) if coordinate == 0 else (i, j+h)
            terms[index] += scaled * comb(degree-k, h)
    return Poly({key: value for key, value in terms.items() if value})


def strip_monomial(poly):
    a = min(i for i, j in poly)
    b = min(j for i, j in poly)
    return Poly({(i-a, j-b): c for (i, j), c in poly.items()})


def fraction_test(depth, terminal=2):
    rho = 1-Y*T
    d = 2*(rho+Y)*(rho+Y)*(1-rho*rho)
    b = 4*Y*rho*(1-rho*rho)
    c = rho*((1+6*Y-Y*Y)*rho*rho+1-2*Y+3*Y*Y)
    j = depth-1
    top = (2*j+1)*d
    bottom = (j+1)*d+(2-terminal)*c+(2*j+3-terminal*(j+2))*b
    for j in reversed(range(depth-1)):
        top, bottom = ((2*j+1)*d*bottom,
            ((j+1)*d+2*c+(2*j+3)*b)*bottom - (c+(j+2)*b)*top)
    return strip_monomial(Y*T*bottom-top)


def field_sign(u, v, rad):
    """Sign of u+v*sqrt(rad), for nonsquare positive rad."""
    if not v:
        return (u > 0) - (u < 0)
    if not u or (u > 0) == (v > 0):
        return (v > 0) - (v < 0)
    a = u*u-rad*v*v
    return (1 if u > 0 else -1) * ((a > 0) - (a < 0))


def at_odds(poly, j):
    """Signs of t-coefficients at y=2j+1-2*sqrt(j(j+1))."""
    a = 2*j+1
    rad = j*(j+1)
    powers = [(1, 0)]
    for _ in range(max(i for i, k in poly)):
        u, v = powers[-1]
        powers.append((a*u-2*rad*v, a*v-2*u))
    cols = defaultdict(lambda: [0, 0])
    for (i, k), c in poly.items():
        u, v = powers[i]
        cols[k][0] += c*u
        cols[k][1] += c*v
    return [field_sign(u, v, rad) for u, v in cols.values()]


def endpoint_test(num, den, n=None, j=None):
    """Positive when the upper bound num/den lies beyond the required t."""
    r = den-num*Y
    up = Y*(den*den-r*r)
    down = (1+Y)*(r*r+den*den*Y)
    if n is not None:
        return (2*n+2*j-1)*up-down
    # n=3j^2-1 and j=(1-y)^2/(4y), clear a factor 16y^2.
    a = (1-Y)*(1-Y)
    return (6*a*a+8*Y*a-48*Y*Y)*up - 16*Y*Y*down


def preceding_increment(j, n):
    """Exact sign at n using 2n+2j-1 as reciprocal of the coin gap."""
    rad = j*(j+1)
    gap_inv = 2*n+2*j-1
    scale = 4*(j+1)*gap_inv
    up = (gap_inv-2*(j+1), 2)
    down = (up[0]+4*(j+1), 2)
    hold = (scale-up[0]-down[0], -4)

    def product(a, b):
        return a[0]*b[0]+rad*a[1]*b[1], a[0]*b[1]+a[1]*b[0]

    probabilities = [(1, 0)]
    m = n+2*j-1
    for _ in range(m):
        next_row = [[0, 0] for _ in range(len(probabilities)+2)]
        for i, old in enumerate(probabilities):
            for jump, weight in enumerate((down, hold, up)):
                u, v = product(old, weight)
                next_row[i+jump][0] += u
                next_row[i+jump][1] += v
        probabilities = next_row
    gain = product(up, probabilities[m])
    loss = product(down, probabilities[m+1])
    return field_sign(gain[0]-loss[0], gain[1]-loss[1], rad)


def verify():
    special = [(2, 16, 1392), (3, 31, 1434), (4, 48, 1538), (5, 69, 1610)]
    polynomial = fraction_test(24)
    for j, n, cap in special:
        assert preceding_increment(j, n-1) == 1
        assert at_odds(endpoint_test(cap, 1000, n, j), j) == [1]
        signs = at_odds(transform(polynomial, 1, cap, 1000), j)
        assert min(signs) == 1, (j, signs)
        print(f"j={j}: exact cutoff {n}")
    interval = transform(transform(fraction_test(16), 0, 1, 25), 1, 3, 2)
    assert min(interval.values()) > 0
    ends = transform(strip_monomial(endpoint_test(3, 2)), 0, 1, 25)
    assert min(ends.values()) > 0
    print(f"j>=6: {len(interval)} positive coefficients; n0(j)<3j^2")


if __name__ == "__main__":
    verify()
