"""Exact polynomial certificate for the j=1 Addona--Wagon--Wilf intersection."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Quadratic:
    """The algebraic integer a + b*sqrt(2)."""

    a: int
    b: int = 0

    def __add__(self, other):
        return Quadratic(self.a + other.a, self.b + other.b)

    def __mul__(self, other):
        return Quadratic(self.a * other.a + 2 * self.b * other.b,
                         self.a * other.b + self.b * other.a)

    def sign(self):
        if self.a >= 0 and self.b >= 0:
            return int(self.a > 0 or self.b > 0)
        if self.a <= 0 and self.b <= 0:
            return -1
        if self.a > 0:
            return 1 if self.a**2 > 2 * self.b**2 else -1
        return 1 if 2 * self.b**2 > self.a**2 else -1


ZERO = Quadratic(0)
ONE = Quadratic(1)
ODDS = Quadratic(3, -2)


def add(*polynomials):
    answer = [ZERO] * max(map(len, polynomials))
    for polynomial in polynomials:
        for j, coefficient in enumerate(polynomial):
            answer[j] = answer[j] + coefficient
    return answer


def scale(scalar, polynomial):
    if isinstance(scalar, int):
        scalar = Quadratic(scalar)
    return [scalar * coefficient for coefficient in polynomial]


def product(left, right):
    answer = [ZERO] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            answer[i + j] = answer[i + j] + x * y
    return answer


def certify_interval(left, right, depth=24):
    """Substitute rho=(left.num+right.num*z)/(left.den+right.den*z)."""
    n = [Quadratic(left[0]), Quadratic(right[0])]
    h = [Quadratic(left[1]), Quadratic(right[1])]
    nn, hh = product(n, n), product(h, h)
    diff = add(hh, scale(-1, nn))
    odds_sum = add(n, scale(ODDS, h))
    divisor = product(product(odds_sum, odds_sum), diff)
    nh = product(n, h)
    k = product(scale(Quadratic(2) * ODDS, nh), diff)
    mk = product(nh, add(nn, scale(Quadratic(2) * ODDS + ODDS * ODDS, hh)))
    numerator, denominator = [Quadratic(2)], [ONE]
    for j in reversed(range(depth)):
        left_factor = add(scale(j + 1, divisor), scale(2, mk), scale(2*j + 3, k))
        right_factor = add(mk, scale(j + 2, k))
        numerator, denominator = (
            scale(2*j + 1, product(divisor, denominator)),
            add(product(left_factor, denominator),
                scale(-1, product(right_factor, numerator))),
        )
    test = add(product(add(h, scale(-1, n)), denominator),
               scale(-1, product(h, numerator)))
    signs = [coefficient.sign() for coefficient in test]
    assert signs[:94] == [1] * 94 and all(s == 0 for s in signs[94:]), signs
    return signs.count(1)


if __name__ == "__main__":
    count = certify_interval((2, 5), (1, 1))
    assert count == 94
    print(f"{count} strictly positive coefficients; all others vanish.")
