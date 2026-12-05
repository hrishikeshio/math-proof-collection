"""Reproduce the finite certificate used in balanced.md, using two graph models."""

from fractions import Fraction
from itertools import accumulate
from math import log2
from argparse import ArgumentParser

from collars import block_reversal, connected


EXPECTED = [1, 1, 4, 7, 22, 41, 113, 261, 608, 1525, 3601, 8975]


def doubled_edges(mask, k, start):
    boundaries = [0] + [2*i for i in range(1, k) if mask & (1 << (i - 1))] + [2*k]
    mates = list(range(2*k + 1))
    for a, b in zip(boundaries, boundaries[1:]):
        for t in range(a, b):
            mates[start+t] = start+a+b-1-t
    return mates


def visits_all(left, right, k):
    # All non-endpoints have two neighbors. Starting from the endpoint labelled
    # zero, alternate the explicitly constructed right and left matchings.
    site = 0
    for length in range(2*k):
        site = (left if length % 2 else right)[site]
        if site == 2*k:
            return length == 2*k - 1
    return False


def compute_count(k):
    half = [block_reversal(mask, k) for mask in range(1 << (k - 1))]
    left_matching = [doubled_edges(mask, k, 1) for mask in range(len(half))]
    right_matching = [doubled_edges(mask, k, 0) for mask in range(len(half))]
    total = 0
    for right in range(len(half)):
        available = (len(half) - 1) ^ right
        left = available
        while True:
            by_cycle = connected(half[left], half[right], k)
            by_path = visits_all(left_matching[left], right_matching[right], k)
            assert by_cycle == by_path, (k, left, right)
            total += by_path
            if left == 0:
                break
            left = (left - 1) & available
    return total


def check_fold(parts):
    """Recover the successive double-cut cells directly from the actual cut set."""
    n = sum(parts)
    cuts = list(accumulate(parts))
    present = set(cuts)
    odd = [right for length, right in zip(parts, cuts) if length % 2]
    marked = {min(right, n - right) for right in odd}
    intervals = [[]]
    for x in range(1, (n+1)//2):
        if x in marked:
            intervals.append([])
        else:
            intervals[-1].append(x)

    staggered_count = 0
    for interval in filter(None, intervals):
        first = interval[0]
        outside = sum(not (first < end < n-first) for end in odd)
        if outside % 2 == 0:
            assert all(not (x in present and n-x in present) for x in interval)
            continue
        staggered_count += 1
        low_on_left = first % 2 == sum(end < first for end in odd) % 2
        bits = []
        for x, y in zip(interval[::2], interval[1::2]):
            low, up = (x, n-y) if low_on_left else (n-x, y)
            bits.append((low in present, up in present))
        joints = [i for i, pair in enumerate(bits) if pair == (True, True)]
        for i, j in zip(joints, joints[1:]):
            k = j-i
            masks = [sum(1 << (d-1) for d in range(1,k) if bits[i+d][side])
                     for side in (1, 0)]
            assert (masks[0] & masks[1]) == 0
            assert visits_all(doubled_edges(masks[0], k, 1),
                              doubled_edges(masks[1], k, 0), k)
    assert staggered_count <= 1


def check_cyclic_compositions():
    from verify import TABLE, compositions, cyclic

    balanced = [1, 2, 6, 14, 34, 68, 150, 296]
    for n, total in enumerate(TABLE, 1):
        cyclic_count = balanced_count = 0
        for parts in compositions(n):
            if not cyclic(parts):
                continue
            check_fold(parts)
            cyclic_count += 1
            if n % 2 == 0 and n//2 in set(accumulate(parts)):
                balanced_count += 1
        assert cyclic_count == total
        if n % 2 == 0:
            assert balanced_count == balanced[n//2 - 1]
    print("All cyclic compositions through n=17 obey the folded decomposition; both Huang tables agree.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--terms", type=int, default=12,
                        help="number of terms to compute (at least 12; work grows geometrically)")
    terms = parser.parse_args().terms
    if terms < 12:
        parser.error("the finite certificate requires at least 12 terms")
    counts = [compute_count(k) for k in range(1, terms + 1)]
    assert counts[:12] == EXPECTED
    result = sum(Fraction(count, 3**k) for k, count in enumerate(counts[:12], 1))
    assert result == Fraction(537377, 531441) and result > 1
    print(f"h_1,...,h_{terms} = {counts}")
    print(f"First 12 terms at 1/3: {result} > 1.")
    print(f"Every disjoint pair through k={terms} agreed under both tests.")
    check_cyclic_compositions()

    def partial(value):
        return sum(count * value**k for k, count in enumerate(counts, 1))

    # Rational bisection with a proven majorant for the infinite tail.
    def bisect(upper_series):
        lo, hi = Fraction(0), Fraction(1, 3)
        for _ in range(45):
            mid = (lo + hi) / 2
            value = partial(mid)
            if upper_series:
                value += mid * (3*mid)**len(counts) / (1 - 3*mid)
            if value >= 1:
                hi = mid
            else:
                lo = mid
        return lo if upper_series else hi

    rmin, rmax = bisect(True), bisect(False)
    scale = 10**9
    rlo = (rmin.numerator * scale) // rmin.denominator
    rhi = -((-rmax.numerator * scale) // rmax.denominator)
    print(f"From {terms} terms: 0.{rlo:09d} < R < 0.{rhi:09d}.")

    # A floating approximation proposes the endpoints in thousandths.
    # Exact rational powers verify both strict inequalities.
    alo = int(-250 * log2(float(rmax)))
    ahi = int(-250 * log2(float(rmin))) + 1
    assert rmax**250 * 2**alo < 1 and rmin**250 * 2**ahi > 1
    print(f"Certified growth exponent: 0.{alo:03d} < alpha < 0.{ahi:03d}.")


if __name__ == "__main__":
    main()
