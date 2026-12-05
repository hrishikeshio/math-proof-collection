"""Count indecomposable two-sided path extensions of small half-length."""

from itertools import accumulate
from math import gcd, log2, sqrt


def block_reversal(mask, k):
    ends = [0, *(i for i in range(1, k) if mask & (1 << (i - 1))), k]
    return tuple(j for a, b in zip(ends, ends[1:]) for j in range(b - 1, a - 1, -1))


def connected(left, right, k):
    current = 0
    for i in range(1, k + 1):
        current = (1 + left[right[current]]) % k
        if current == 0:
            return i == k
    raise AssertionError("Two block reversals and a shift must be a permutation")


def collars(k):
    # Right mask bit zero must be clear so the rightmost old-style part is >= 4.
    rev = [block_reversal(mask, k) for mask in range(1 << (k - 1))]
    full = len(rev) - 1
    total = 0
    for right in range(0, len(rev), 2):
        eligible = full ^ right
        left = eligible
        while True:
            total += connected(rev[left], rev[right], k)
            if left == 0:
                break
            left = (left - 1) & eligible
    return total


def lower(k):
    totient = sum(gcd(k, a) == 1 for a in range(1, k + 1))
    return (k - 1) * (totient - 1) + 1


def main():
    counts = [0, 0]
    for k in range(2, 12):
        counts.append(collars(k))
        print(f"k={k:2}  count={counts[k]:5}  one-cut formula={lower(k)}")
    for cutoff in (5, 7, 9, 11):
        low, high = 0.5, 0.75
        for _ in range(55):
            z = (low + high) / 2
            if z + sum(counts[k] * z ** (2*k) for k in range(2, cutoff + 1)) < 1:
                low = z
            else:
                high = z
        print(f"Through k={cutoff}: growth {1/sqrt(z):.9f}, base-two exponent {-log2(z)/2:.9f}")


if __name__ == "__main__":
    main()
