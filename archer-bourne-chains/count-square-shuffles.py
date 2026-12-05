"""Count 312-avoiding permutations with 132-avoiding square by classification."""

import argparse
from functools import cache


@cache
def short_middles(b, e, inserted):
    """Count marked terminal orders by splitting at their minimum."""
    intervals = ((1, b - e), (b - e + 1, b), (1, inserted))

    @cache
    def count(left, right, decreasing):
        if left > right:
            return 1
        total = 0
        for root in range(left, right + 1):
            if left == 1 and right == b and root <= inserted:
                continue
            left_modes = decreasing
            for index, (start, end) in enumerate(intervals):
                if start <= root <= end:
                    if decreasing & (1 << index) and root < min(right, end):
                        break
                    left_modes |= 1 << index
            else:
                total += count(left, root - 1, left_modes) * count(root + 1, right, decreasing)
        return total

    return count(1, b, 0)


@cache
def layered_heights(size):
    """Number of compositions of size by their largest part."""
    up_to = [0]
    for height in range(1, size + 1):
        counts = [1]
        for length in range(1, size + 1):
            counts.append(sum(counts[max(0, length - height):length]))
        up_to.append(counts[size])
    return tuple(up_to[h] - up_to[h - 1] for h in range(1, size + 1))


def first_components(n, height=None):
    if height is None:
        height = n
    # First card a with n-a <= a/2. Each middle of size j>0 is layered.
    low = max(0, n - height)
    high = n // 3
    total = 0
    if low <= high:
        total = 1 << high
        if low:
            total -= 1 << (low - 1)
    for b in range(1, min((n - 1) // 3, height // 2) + 1):
        # A layered head of size r+b contributes at every length >=4b+r.
        choices = max(0, n - 4 * b)
        if choices:
            if height >= n:
                total += choices * (1 << (b - 1))
            else:
                for largest, count in enumerate(layered_heights(b), start=1):
                    total += count * max(0, min(choices, height - b - largest))
        # B-block heads have height 2B and minimum length (h+1)B+2b, h>=2.
        for block in range(b + 1, min((n - 2 * b) // 3, height // 2) + 1):
            total += (n - 2 * b) // block - 2
        # The unique shorter core has length n-inserted and middle size m.
        for inserted in range(b):
            m = n - 2 * b - inserted
            if m >= 2 * b:
                total += 1 << (b - inserted - 1)
            elif m >= b:
                total += short_middles(b, m - b, inserted)
    return total


def shuffle_counts(size, height=None):
    """Return the indecomposable and full counts, indexed by positive size."""
    indecomposable = [0]
    full = [0]
    recent = 0
    for n in range(1, size + 1):
        value = first_components(n, height)
        indecomposable.append(value)
        full.append(value + recent)
        recent += full[n]
        if height is not None and n >= height:
            recent -= full[n - height]
    return indecomposable, full


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int, help="largest positive deck size")
    parser.add_argument("--height", type=int, help="maximum decreasing-subsequence length")
    args = parser.parse_args()
    if args.size < 1 or (args.height is not None and args.height < 1):
        parser.error("size and any height must be positive")
    blocks, all_shuffles = shuffle_counts(args.size, args.height)
    print("cards  first components  all shuffles")
    for n in range(1, args.size + 1):
        print(f"{n:5d}  {blocks[n]:16d}  {all_shuffles[n]}")
