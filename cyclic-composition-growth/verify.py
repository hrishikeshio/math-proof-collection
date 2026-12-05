"""Finite independent checks for the exponential bounds; Python 3.9 or later."""

from itertools import accumulate, product
from math import log2, sqrt


TABLE = [1, 1, 2, 4, 6, 12, 14, 32, 30, 76, 62, 170, 122, 370, 232, 762, 440]


def compositions(n):
    for mask in range(1 << (n - 1)):
        cuts = [0, *(i for i in range(1, n) if mask & (1 << (i - 1))), n]
        yield tuple(b - a for a, b in zip(cuts, cuts[1:]))


def cyclic(parts):
    # Direct one-line permutation, with zero-based labels.
    n = sum(parts)
    permutation = []
    upper = n
    for size in parts:
        permutation.extend(range(upper - size, upper))
        upper -= size
    at = 0
    for length in range(1, n + 1):
        at = permutation[at]
        if at == 0:
            return length == n
    raise AssertionError("Permutation failed to return")


def check_folded_intervals(parts):
    cuts = list(accumulate(parts))
    n = cuts[-1]
    if n <= 4:
        return
    odd_ends = {end for size, end in zip(parts, cuts) if size % 2}
    assert len(odd_ends) == 2 - n % 2
    actual = set(cuts)

    def allowed(position):
        return position % 2 == max([0] + [r for r in odd_ends if r < position]) % 2

    interval_word = ""
    for x in range(1, (n + 1) // 2):
        y = n - x
        if x in odd_ends or y in odd_ends:
            interval_word = ""
            continue
        left, right = allowed(x), allowed(y)
        assert x not in actual or left
        assert y not in actual or right
        if left == right:
            assert not (x in actual and y in actual)
            interval_word = ""
        else:
            interval_word += str(int((x if left else y) in actual))
            assert not interval_word.endswith("11011")


def children(parts, maximum):
    tail = parts[1:]
    if sum(parts) + 2 <= maximum:
        yield (1, *reversed(tail), 2)
    for size in range(4, (maximum - sum(parts)) // 2 + 1, 2):
        yield (1, size, *tail, size)


def check_extensions():
    maximum = 36
    for seed in ((1,), (1, 1)):
        seen = {seed}
        stack = [seed]
        counts = [0] * ((maximum - sum(seed)) // 2 + 1)
        while stack:
            parent = stack.pop()
            counts[(sum(parent) - sum(seed)) // 2] += 1
            for child in children(parent, maximum):
                assert child not in seen and cyclic(child)
                seen.add(child)
                stack.append(child)
        expected = [1]
        for m in range(1, len(counts)):
            expected.append(expected[m - 1] + sum(expected[m - i] for i in range(4, m + 1, 2)))
        assert counts == expected
        print(f"Seed {seed}: checked {len(seen)} distinct cyclic compositions through n={maximum}.")


def check_words():
    # States are longest suffixes that are proper prefixes of the forbidden word.
    next_states = [(0, 1), (0, 2), (3, 2), (0, 4), (0, None)]
    counts = [1, 0, 0, 0, 0]
    totals = []
    for n in range(16):
        brute = sum("11011" not in "".join(word) for word in product("01", repeat=n))
        assert sum(counts) == brute
        totals.append(brute)
        if n >= 5:
            assert brute == 2 * totals[n-1] - totals[n-3] + totals[n-4] + totals[n-5]
        updated = [0] * 5
        for state, outgoing in enumerate(next_states):
            for target in outgoing:
                if target is not None:
                    updated[target] += counts[state]
        counts = updated
    print("Avoidance automaton and recurrence agree with all binary words through length 15.")


def increasing_root(function, low, high):
    assert function(low) < 0 < function(high)
    for _ in range(60):
        point = (low + high) / 2
        if function(point) < 0:
            low = point
        else:
            high = point
    return (low + high) / 2


def main():
    for n, expected in enumerate(TABLE, 1):
        count = 0
        for parts in compositions(n):
            if cyclic(parts):
                count += 1
                check_folded_intervals(parts)
                if parts[0] == 1:
                    assert all(cyclic(child) for child in children(parts, n + 12))
        assert count == expected, (n, expected, count)
    print("All 131071 compositions through n=17 checked; cyclic counts match Huang's Table 1.")
    check_extensions()
    check_words()
    b = increasing_root(lambda x: x**5 - 2*x**4 + x*x - x - 1, 1.94, 1.95)
    z = increasing_root(lambda x: x + x**4 / (1 - x*x) - 1, 0.65, 0.67)
    lower, upper = 1 / sqrt(z), sqrt(b)
    print(f"Growth bounds {lower:.9f}, {upper:.9f}; exponents {log2(lower):.9f}, {log2(upper):.9f}.")


if __name__ == "__main__":
    main()
