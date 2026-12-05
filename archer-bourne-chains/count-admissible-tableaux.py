"""Evaluate the determinant sum in admissible-tableaux.md for a list of row lengths."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import factorial, prod


def determinant(rows):
    """Exact elimination, including the empty determinant."""
    value = Fraction(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if rows[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            rows[j], rows[pivot] = rows[pivot], rows[j]
            value = -value
        diagonal = rows[j][j]
        value *= diagonal
        for i in range(j + 1, len(rows)):
            scale = rows[i][j] / diagonal
            if scale:
                for k in range(j + 1, len(rows)):
                    rows[i][k] -= scale * rows[j][k]
    return value


@cache
def skew_count(outer, inner):
    padded = inner + (0,) * (len(outer) - len(inner))
    matrix = []
    for i, a in enumerate(outer):
        row = []
        for j, b in enumerate(padded):
            diff = a - b - i + j
            row.append(Fraction(1, factorial(diff)) if diff >= 0 else Fraction(0))
        matrix.append(row)
    result = determinant(matrix) * factorial(sum(outer) - sum(inner))
    assert result.denominator == 1
    return int(result)


def subpartitions(outer, cap, i=0):
    yield ()
    if i < len(outer):
        for first in range(1, min(cap, outer[i]) + 1):
            for tail in subpartitions(outer, first, i + 1):
                yield (first,) + tail


def admissible(rows):
    if not rows:
        return 1
    if any(a <= 0 for a in rows) or any(a < b for a, b in zip(rows, rows[1:])):
        raise ValueError("Row lengths must be positive and in decreasing or equal order.")
    columns = tuple(sum(length >= i for length in rows) for i in range(1, rows[0] + 1))
    groups = [(h, len(tuple(group))) for h, group in groupby(columns)]
    height, count = groups[0]
    states = {(height,) * count: 1}
    for height, count in groups[1:]:
        following = Counter()
        prefix = (height,) * (count - 1) + ((height - 1,) if height > 1 else ())
        for outer, weight in states.items():
            for inner in subpartitions(outer, height - 1):
                following[prefix + inner] += weight * skew_count(outer, inner)
        states = following
    return sum(weight * skew_count(outer, ()) for outer, weight in states.items())


def shapes(size, cap):
    if size == 0:
        yield ()
    for first in range(min(size, cap), 0, -1):
        for tail in shapes(size - first, first):
            yield (first,) + tail


def ordinary(rows):
    hooks = (length - col + sum(lower >= col for lower in rows[i + 1:]) + 1
             for i, length in enumerate(rows) for col in range(1, length + 1))
    return factorial(sum(rows)) // prod(hooks)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=int, nargs="*", help="row lengths, e.g. 3 2 1")
    parser.add_argument("--total", type=int, metavar="N", help="sum the counts over shapes of size N")
    args = parser.parse_args()
    if args.total is None:
        try:
            print(admissible(tuple(args.rows)))
        except ValueError as error:
            parser.error(str(error))
    else:
        if args.rows or args.total < 0:
            parser.error("--total needs a nonnegative size and no row lengths.")
        diagrams = list(shapes(args.total, args.total))
        admissible_total = sum(admissible(rows) for rows in diagrams)
        ordinary_total = sum(ordinary(rows) for rows in diagrams)
        print(f"{admissible_total} of {ordinary_total} ({admissible_total / ordinary_total:.4%})")
