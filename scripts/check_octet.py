"""Recompute the short-block certificates for excess 24 through 32."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
from math import comb


CORE = (0, 4, 8, 13, 31, 43, 49, 55)
FAMILIES = {
    3: [[], [4, 7, 12], [4, 8, 13, 18], [4, 8, 16, 21, 26]],
    4: [[], [6, 10], [8, 12, 16], [9, 13, 18, 23], [10, 18, 23, 27], [6, 11, 15, 22]],
    5: [[], [8], [8, 13], [10, 15, 20], [12, 17, 24, 31], [7, 12, 20, 39],
        [9, 15, 19, 29], [6, 11, 19, 36], [9, 14, 18, 27]],
    6: [[], [10], [10, 16], [12, 18, 24], [9, 16], [10, 16, 23], [8, 18, 29],
        [9, 15, 21], [7, 17, 27], [7, 13, 21]],
    7: [[], [12], [12, 19], [14, 22, 29], [11, 18, 35], [12, 19, 27], [10, 17, 32],
        [9, 21, 39], [9, 16, 29], [13, 24, 27], [8, 15, 26]],
    8: [[], [14], [14, 22], [13, 26], [13, 21], [12, 25], [12, 20], [11, 24],
        [11, 19], [10, 23], [10, 18], [9, 22], [18, 20]],
    9: [[], [16], [16, 25], [15, 28], [15, 24], [14, 27], [21, 27], [13, 24],
        [12, 27], [21, 25], [11, 24], [18, 21], [10, 20]],
    10: [[], [19], [18], [18, 28], [17, 30], [16, 32], [24, 31], [15, 27], [19, 25],
         [21, 26], [23, 27], [12, 26], [11, 29], [20, 22]],
    11: [[], [22], [20], [20, 32], [19, 34], [24, 33], [26, 34], [30, 37], [16],
         [16, 31], [15, 33], [24, 29], [14, 28], [30, 33], [12], [12, 31], [12, 23]],
}


def core_digits():
    patterns = defaultdict(list)
    for signs in product((-1, 0, 1), repeat=len(CORE)):
        value = sum(sign * (1024 + item) for sign, item in zip(signs, CORE))
        patterns[sum(signs), value].append(sum(map(abs, signs)))
    assert [widths for (_, value), widths in patterns.items() if value == 0] == [[0]]
    digits = {width: {0} for width in (3, 4, 5)}
    for (balance, _), widths in patterns.items():
        width = widths[0]
        if width in digits and balance == (1 if width % 2 else -2) and len(set(widths)) == 1:
            digits[width].add(len(widths))
    assert set(range(6)) <= digits[4]
    pairs = {first + second for first in digits[5] for second in digits[4]}
    assert set(range(18)) <= pairs
    return digits, pairs


def check_tail(excess, fixed, digits, pairs):
    extra = excess - fixed
    weight = excess + 2
    final = {pair + last for pair in pairs for last in digits[3]}
    assert extra >= 5 and set(range(22)) <= final
    ordinary = {digit + units for digit in final for units in range(extra - 5 + 1)}
    assert set(range(weight)) <= ordinary
    amounts = {digit * weight + rest for digit in pairs for rest in ordinary}
    assert 15 in pairs and 3 in digits[3]
    amounts.update(18 * weight + digit + units
                   for digit in digits[4] for units in range(extra - 4 + 1))
    required = max(17 * weight + 18, comb(excess + 4, 2))
    assert set(range(required)) <= amounts, (excess, fixed)


@cache
def spectrum(points):
    assert len(points) == len(set(points))
    return [len({sum(part) for part in combinations(points, degree)})
            for degree in range(len(points) + 1)]


def padded(points, size):
    free = size - len(points)
    assert free >= 0
    result = [0] * (size + 1)
    for degree, value in enumerate(spectrum(points)):
        for rank in range(free + 1):
            result[degree + rank] += value * comb(free, rank)
    return result


def check_windows(first, second, excess):
    size = 10 + excess
    margin = [upper - lower for upper, lower in
              zip(padded(second, size), padded(first, size))]
    for degree, digit in ((3, 5), (4, 17), (5, 17)):
        for rank, value in enumerate(padded(first, size - 2 * degree)):
            margin[degree + rank] += digit * value
    for radius in range(6 + excess):
        assert sum(margin[max(5 - radius, 0):6 + radius]) >= 0, (first, second, excess, radius)


def check_twelve(excess):
    free = excess - 8
    room = 2 * (excess + 2)
    assert room >= 10 + 1 + 2 * (free + 1)
    for rank in (1, 2):
        for side in (1, 0):
            weights = [comb(free + 2 * rank - 1 - side, rank - index)
                       for index in range(rank + 1)]
            jump = sum(weights)
            assert jump <= room
            peak = sum(((index + 1 - side) * (10 - index) + side) * value
                       for index, value in enumerate(weights))
            room += peak
        assert room >= peak + jump + 2 * (free + 1)
    assert free - 2 <= 8 * 3


def main():
    digits, pairs = core_digits()
    links = 0
    windows = 0
    for excess in range(24, 33):
        if excess >= 30:
            check_twelve(excess)
        for fixed in range(14):
            check_tail(excess, fixed, digits, pairs)
        for length in range(3, 12):
            block = tuple(range(length))
            bases = [block + tuple(outer) for outer in FAMILIES[length]]
            assert bases[0] == block
            for first, second in zip(bases, bases[1:] + [block + (length,)]):
                assert len(first) <= 13
                check_windows(first, second, excess)
                links += 1
                windows += 6 + excess
    print(f"Verified {links} links, {windows} symmetric sums and the three length-12 starts.")


if __name__ == "__main__":
    main()
