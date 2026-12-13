"""Find and independently check the shared rows for orders four through six."""

from collections import defaultdict
from itertools import combinations
from math import comb
from pathlib import Path

from check_chains import examples


DATA = Path(__file__).resolve().parents[1] / 'data' / 'fifth_rows.txt'


def profile(points):
    masks = [1, 0, 0, 0, 0, 0]
    for point in points:
        for degree in range(5, 0, -1):
            masks[degree] |= masks[degree - 1] << point
    return [mask.bit_count() for mask in masks]


def digits(points, counts):
    size = len(points)
    assert 8 <= size <= 14 and len(set(points)) == size
    assert counts[:3] == [1, size, comb(size, 2)]
    first = comb(size, 3) - counts[3]
    second = comb(size, 4) - counts[4] - (size - 6) * first
    last = comb(size, 5) - counts[5] - comb(size - 6, 2) * first - (size - 8) * second
    return first, second, 35 * second + last


def choices():
    yield (0, 1, 2, 4, 8, 16, 32, 64)
    for points in examples():
        if len(points) <= 14:
            yield points
        if len(points) == 14 and points[0] == 0 and max(points) > 700:
            for delta in (1, 2, 3):
                other = (delta, *points[1:])
                if len(set(other)) == 14 and profile(other)[2] == 91:
                    yield other


def find_rows():
    records = defaultdict(dict)
    for points in choices():
        first, second, value = digits(points, profile(points))
        if first > 25:
            continue
        group = records[first]
        key = second, value
        if key not in group or sum(points) < sum(group[key]):
            group[key] = tuple(sorted(point - min(points) for point in points))
    for first in range(26):
        group = records[first]
        row = []
        previous = (0, 0)
        while previous[0] < 29 or previous[1] < 29 * 35:
            step = 7 if row else 0
            key = max((pair for pair in group if pair[0] <= previous[0] + step
                       and pair[1] <= previous[1] + 35 * step),
                      key=lambda pair: (pair[1], pair[0]))
            assert not row or key[1] > previous[1], (first, previous)
            row.append(group[key])
            previous = key
        yield row


def check():
    rows = DATA.read_text().splitlines()
    assert len(rows) == 26
    number = 0
    for target, row in enumerate(rows):
        previous = (0, 0)
        ceiling = (0, 0, 0)
        for position, group in enumerate(row.split('|')):
            points = tuple(map(int, group.split()))
            counts = [len({sum(part) for part in combinations(points, degree)})
                      for degree in range(7)]
            first, second, value = digits(points, counts)
            assert first == target
            step = 7 if position else 0
            assert second <= previous[0] + step and value <= previous[1] + 35 * step
            previous = second, value
            fifth = value - 35 * second
            padded = sum(comb(14 - len(points), 6 - degree) * total
                         for degree, total in enumerate(counts))
            sixth = comb(14, 6) - padded - 56 * first - 15 * second - 4 * fifth
            middle = 10 * second + fifth
            assert second <= ceiling[0] and middle <= ceiling[1] and sixth <= ceiling[2]
            ceiling = second + 7, middle + 92, sixth + 17
            number += 1
        assert previous[0] >= 29 and previous[1] >= 29 * 35
        assert ceiling[0] >= 34 and ceiling[1] >= 365 and ceiling[2] >= -64
    print(f'Checked {number} sets in {len(rows)} rows at orders four through six.')


if __name__ == '__main__':
    import sys

    if sys.argv[1:] == ['--generate']:
        lines = ['|'.join(' '.join(map(str, points)) for points in row) for row in find_rows()]
        DATA.write_text('\n'.join(lines) + '\n')
    check()
