"""Generate the two independent digits and check the mixed schedule by subset enumeration."""

from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import sys

from check_chains import FIVE, UNIT, available, capacity, require
from check_remaining import OCTET, remaining


DATA = Path(__file__).resolve().parents[1] / 'data' / 'mixed_grid.txt'
PLANS = [(1, 1), (2, 1), (1, 2), (2, 2), (3, 2), (3, 3), (4, 3), (5, 3), (5, 4), (6, 4)]


def find_grid():
    rng = Random(103)
    records = {
        (12, 13): [0, 14, 20, 23, 27, 52, 86, 117, 134, 135, 136],
        (13, 13): [0, 5, 18, 26, 34, 54, 73, 77, 135, 136, 138],
    }
    for trial in range(500000):
        unique = 3 if trial % 5 == 0 else 2
        limit = rng.choice((340, 420, 600)) if unique == 3 else rng.choice(
            (107, 124, 145, 162, 180, 195, 210, 240, 280, 320, 360, 420, 510, 650, 800))
        points = [0]
        masks = [1, 1, 0, 0, 0, 0]
        for _ in range(90):
            value = rng.randint(1, limit)
            if any(masks[degree] & (masks[degree - 1] << value) for degree in range(1, unique + 1)):
                continue
            points.append(value)
            for degree in range(5, 0, -1):
                masks[degree] |= masks[degree - 1] << value
            if len(points) == 11:
                break
        if len(points) != 11:
            continue
        third = 165 - masks[3].bit_count()
        fourth = 330 - masks[4].bit_count() - 5 * third
        if third > 13 or not 0 <= fourth <= 13:
            continue
        if 462 - masks[5].bit_count() != 10 * third + 3 * fourth:
            continue
        key = third, fourth
        if key not in records or sum(points) < sum(records[key]):
            records[key] = sorted(points)
        if len(records) == 196:
            return [records[first, second] for first in range(14) for second in range(14)]
    raise ValueError(sorted(set((first, second) for first in range(14) for second in range(14)) - records.keys()))


def verify_grid(grid):
    require(len(grid) == 196, len(grid))
    for index, points in enumerate(grid):
        third, fourth = divmod(index, 14)
        require(len(points) == len(set(points)) == 11, index)
        for degree in range(12):
            count = len({sum(part) for part in combinations(points, degree)})
            if degree >= 3:
                count += third * comb(5, degree - 3)
            if degree >= 4:
                count += fourth * comb(3, degree - 4)
            require(count == comb(11, degree), (index, degree))


def works(order, excess, heads, tails):
    spare = available(excess)
    if 11 * heads + (2 * order + 8) * tails > 2 * order + spare:
        return False
    caps = [0, 0, 0, 13 * heads, 13 * heads] + [48 * tails] * (order - 5) + [72 * tails]
    rank = order - 3
    risk = 0
    for digit in reversed(caps):
        risk = digit * UNIT + risk * rank // (2 * rank + spare) + 1
    return all(UNIT * (excess + 3 * left + 1) <= (UNIT - risk) * (left + 1) * caps[degree]
               for degree, left in enumerate(range(rank, -1, -1), 3))


if __name__ == '__main__':
    if sys.argv[1:] == ['--generate']:
        grid = find_grid()
        verify_grid(grid)
        DATA.write_text(''.join(' '.join(map(str, points)) + '\n' for points in grid))
    verify_grid([list(map(int, line.split())) for line in DATA.read_text().splitlines()])
    for steps, top in [(2, 48), (4, 72)]:
        require(capacity((OCTET, FIVE), 8, steps, 1, UNIT) >= (top + 1) * UNIT, steps)
    counts = Counter()
    for order, excess in remaining():
        plan = next((pair for pair in PLANS if works(order, excess, *pair)), None)
        require(plan is not None, (order, excess))
        counts[plan] += 1
    print('Verified 196 sets and', sum(counts.values()), 'pairs', dict(counts))
