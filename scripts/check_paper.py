"""Recompute the examples and signed tables in the full spectrum manuscript."""

from itertools import combinations
from math import comb

from check_chains import FIVE, SEVEN, options, require
from check_fifth import DATA as FIFTH_ROWS
from check_mixed import DATA
from check_remaining import OCTET, schedule


def count(points, order):
    return len({sum(part) for part in combinations(points, order)})


def padded(points, order, size):
    return sum(count(points, degree) * comb(size - len(points), order - degree)
               for degree in range(order + 1))


def check_example():
    block = [0, 1, 2, 3, 4]
    points = block + [8, 247, 262, 767, 849, 878, 937, 1236]
    require(count(points, 5) == 1000, points)
    upper = [padded(range(length), 5, 13) for length in range(13, 2, -1)]
    require(upper == [41, 69, 114, 184, 288, 432, 615, 825, 1035, 1203, 1287], upper)
    moving = [padded(block + [point], 5, 13) for point in range(5, 10)]
    require(moving == [825, 888, 951, 1014, 1035], moving)


def check_signed_tables():
    for order in range(7, 45):
        schedule(order)
    binary = (OCTET, (1, 3, 9, 27, 81, 243, 729))
    bridge = ((0, 4, 8, 13, 31, 43, 49, 55),)
    for groups, tests in [
        ((FIVE,), [(4, 1, 3), (4, 2, 7)]),
        ((OCTET,), [(4, 1, 6), (5, 1, 8)]),
        ((OCTET, FIVE), [(8, 2, 48), (8, 4, 72)]),
        ((SEVEN, FIVE), [(6, 1, 7), (7, 2, 31), (7, 4, 44)]),
        (bridge, [(4, 1, 5), (5, 2, 17), (5, 3, 21)]),
        (binary, [(width, 1, 6 if width == 4 else 8 if 5 <= width <= 12 else 1)
                  for width in range(1, 16)]),
    ]:
        table = options(groups)
        for start, steps, bound in tests:
            totals = {0}
            for width in range(start, start - steps, -1):
                totals = {prior + digit for prior in totals for digit in table[width]}
            require(set(range(bound + 1)) <= totals, (groups, start, steps, bound))
    require({0, 5, 8, 12} <= set(options(bridge)[5]), 'bridge, support five')
    require({0, 4} <= set(options(bridge)[3]), 'bridge, support three')


def check_fourth():
    grid = DATA.read_text().splitlines()
    sources = [(8, 9), None, (111, 6), (68, 6), (164, 0), (181, 8)]
    deficits = {9 * cubic + last for cubic in range(8) for last in range(8)}
    for cubic, source in enumerate(sources):
        if source is None:
            points = [0, 45, 65, 77, 107, 138, 145, 194, 216, 275]
        else:
            row, deleted = source
            points = list(map(int, grid[row].split()))
            del points[deleted]
        require(len(points) == len(set(points)) == 10, points)
        counts = [count(points, degree) for degree in range(2, 5)]
        require(counts == [45, 120 - cubic, 202 - 4 * cubic], (cubic, counts))
        for position in (5, 6):
            base = [0, 1, 2, 3, position]
            separated = base + [100000 + 100 * point for point in points]
            loss = padded(base, 4, 15) - count(separated, 4)
            require(loss == 9 * cubic + 8, (position, points, loss))
            deficits.add(loss)
    require(set(range(55)) <= deficits, 'order four, ten free points')


def check_fourth_bands():
    def losses(points, width):
        require(padded(points, 2, width) == comb(width, 2), points)
        return tuple(comb(width, degree) - padded(points, degree, width) for degree in (3, 4))

    grid = [losses(list(map(int, line.split())), 11) for line in DATA.read_text().splitlines()]
    rows = [losses(list(map(int, group.split())), 14)
            for line in FIFTH_ROWS.read_text().splitlines() for group in line.split('|')]
    bands = 0
    for free in range(11, 49):
        if free < 20:
            table, width, copies, units = grid, 11, 1, free - 11
        else:
            copies, rest = divmod(free - 6, 14)
            table, width, units = rows, 14, rest + 6
        for length in range(3, free):
            size = free + length + 1
            excess = size - 8
            if length >= 5 and (excess <= max(10, 3 * length - 7)
                                or length == 9 and excess <= 23):
                continue
            costs = {fourth + (size - width) * third for third, fourth in table}
            reachable = (1 << (units + 1)) - 1
            for _ in range(copies):
                prior = reachable
                reachable = 0
                for cost in costs:
                    reachable |= prior << cost
            jump = sum(comb(free, 4 - degree) for degree in range(2, min(length, 5)))
            require((~reachable) & ((1 << jump) - 1) == 0, (free, length, jump))
            bands += 1
    return bands


if __name__ == '__main__':
    check_example()
    check_signed_tables()
    check_fourth()
    bands = check_fourth_bands()
    print(f'Verified the opening example, signed tables, six ten-point sets and {bands} fourth-order bands.')
