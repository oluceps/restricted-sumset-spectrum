"""Check the prescribed signed relations in DENSE.md by direct subset sums."""

from itertools import combinations
from math import comb


def relations(total, degrees):
    count = len(degrees)
    width = 1 << count.bit_length()
    if not count or any(2 * degree < width + count + 1 or 2 * degree >= total
                        for degree in degrees):
        raise ValueError('Unsupported signed support sizes')
    result = []
    for index, degree in enumerate(degrees):
        row = [(-1)**((index + 1) & offset).bit_count() for offset in range(width)]
        row.extend(0 if index == slot else (-1)**slot for slot in range(count))
        extra = 2 * degree - width - count + 1
        positive = (extra - sum(row)) // 2
        row.extend([1] * positive + [-1] * (extra - positive))
        row.extend([0] * (total - len(row)))
        if sum(row) or len(row) != total or row.count(1) != degree:
            raise ValueError('Invalid signed support')
        result.append(row)
    return result


def project(total, rows):
    radix = 2 * len(rows) + 3
    powers = [radix**position for position in range(total)]
    width = 1 << len(rows).bit_length()
    points = powers.copy()
    for slot, row in enumerate(rows):
        encoded = sum(entry * power for entry, power in zip(row, powers))
        points[0] -= encoded
        points[width + slot] += (-1)**slot * encoded
    return points


def verify(total, degrees):
    rows = relations(total, degrees)
    points = project(total, rows)
    if len(set(points)) != total:
        raise ValueError('Point collision')
    for order in range(1, total // 2 + 1):
        actual = comb(total, order) - len({sum(part) for part in combinations(points, order)})
        expected = sum(comb(total - 2 * degree, order - degree)
                       for degree in degrees if degree <= order)
        if actual != expected:
            raise ValueError((total, degrees, order, expected, actual))
    print(f'k={total}, degrees={degrees}, all orders through {total // 2} verified')


def check_interval(order, excess):
    total = 2 * order + excess
    coefficient = max(3, excess + 1)
    places = (2 * order + 1) // (3 * coefficient + 2)
    weights = [comb(2 * place + excess, place) for place in range(places + 1)]
    for target in range(1, weights[-1]):
        remaining = target
        degrees = []
        for place in reversed(range(places)):
            digit, remaining = divmod(remaining, weights[place])
            degrees.extend([order - place] * digit)
        if remaining or len(degrees) > coefficient * places:
            raise ValueError('Greedy budget exceeded')
        rows = relations(total, degrees)
        if sum(comb(total - 2 * row.count(1), order - row.count(1)) for row in rows) != target:
            raise ValueError('Incorrect deficit')
    print(f'k={total}, h={order}, deficits 0..{weights[-1] - 1} checked by signed supports')


def main():
    verify(7, [3])
    verify(11, [4, 5])
    verify(13, [4, 5, 6])
    verify(15, [7, 7, 7, 7, 7])
    verify(17, [7, 7, 8, 8, 8])
    verify(18, [8, 8, 8, 8, 8, 8, 8])
    for excess in (1, 2, 3, 6):
        check_interval(36, excess)


if __name__ == '__main__':
    main()
