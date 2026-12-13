"""Recount the short bands at k=45, h=6 without weight ratio bounds."""

from collections import Counter, defaultdict
from itertools import product
from math import comb

from check_chains import FIVE, SEVEN, examples
from check_counter import require, spectrum


def words(points):
    profiles = defaultdict(Counter)
    for signs in product((-1, 0, 1), repeat=len(points)):
        width = sum(map(abs, signs))
        balance = sum(signs)
        value = sum(sign * point for sign, point in zip(signs, points))
        profiles[value][width, balance] += 1
    require(profiles[0] == {(0, 0): 1}, 'Dependence')
    table = defaultdict(dict)
    for value, row in profiles.items():
        if len(row) == 1:
            ((width, balance), count), = row.items()
            if balance == (1 if width % 2 else -2):
                table[width][count] = value
    return table


def sums(table, widths):
    result = {0: []}
    for width in widths:
        result = {old + digit: moves + [value]
                  for old, moves in result.items()
                  for digit, value in [(0, None), *table[width].items()]}
    return result


def build(core, choices):
    bound = sum(core)
    outside = [4 * bound + 1]
    for value in choices:
        direction = -1 if len(outside) % 2 else 1
        shift = bound + 1 if value is None else value
        outside.append(direction * (sum(map(abs, outside)) + shift))
    return core + outside


def pair():
    core = [1024 + point for point in SEVEN]
    choices = sums(words(core), (4, 3))
    first = build(core, choices[7])
    second = build(core, choices[6])
    step = sum(map(abs, first)) + 1
    points = first + [step * (value + sum(map(abs, second)) + 1) for value in second]
    for degree, count in enumerate(spectrum(points)):
        loss = 13 * comb(14, degree - 3) if degree >= 3 else 0
        overlap = 42 * comb(8, degree - 6) if degree >= 6 else 0
        require(count + loss - overlap == comb(20, degree), (degree, count))
    print('Two ten-point chains checked at every degree, including the cross term')


def chain():
    core = [1024 + point for point in SEVEN] + [(1024 + point) * 1024 ** 2 for point in FIVE]
    table = words(core)
    fifth = sums(table, (8, 7, 6))
    sixth = sums(table, (7, 6, 5, 4))
    require(set(range(60)) <= fifth.keys() and set(range(45)) <= sixth.keys(), 'Digit gap')
    actual = spectrum(build(core, fifth[59] + sixth[44]))
    for degree, count in enumerate(actual):
        loss = sum(digit * comb(20 - 2 * index, degree - index)
                   for index, digit in ((5, 59), (6, 44)) if degree >= index)
        require(count + loss == comb(20, degree), (degree, count))
    print('All subset sums on 20 points checked for the digits 59 and 44')
    return table


def profiles():
    seen = set()
    for points in examples():
        if len(points) > 14:
            continue
        masks = [1, 0, 0, 0, 0, 0, 0]
        for point in points:
            masks = [1] + [new | (old << point) for new, old in zip(masks[1:], masks)]
        counts = list(map(int.bit_count, masks))
        require(counts[2] == comb(len(points), 2), points)
        seen.add((len(points), *counts[3:]))
        if len(seen) == 5000:
            break
    return seen


def count(base, free, degree):
    return sum(value * comb(free, degree - index)
               for index, value in enumerate(base[:degree + 1]))


def paired_bands(table):
    compact = words([1024 + point for point in FIVE])
    for group, steps, limit in ((table, (4, 3), 10), (compact, (4, 3), 7),
                                (table, (6,), 7), (table, (7, 6), 31)):
        require(set(range(limit + 1)) <= sums(group, steps).keys(), (steps, limit))

    def capacity(profile, free, limit):
        reach = 44
        for degree, digit in ((5, 31), (4, limit + 7), (3, limit)):
            weight = count(profile, free - 2 * degree, 6 - degree)
            require(weight <= reach + 1, (degree, weight, reach))
            reach += digit * weight
        return reach

    for size in range(41, 46):
        top = comb(size, 6)
        last = 14 if size == 45 else size - 38
        for length in range(3, last + 1):
            free = size - length - 1
            limit, used = (10, 37) if length < 8 else (7, 30)
            require(used <= free, (size, length, free))
            block = list(range(length))
            for point in range((length + 1) ** 2 // 4, length, -1):
                profile = spectrum(block + [point])
                require(count(profile, free, 6) == top, (size, length, point, top))
                previous = count(spectrum(block + [point - 1]), free, 6)
                require(0 <= top - previous <= capacity(profile, free, limit),
                        (size, length, point, previous, top))
                top = previous
        if size == 45:
            fixed = spectrum(list(range(15)))
            require(top == count(fixed, 30, 6) == 3642680, top)
            bottom = top - capacity(fixed, 30, 7)
            require(bottom == 3585376, bottom)
            print('Two-chain intervals checked from', bottom, 'to', comb(size, 6))


def bands():
    blocks = profiles()
    total = 0
    for length in range(3, 8):
        block = list(range(length))
        top = count(spectrum(block), 45 - length, 6)
        lower = count(spectrum(block + [length]), 44 - length, 6)
        reach = lower
        for point in range(length + 1, (length + 1) ** 2 // 4 + 1):
            base = spectrum(block + [point])
            current = count(base, 44 - length, 6)
            losses = set()
            for size, *tail in blocks:
                free = 44 - length - size
                loss = sum((comb(size, index) - value) * count(base, free, 6 - index)
                           for index, value in enumerate(tail, 3))
                losses.add(loss)
            for loss in sorted(losses, reverse=True):
                if current - loss - 59 * 35 - 44 > reach + 1:
                    break
                reach = max(reach, current - loss)
        require(reach == top, (length, reach, top))
        total += top - lower
    print(f'All {total} targets above U(8) at k=45, h=6 covered by exact intervals')


if __name__ == '__main__':
    pair()
    paired_bands(chain())
    bands()
