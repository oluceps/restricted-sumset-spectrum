"""Check the reusable signed differences and the budgets in COUNTER.md."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import ceil, comb


SEVEN = (0, 2, 15, 22, 28, 32, 49)
TABLE = ((57, 37, 3, 23, 19), (-32, -15, 19, 41, 45))
ZERO = (0, 0, 0)
PAIR = (-1, 0, 1)
NEGATIVE = (-1, 0, 0)
THREE = (-1, -1, -1)


def require(condition, context):
    if not condition:
        raise ValueError(context)


def signed_profiles(points):
    profiles = defaultdict(Counter)
    for signs in product((-1, 0, 1), repeat=len(points)):
        value = sum(sign * point for sign, point in zip(signs, points))
        profiles[sum(signs), value][sum(map(abs, signs))] += 1
    return profiles


def check_table():
    profiles = signed_profiles(SEVEN)
    require(profiles[0, 0] == {0: 1}, 'Seven-point dependence')
    for row, values in enumerate(TABLE):
        for digit, value in enumerate(values, 1):
            require(profiles[2 * row, value] == {4: digit}, (row, value))
    print('Verified all 2187 signed choices on the seven points')


def core(bits, small):
    radix = max(512, 16 << bits)
    groups = []
    for index in range(2 * bits):
        start = radix ** (1 + 2 * index)
        step = start * radix
        groups.append((start, start + step, start + 2 * step + (1 << (index // 2))))
    tail = radix ** (4 * bits + 1)
    points = [point for group in groups for point in group]
    if small:
        points.extend(tail * (radix + value) for value in SEVEN)
    return radix, groups, tail, points


def capacity(bits, small, width):
    if small and width <= 13:
        return 5
    return 1 << (width // 4 - int(width % 4 == 1))


def displacement(data, small, width, digit):
    radix, groups, tail, _ = data
    if small and width <= 13:
        odd = width % 2
        value = tail * (2 * odd * radix + TABLE[odd][digit - 1]) * (-1 if odd else 1)
        active = 0
        padding = [PAIR] * ((width - 4) // 2) + [NEGATIVE] * odd
    else:
        active = 2 * (width // 4 - int(width % 4 == 1))
        value = digit - 1 + sum(group[1] - group[0] for group in groups[:active])
        padding = ([], [THREE, PAIR], [PAIR], [THREE])[width % 4]
    require(active + len(padding) <= len(groups), (width, digit, 'padding'))
    for signs, group in zip(padding, groups[active:]):
        value += sum(sign * point for sign, point in zip(signs, group))
    return value


def unpack(value, radix, count):
    result = []
    for _ in range(count):
        value, remainder = divmod(value + radix // 2, radix)
        result.append(remainder - radix // 2)
    require(value == 0, 'Overflow in signed expansion')
    return result


def check_words(bits, small, first):
    data = core(bits, small)
    radix, groups, _, _ = data
    seven = signed_profiles(SEVEN)
    triples = defaultdict(Counter)
    for signs in product((-1, 0, 1), repeat=3):
        triples[sum(signs), signs[1] + 2 * signs[2]][signs[2], sum(map(abs, signs))] += 1
    checked = 0
    for width in range(first, 4 * bits + 1):
        for digit in range(1, capacity(bits, small, width) + 1):
            value = displacement(data, small, width, digit)
            coords = unpack(value, radix, 2 * len(groups) + 3)
            states = Counter({(0, size, coords[-1]): count
                              for size, count in seven[coords[-1], coords[-2]].items()})
            for index in range(len(groups)):
                count, step = coords[2 * index + 1:2 * index + 3]
                updated = Counter()
                for (total, size, balance), ways in states.items():
                    for (last, support), mult in triples[count, step].items():
                        updated[total + (last << (index // 2)), size + support,
                                balance + count] += ways * mult
                states = updated
            actual = {(size, balance): ways for (total, size, balance), ways in states.items()
                      if total == coords[0]}
            require(actual == {(width, -3 * (width % 2)): digit}, (width, digit, actual))
            checked += 1
    print(f'bits={bits}, seven={small}, {checked} encoded differences independently counted')


def external(bits, small, first, digits):
    data = core(bits, small)
    points = data[-1].copy()
    size = len(points)
    norm = sum(map(abs, points))
    points.append(4 * norm + 2)
    for degree, digit in enumerate(digits, first):
        count = len(points) - size
        if 2 * degree - count - 1 > 4 * bits:
            points.append(-sum(map(abs, points)) - 1)
            count += 1
        width = 2 * degree - count - 1
        require(0 <= digit <= capacity(bits, small, width), (degree, width, digit))
        balance = sum(1 if point > 0 else -1 for point in points[size:])
        require(balance == 2 - count % 2, (degree, balance))
        offset = displacement(data, small, width, digit) if digit else norm + 1
        new = sum(map(abs, points[size:])) + offset
        require(new > 2 * norm, (degree, new))
        points.append(new if count % 2 else -new)
    require(len(points) == len(set(points)), 'Point collision')
    return points


def spectrum(points):
    sums = [{0}]
    for point in points:
        sums.append(set())
        for degree in range(len(sums) - 1, 0, -1):
            sums[degree].update(value + point for value in sums[degree - 1])
    return list(map(len, sums))


def choose(size, degree):
    return comb(size, degree) if 0 <= degree <= size else 0


def check_direct():
    examples = [(1, False, 3, digits) for digits in product(range(3), repeat=3)]
    examples += [(2, False, 4, digits) for digits in [(2, 1, 4), (1, 2, 3), (0, 2, 1)]]
    examples += [(1, True, 3, [digit]) for digit in range(1, 6)]
    for bits, small, first, digits in examples:
        points = external(bits, small, first, digits)
        size = len(points)
        actual = spectrum(points)
        for order, count in enumerate(actual):
            loss = sum(digit * choose(size - 2 * degree, order - degree)
                       for degree, digit in enumerate(digits, first))
            require(count == comb(size, order) - loss, (digits, order, count))
    print(f'{len(examples)} integer sets checked by all subset sums, all orders')


def check_budget():
    bounds = []
    for depth in range(3, 10):
        ratio = max(1, Fraction(6 * (2 ** (depth - 1) - 5), 7))
        factor = Fraction(3, 2) if depth <= 7 else Fraction(11, 10)
        cost = factor * (5 / Fraction(ratio) + Fraction(26, 25))
        bounds.append(ceil(cost * ((2 * depth + 1) * (2 * depth + 2) - 6)))
    require(max(bounds) <= 453, bounds)
    for loss, factor in [(Fraction(43, 100), Fraction(3, 2)), (Fraction(6, 100), Fraction(11, 10))]:
        require(factor * (1 - factor * loss / 2) > 1, (loss, factor))
    require(Fraction(1, 6) + Fraction(453, 640) < Fraction(9, 10), bounds)
    print('Early block budgets', bounds)


def check_band(order, excess, length):
    total = 2 * order + excess
    small = excess <= order
    bits = (excess + 1).bit_length()
    depth = ((30 * order + 7 * excess - 1) // (6 * order)).bit_length()
    first = 3 if small else 2 * depth + 2
    base = length + 1
    profile = spectrum(list(range(length)) + [2 * length - 2])
    weights = [sum(count * choose(total - base - 2 * degree, order - degree - index)
                   for index, count in enumerate(profile)) for degree in range(order + 1)]
    deficit = sum(choose(total - base, order - degree) for degree in range(2, length)) - 1
    target = weights[0] - deficit
    for degree in range(2, first):
        while deficit >= weights[degree]:
            require(weights[degree] > 0 and base + 2 * degree <= excess, (base, degree))
            deficit -= weights[degree]
            weights = [old - loss for old, loss in zip(weights, weights[degree:] + [0] * degree)]
            base += 2 * degree
    digits = []
    before = deficit
    for degree in range(first, order + 1):
        width = min(4 * bits, degree + first - 2)
        limit = capacity(bits, small, width)
        require(weights[degree - 1] <= (limit + 1) * weights[degree], (degree, limit))
        digit, deficit = divmod(deficit, weights[degree])
        digits.append(digit)
    points = external(bits, small, first, digits)
    require(len(points) == 2 * order + 2 * bits + 7 * small, len(points))
    require(len(points) + base <= total and deficit == 0, (base, deficit))
    require(before == sum(digit * weights[degree] for degree, digit in enumerate(digits, first)),
            'Incorrect reduction')
    require(weights[0] - before == target, 'Target mismatch')
    print(f'k={total}, h={order}, m={length}, base={base}, external part={len(points)}, '
          f'max digit={max(digits)}, all weight comparisons passed')


def main():
    check_table()
    check_words(6, True, 4)
    check_words(7, False, 14)
    check_direct()
    check_budget()
    for order, excess, length in [(33, 33, 7), (63, 63, 11), (100, 100, 3),
                                  (1000, 33, 5), (640, 641, 3), (640, 244479, 3)]:
        check_band(order, excess, length)


if __name__ == '__main__':
    main()
