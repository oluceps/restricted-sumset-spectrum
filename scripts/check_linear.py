"""Compare actual vector sums with the switching graph of LINEAR.md."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt


COLUMNS = 8
THRESHOLD = 384


def shares(count):
    quotient, extra = divmod(count, COLUMNS)
    for side in range(min(count, COLUMNS)):
        yield side, quotient + int(side < extra)


def multiply(left, right):
    return [sum(left[index] * right[power - index] for index in range(power + 1))
            for power in range(len(left))]


def accumulate(table, key, values, factor=1):
    row = table.setdefault(key, [0] * len(values))
    for index, value in enumerate(values):
        row[index] += factor * value


def correction(degree, selected, order):
    if not selected:
        return [1] + [0] * order
    if selected == 1:
        return [0] * (order + 1)
    low = degree // 2
    high = degree - low
    terms = [0] * (order + 1)
    for index in range(selected - 1):
        exponent = degree + low * index + high * (selected - 2 - index)
        if exponent <= order:
            terms[exponent] += (-1)**(selected + 1)
    inverse = [(-1)**power * comb(degree * selected + power - 1, power)
               for power in range(order + 1)]
    return multiply(terms, inverse)


def group_counts(operations):
    used = Counter()
    for degree, count in operations:
        width = 1 << ((degree - 1).bit_length() - 1)
        capacity = max(1, width - 1)
        groups = {}
        for side, remaining in shares(count):
            while remaining:
                number, slot = divmod(used[width, side], capacity)
                take = min(remaining, capacity - slot)
                groups[width, side, number] = take
                used[width, side] += take
                remaining -= take
        yield degree, groups


def count_sums(operations, order, budget, base):
    schedule = list(group_counts(operations))
    last = {group: index for index, (_, groups) in enumerate(schedule) for group in groups}
    cost = sum(count for _, count in operations) + sum(2 * group[0] - 1 for group in last)
    if cost > budget:
        raise ValueError('Not enough free points')
    empty = frozenset()
    start = multiply(base, [comb(budget, power) for power in range(order + 1)])
    states = {empty: start}
    for index, (degree, groups) in enumerate(schedule):
        active = {(taken, 0): row for taken, row in states.items()}
        for group, count in groups.items():
            updated = {}
            for (taken, selected), row in active.items():
                keep = taken if last[group] > index else taken - {group}
                accumulate(updated, (keep, selected), row)
                if group not in taken and (selected + 1) * (degree // 2) <= order:
                    chosen = keep | {group} if last[group] > index else keep
                    accumulate(updated, (chosen, selected + 1), row, count)
            active = updated
        states = {}
        for (taken, selected), row in active.items():
            if selected != 1:
                accumulate(states, taken, multiply(row, correction(degree, selected, order)))
    return states[empty][-1], cost


def row_signs(degree, slot):
    width = 1 << ((degree - 1).bit_length() - 1)
    if width == 1:
        return [1]
    if slot >= width - 1:
        raise ValueError('Group is full')
    row = [1 if ((slot + 1) & index).bit_count() % 2 == 0 else -1 for index in range(width)]
    return row + [(-1)**index for index in range(degree - 1 - width)]


def construct(operations, order):
    points = []
    groups = {}
    edges = []
    radix = 2 * order + 3
    coordinate = 1
    for degree, count in operations:
        width = 1 << ((degree - 1).bit_length() - 1)
        tag = coordinate
        coordinate *= radix
        markers = []
        for index in range(count):
            column = (width, index % COLUMNS)
            if column not in groups or groups[column][1] == max(1, width - 1):
                groups[column] = (len(points), 0)
                for _ in range(2 * width - 1):
                    points.append(coordinate)
                    coordinate *= radix
            start, slot = groups[column]
            groups[column] = (start, slot + 1)
            signs = row_signs(degree, slot)
            value = tag
            plus = 1 << len(points)
            minus = 0
            for offset, sign in enumerate(signs, start):
                value += sign * points[offset]
                if sign == 1:
                    minus |= 1 << offset
                else:
                    plus |= 1 << offset
            for old_start, old_plus, old_minus in markers:
                if start != old_start:
                    edges.append((plus | old_minus, minus | old_plus))
            markers.append((start, plus, minus))
            points.append(value)
    return points, edges


def verify(operations, order):
    points, edges = construct(operations, order)
    if len(set(points)) != len(points):
        raise ValueError('Duplicate point')
    values = {}
    for subset in combinations(range(len(points)), order):
        mask = sum(1 << index for index in subset)
        values[mask] = sum(points[index] for index in subset)
    parent = dict.fromkeys(values)

    def root(mask):
        while parent[mask] is not None:
            mask = parent[mask]
        return mask

    edge_count = 0
    for first, second in edges:
        support = first | second
        expected = comb(len(points) - support.bit_count(), order - first.bit_count())
        actual = 0
        for mask, value in values.items():
            if mask & support != first:
                continue
            other = mask ^ support
            if value != values[other]:
                raise ValueError('Switch changes the sum')
            source = root(mask)
            dest = root(other)
            if source != dest:
                parent[source] = dest
            actual += 1
        if actual != expected:
            raise ValueError('Wrong edge multiplicity')
        edge_count += actual
    components = {root(mask) for mask in values}
    if len(components) != len(set(values.values())):
        raise ValueError('Equal sums not connected by switches')
    computed, cost = count_sums(operations, order, len(points), [1] + [0] * order)
    if computed != len(components) or cost != len(points):
        raise ValueError('Incorrect coefficient or budget')
    print(f'{operations}, h={order}, q={len(points)}, subsets={len(values)}, '
          f'edges={edge_count}, losses={len(values) - len(components)}')


def verify_budget():
    efficiency = Fraction(17, 20)
    for count in (2, 3):
        for extra in range(4):
            start = 0 if not extra else 1 + (extra - 1) * efficiency
            if start < count and (count + 2 * extra) ** 2 > 16 * (start + efficiency * comb(count, 2)):
                raise ValueError('Small-label estimate')
    root = Fraction('18.1')
    incident = Fraction(12 * 327, 325 ** 2) + Fraction('1.9') * Fraction(326, 325) * root / 325
    if root ** 2 < 327 or incident >= Fraction('0.144') or 1 - incident < efficiency:
        raise ValueError('Incidence estimate')
    factor = Fraction('1.65')
    ratio = THRESHOLD + 3
    budget = (6 * THRESHOLD - Fraction('10.5')) / 7
    if Fraction(16, 7) * (1 / efficiency + Fraction(1, ratio)) > factor ** 2:
        raise ValueError('Accepted prefix estimate')
    average = Fraction('3.1')
    excess = sum(width * (3 + Fraction(1, width - 1) - average) for width in (2, 4, 8))
    if excess >= average or ratio > Fraction('1.19') * budget:
        raise ValueError('Full-group estimate')
    square, fourth, scale = map(Fraction, ('19.673', '4.436', '1.285'))
    if square ** 2 < ratio or fourth ** 4 < ratio or scale ** 2 < factor:
        raise ValueError('Incorrect root bounds')
    required = 32 + average * (2 * factor * square + Fraction(16, 3) * scale * fourth)
    if not required < Fraction('327.5') < Fraction('327.6') < budget:
        raise ValueError('Insufficient total budget')
    print(f'Rational budget bounds per order: {required} < {budget}')


def verify_linear_range(order):
    total = THRESHOLD * order
    length = (total - 2 * order + 18) // 7
    budget = total - length - 1
    moving = 2 * length - 2
    block = [degree * (length - degree) + 1 for degree in range(order + 1)]
    base = [1] + [block[degree] + block[degree - 1]
                  - max(0, degree * (length + 1 - degree) - moving)
                  for degree in range(1, order + 1)]
    initial, _ = count_sums([], order, budget, base)
    jump = sum(comb(budget, order - degree) for degree in range(2, order + 1))
    target = initial - jump + 1
    current = initial
    operations = []
    cost = 0
    for degree in range(2, order + 1):
        free = [comb(budget - 2 * degree, power) for power in range(order + 1)]
        weight = multiply(base, free)[order - degree]
        while current - target >= weight:
            initial_count = (1 + isqrt(1 + 8 * ((current - target) // weight))) // 2
            count = initial_count
            while True:
                trial = operations + [(degree, count)]
                measured, used = count_sums(trial, order, budget, base)
                _, groups = list(group_counts(trial))[-1]
                pairs = comb(count, 2) - sum(comb(size, 2) for size in groups.values())
                if not 17 * pairs * weight <= 20 * (current - measured) <= 20 * pairs * weight:
                    raise ValueError('Bad edge estimate')
                if measured < target:
                    if count == initial_count:
                        raise ValueError('Overshoot at initial count')
                    break
                after, cost = measured, used
                count += 1
            operations.append((degree, count - 1))
            if not 0 <= after - target < (count - 1) * weight:
                raise ValueError('Large remainder')
            current = after
    if current != target:
        raise ValueError('Remaining loss')
    print(f'h={order}, q={budget}, operations={len(operations)}, cost={cost}, remaining loss=0')


def main():
    verify_budget()
    verify([(2, 6)], 6)
    verify([(2, 3), (2, 4)], 5)
    verify([(2, 9)], 5)
    verify([(3, 4)], 6)
    verify([(2, 2), (3, 3)], 6)
    verify([(5, 2), (6, 2)], 7)
    verify([(5, 3), (6, 3)], 7)
    verify([(5, 2), (6, 2), (7, 2)], 8)
    for order in (4, 7, 10, 16):
        verify_linear_range(order)


if __name__ == '__main__':
    main()
