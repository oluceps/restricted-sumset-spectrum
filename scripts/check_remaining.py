"""Recompute the short chains and check the remaining pairs by the older interval method."""

from collections import Counter
from fractions import Fraction

from check_chains import UNIT, available, capacity, cover, require


OCTET = (0, 2, 4, 7, 12, 18, 29, 66)
TWIN = (OCTET, OCTET[:-1] + (51,))
SPARSE = (OCTET, (0, 1, 2, 4))


def schedule(order):
    if order >= 17:
        peak = 13 if order <= 21 else 11
        middle, last = (48, 90) if order <= 21 else (100, 180)
        initial = (6, 8, 8, 8, 8, 12, 12, 12, 12)
        final_steps = 3
    else:
        peak = min(8, order - 1)
        middle, last = {6: (16, 29), 7: (24, 34), 8: (32, 60)}[peak]
        initial = (6, 8, 8, 10)
        final_steps = 3 if order == 8 else 4
    groups = TWIN if order >= 17 else SPARSE
    width = 4
    used = sum(map(len, groups)) + 1
    limits = []
    for degree in range(3, order + 1):
        if degree == order:
            steps, top = final_steps, last
        elif width < peak:
            steps, top = 1, initial[degree - 3]
        else:
            steps, top = 2, middle
        require(capacity(groups, width, steps, 1, UNIT) >= (top + 1) * UNIT,
                (order, degree, width, steps, top))
        require(top <= (6 if degree == 3 else 8 << (degree - 4)), (order, degree, top))
        limits.append(top)
        used += steps
        width += 2 - steps
    return used, limits


def remaining():
    pairs = []
    for order in range(7, 45):
        used, limits = schedule(order)
        if order >= 17:
            require(used == 2 * order + (5 if order <= 21 else 7), (order, used))
            continue
        require(used == 2 * order + (9 if order == 7 else 7), (order, used))
        rate = max(28, 3 * order + 6)
        for degree, top in enumerate(limits, 3):
            rank = order - degree
            require(Fraction(12 * rate + 4 * rank + 2, rank + 1) <=
                    1 + 12 * top * Fraction(99, 100), (order, degree))
        for excess in range(33, 11 * rate + 1):
            copies = (2 * order + available(excess)) // used
            factor = Fraction(1)
            if copies > 1:
                risk = Fraction(10 * (copies - 1), (2 * copies) ** 3)
                factor -= Fraction(1, 1 // risk)
            for degree, top in enumerate(limits, 3):
                rank = order - degree
                if Fraction(excess + 4 * rank + 2, rank + 1) > 1 + copies * top * factor:
                    pairs.append((order, excess))
                    break
    require(len(pairs) == 372, len(pairs))
    sizes = [2 * order + excess for order, excess in pairs]
    require((min(sizes), max(sizes)) == (47, 269), (min(sizes), max(sizes)))
    return pairs


if __name__ == '__main__':
    pairs = remaining()
    print('Remaining by order', dict(Counter(order for order, _ in pairs)), flush=True)
    methods = Counter()
    for order, excess in pairs:
        method = cover(order, excess, excess)
        require(method is not None, (order, excess))
        methods[method] += 1
    print('Older sufficient conditions', dict(methods), 'total', len(pairs))
