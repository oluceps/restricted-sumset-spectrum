"""Integer certificates for simultaneous chains of signed differences."""

from collections import defaultdict
from functools import cache
from math import comb, isqrt
from pathlib import Path
from random import Random

from check_counter import require, signed_profiles


SEVEN = (0, 1, 2, 4, 7, 13, 24)
SIX = SEVEN[:6]
FIVE = SEVEN[:5]
UNIT = 10000


def upper(num, den):
    return -(-num // den)


@cache
def patterns(group):
    profiles = signed_profiles(group)
    require(profiles[0, 0] == {0: 1}, group)
    return {(width, balance, count)
            for (balance, _), sizes in profiles.items() if len(sizes) == 1
            for width, count in sizes.items()}


@cache
def options(groups):
    states = {(0, 0): {1}}
    for group in groups:
        updated = defaultdict(set)
        for size, delta, count in patterns(group):
            for (width, balance), values in states.items():
                updated[width + size, balance + delta].update(count * value for value in values)
        states = updated
    return [sorted({0} | states[width, 1 if width % 2 else -2])
            for width in range(1 + sum(map(len, groups)))]


@cache
def capacity(groups, width, count, copies, factor):
    choices = options(groups)
    room = UNIT
    if copies == 1:
        bits = 1
        for index in range(width, width - count, -1):
            result = 0
            for digit in choices[index]:
                if digit > 250000:
                    break
                result |= bits << digit
            bits = result
        return UNIT * ((bits ^ (bits + 1)).bit_length() - 1)
    for index in range(width - count + 1, width + 1):
        for repeat in range(copies):
            last = 0
            for digit in choices[index]:
                if UNIT * (digit - last) > room:
                    break
                last = digit
            room += last * factor
            if last == choices[index][-1]:
                room += last * factor * (copies - repeat - 1)
                break
    return room


def ratio(left, high, spare):
    return 4 * UNIT + upper((high - 2) * UNIT, left + 1) + upper(left * UNIT, left + spare + 1)


def probability(left, spare):
    if left == 0:
        return 0
    total = 2 * left + spare
    if spare * spare < total:
        return upper(UNIT * (spare + 2), 4 * (spare + 1))
    return upper(UNIT * left * (left + spare), total * (total - 1))


def targets(order, high, spare, start, multiplier):
    bounds = [ratio(left, high, spare) for left in range(order - start, -1, -1)]
    bounds[0] = upper(bounds[0] * multiplier, UNIT)
    rate = probability(order - start, spare)
    overlap = 0
    for value in reversed(bounds[:max(0, order - 2 * start + 1)]):
        overlap = upper((overlap + value) * rate, UNIT)
    for _ in range(start - 1):
        overlap = upper(overlap * rate, UNIT)
    factor = isqrt(max(0, UNIT ** 2 - 2 * UNIT * overlap)) // 100 * 100
    return bounds, factor


def cost(order, start, bounds, groups, copies, factor, budget):
    size = sum(map(len, groups))
    width = 2 * start - 2
    for degree, target in enumerate(bounds, start):
        best = 0
        scale = factor if degree + start <= order else UNIT
        for first in range(min(width, size), 0, -1):
            if first + 1 <= best:
                break
            for count in range(1, min(first, 8) + 1):
                end = first + 2 - count
                if end <= best:
                    break
                if capacity(groups, first, count, copies, scale) >= target:
                    best = end
                    break
        if best == 0 or copies * (size + 2 * degree + 1 - best) > budget:
            return None
        width = best
    return copies * (size + 2 * order + 1 - width)


def chains(order, high, spare, start=3, multiplier=UNIT):
    budget = 2 * order + spare
    bounds, factor = targets(order, high, spare, start, multiplier)
    least = max(1, upper(bounds[0] - UNIT, (12 if start == 3 else 100) * UNIT))
    for copies in range(least, budget // (2 * order) + 1):
        if copies > 1 and not factor:
            break
        extras = range(1, min(6, (order + 5) // 3) + 1)
        if order >= 100:
            extras = (4, 6, 8) if copies == 1 else (4, 6)
        for extra in extras:
            groups = (SEVEN,) + (FIVE,) * extra
            if start == 3:
                groups += (SIX,)
            used = cost(order, start, bounds, groups, copies, factor, budget)
            if used is not None:
                return extra, copies, used
    return None


def available(excess):
    return excess - max(11, (excess + 25) // 7)


def descriptor(points):
    size = len(points)
    require(size == len(set(points)), points)
    masks = [1] + [0] * (size // 2)
    for point in points:
        for degree in range(len(masks) - 1, 0, -1):
            masks[degree] |= masks[degree - 1] << point
    counts = list(map(int.bit_count, masks))
    require(counts[2] == comb(size, 2), points)
    losses = []
    for degree in range(3, len(counts)):
        total = comb(size, degree) - counts[degree]
        losses.append(total - sum(value * comb(size - 2 * index, degree - index)
                                  for index, value in enumerate(losses, 3)))
    return tuple(losses)


def examples():
    data = Path(__file__).resolve().parents[1] / 'data' / 'fourth_deficits.txt'
    for line in data.read_text().splitlines():
        if not line.startswith('#') and len(line.split()) <= 25:
            yield tuple(map(int, line.split()[2:]))
    rng = Random(85)
    for trial in range(24000):
        limit = rng.choice((80, 120, 160, 200, 300, 400, 500, 600, 800, 1200, 1600, 2200, 3500))
        points = [0]
        pairs = set()
        for _ in range(240):
            value = rng.randint(1, limit)
            if value in points or any(value + old in pairs for old in points):
                continue
            pairs.update(value + old for old in points)
            points.append(value)
            if len(points) >= 10:
                yield tuple(points)
            if len(points) >= (23 if trial < 1500 else 15):
                break


@cache
def library():
    best = {}
    for points in examples():
        size = len(points)
        word = descriptor(points)
        first, second = word[:2]
        key = (size, first, second if size <= 15 or not first else None)
        if key not in best or tuple(map(abs, word[1:])) < tuple(map(abs, best[key][1:])):
            best[key] = word
    return sorted((size, word) for (size, _, _), word in best.items())


def limits(order, high, spare):
    result = []
    for degree in range(3, 16):
        left = order - degree
        if left <= 0:
            result.append((0, 0))
        else:
            result.append((UNIT ** 2 // ratio(left - 1, high, spare), probability(left, spare)))
    return result


def evaluate(word, rates):
    require(len(word) <= len(rates), (word, rates))
    low = high = 0
    for value, (small, large) in reversed(list(zip(word, rates))):
        low = value * UNIT + low * (small if low >= 0 else large) // UNIT
        high = value * UNIT + upper(high * (large if high >= 0 else small), UNIT)
    return low, high


def intervals(order, high, spare, size, degree, scale):
    rates = limits(order, high, spare)
    groups = defaultdict(list)
    for length, word in library():
        if length > size:
            continue
        if degree == 4 and word[0] > upper(ratio(order - 3, high, spare), UNIT):
            continue
        shift = word[0] if degree == 4 else 0
        low, up = evaluate(word[degree - 3:], rates[degree - 3:])
        loss = evaluate((0, 0, 0) + word, rates[degree - 3:])[1]
        end = low + scale * (UNIT - loss) // UNIT
        groups[shift].append((up, end))
    return groups


def extend(pairs):
    reach = 0
    for begin, end in sorted(pairs):
        if begin > reach:
            break
        reach = max(reach, end)
    return reach


def prefix(order, high, spare, sizes, scale):
    spare -= sum(sizes)
    require(spare >= 0, spare)
    degree = 4
    for size in sizes:
        spare += size
        groups = intervals(order, high, spare, size, degree, scale)
        scale = max(scale, extend(groups[0]))
        if degree == 4:
            step = ratio(order - 4, high, spare)
            if scale < step:
                continue
            degree = 3
            scale = scale * UNIT // step
            shift = 1
            while shift in groups:
                span = extend(groups[shift])
                if not span:
                    break
                scale = max(scale, shift * UNIT + span * UNIT // step)
                if span < step:
                    break
                shift += 1
    return degree == 3 and scale >= ratio(order - 3, high, spare)


def cover(order, low, high):
    spare = available(low)
    if chains(order, high, spare):
        return 'direct'
    if order > 80:
        return None
    if order <= 8 and low >= 140:
        plans = [(23,) * 4, (18, 18), (16, 16), (15, 15)]
    elif order <= 8 and low >= 72:
        plans = [(15, 15), (14, 14), (13, 13), (15,)]
    else:
        plans = [(14,), (15,), (13, 13)]
    for sizes in plans:
        free = spare - sum(sizes)
        if free < 0:
            continue
        for scale in (25000, 21000, 18000, 16000, 14000, 12000, 10200, 10000):
            if chains(order, high, free, 5, scale):
                if prefix(order, high, spare, sizes, scale):
                    return f'prefix{len(sizes)}'
                break
    return None


def verify(first=6, last=639, *, include_central=False):
    counts = defaultdict(int)
    failures = []
    intervals_checked = 0
    for order in range(first, last + 1):
        low = 33 if include_central else max(33, order + 1)
        while low < 382 * order:
            high = min(382 * order - 1, low + low // 4)
            while True:
                method = cover(order, low, high)
                if method or high == low:
                    break
                high = (low + high) // 2
            if not method:
                failures.append((order, low))
                print('Uncovered', order, low, flush=True)
            counts[method] += high - low + 1
            intervals_checked += 1
            low = high + 1
        if order <= 10 or order % 50 == 0:
            print('Through order', order, dict(counts), flush=True)
    require(not failures, failures[:20])
    require(sum(counts.values()) == sum(382 * order - (33 if include_central else max(order + 1, 33))
                                        for order in range(first, last + 1)), counts)
    print('Verified', sum(counts.values()), 'pairs in', intervals_checked, 'intervals', dict(counts))


if __name__ == '__main__':
    verify()
