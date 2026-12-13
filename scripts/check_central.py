"""Construct integer witnesses for CENTRAL.md and check their restricted sums."""

from argparse import ArgumentParser
from functools import cache
from itertools import combinations, product
from math import comb
from random import Random


MAX_EXCESS = 32
WIDE_START = 23
INDUCTION_POWER = 9
OPENINGS = ((4, 7, -7), (3, 6, -7), (3, 5, -6),
            *((3, 4, left) for left in range(-5, 0)))
EXTRA_OPENINGS = ((4, 7, -8), (3, 6, -6), (3, 5, -5))


def choose(size, count):
    return comb(size, count) if 0 <= count <= size else 0


def cap(total, order, length):
    return sum((degree * (length - degree) + 1) * choose(total - length, order - degree)
               for degree in range(min(length, order) + 1))


def long_limit(length):
    if length == 7:
        return 32
    return 7 * length - 19 if length >= 6 else 3 * length - 9


def long_start(excess):
    return max(6, (excess + 25) // 7)


def batch_sizes(excess, length):
    cutoff = (3 * excess + length - 1) // length
    return [1 + (3 * excess - 1) // (length * (power + 1)) for power in range(1, cutoff + 1)]


def batch_condition(excess, order, length):
    if length < 80 or excess < 4 * length:
        return False
    counts = batch_sizes(excess, length)
    lead = 2 + sum(counts) - len(counts)
    return 2 * (lead + 2) <= length and order >= len(counts) + lead + 2


def batch_start(excess, order):
    low, high = 80, long_start(excess)
    while low < high:
        middle = (low + high) // 2
        if batch_condition(excess, order, middle):
            high = middle
        else:
            low = middle + 1
    return high


def insert_extreme(points, right, degree, decrease):
    oriented = points if right else [-point for point in reversed(points)]
    value = sum(oriented[-degree:]) - sum(oriented[:degree - 1]) + 1 - decrease
    if value <= oriented[-1]:
        raise ValueError('New point is not outside the set')
    if right:
        points.append(value)
    else:
        points.insert(0, -value)


def alternating(total, order, length):
    extended = order >= 3 and total - 2 * order > 3 * length - 9
    for size in range(length + 1, total + 1):
        pairs, side = divmod(size - length - 1, 2)
        power = order - pairs - 2
        if extended and power == 0:
            break
        narrower = extended and side and power >= 3
        weights = []
        for offset in range(2, length + side):
            depth = (offset - 1 - side) * (length - offset) + side - narrower
            weight = choose(total - size, order - pairs - offset)
            if depth:
                weights.append((depth, weight))
        yield (not side, size // 2, weights)


def depth_loss(weights, decrease):
    top = max(depth for depth, _ in weights)
    return sum(max(0, decrease + depth - top) * weight for depth, weight in weights)


def fit_loss(weights, deficit):
    low, high = 0, max(depth for depth, _ in weights)
    while low < high:
        middle = (low + high + 1) // 2
        if depth_loss(weights, middle) <= deficit:
            low = middle
        else:
            high = middle - 1
    return low, deficit - depth_loss(weights, low)


def long_witness(total, order, length, deficit):
    points = list(range(length))
    for right, degree, weights in alternating(total, order, length):
        if not any(value for _, value in weights) and len(points) + 1 >= 2 * order:
            decrease = min(1, deficit)
            insert_extreme(points, right, order, decrease)
            deficit -= decrease
            continue
        decrease, deficit = fit_loss(weights, deficit)
        insert_extreme(points, right, degree, decrease)
    if len(points) < total:
        finish_extra(points, total, order, deficit, tail_gains(order, length, 3, total - 2 * order))
    elif deficit:
        raise ValueError('Incomplete alternating construction')
    return points


def batch_schedule(excess, order, length):
    counts = batch_sizes(excess, length)
    first = order - len(counts) - 2
    lead = 2 + sum(counts) - len(counts)
    yield True, 2
    for upper in range(1, first):
        yield True, upper + 1
        if upper <= first - lead:
            yield False, None
    for upper, count in enumerate(reversed(counts), first):
        for _ in range(count):
            yield False, upper + 2
        yield True, upper + 1 if upper == first else None
    yield False, order
    yield False, order


def batch_stages(total, order, length):
    schedule = list(batch_schedule(total - 2 * order, order, length))
    if len(schedule) != 2 * order - 4:
        raise ValueError('Wrong number of outer points')
    stages = sorted((first, size) for size, (_, first) in enumerate(schedule, length + 1)
                    if first is not None)
    return schedule, stages


def batch_weights(total, order, first, size):
    width = size - 2 * first + 1
    weights = [((width + 1) ** 2 // 4, 0)]
    for offset in range(min(width, order - first + 1)):
        weights.append(((offset + 1) * (width - offset), comb(total - size, order - first - offset)))
    return weights


def batch_witness(total, order, length, deficit):
    schedule, stages = batch_stages(total, order, length)
    decreases = {}
    for first, size in stages:
        weights = batch_weights(total, order, first, size)
        decreases[size], deficit = fit_loss(weights, deficit)
    points = list(range(length))
    for size, (right, _) in enumerate(schedule, length + 1):
        insert_extreme(points, right, size // 2, decreases.get(size, 0))
    if deficit > total - len(points):
        raise ValueError('Incomplete batch construction')
    while len(points) < total:
        decrease = min(1, deficit)
        insert_extreme(points, True, order, decrease)
        deficit -= decrease
    return points


def weight(excess, power):
    return choose(2 * power + excess, power)


@cache
def local_moves(core, candidates):
    sums = [{sum(part) for part in combinations(core, degree)} for degree in range(4)]
    result = []
    for value in candidates:
        pairs, triples = (len(sums[degree] & {value + old for old in sums[degree - 1]})
                          for degree in (2, 3))
        result.append((pairs, triples + (6 - len(core)) * pairs, value))
    return result


@cache
def pair_moves(opening, even_only=False):
    fourth, fifth, left = opening
    core = (0, 1, 2, fourth, fifth)
    evens = local_moves(core, range(-fifth - 2, 0))
    odds = [(0, 0, None)] if even_only else local_moves(
        (left,) + core, range(fifth + 1, fourth + fifth - left + 4))
    return [(rows + more, height + extra, low, high)
            for (rows, height, low), (more, extra, high) in product(evens, odds)]


def paired_loss(excess, power, rows, height):
    current = weight(excess, power)
    return rows * (weight(excess, power + 1) - 3 * current) + height * current


def add_pair(points, low, high, width=5):
    outside = (len(points) - width) // 2
    points.insert(0, low + sum(points[:outside]) - sum(points[-outside:]))
    if high is not None:
        points.append(high + sum(points[-outside:]) - sum(points[:outside]))


def tail_gains(order, length, fourth, excess):
    if length >= 6:
        count = min(order, 6) if length == 7 and excess >= 31 else 3
        return [length - 2] + [length - 1] * (count - 1)
    count = min(6 if excess >= 20 else 5, order)
    return [2 if fourth == 4 and index < 2 else 3 for index in range(count)]


def tail_room(excess, slots, gains):
    room = 1
    for repeats in range(slots + 1):
        start = repeats * (excess + 2)
        if start > room:
            break
        remaining = slots - repeats
        first = gains[:remaining]
        room = start + remaining - len(first) + sum(first) + 1
    return room


def small_distances(points, limit):
    def rows(values):
        result = [1]
        mask = (1 << (limit + 1)) - 1
        for value in values:
            if value <= limit:
                result.append(0)
                for index in range(len(result) - 1, 0, -1):
                    result[index] |= (result[index - 1] << value) & mask
        return result

    remove = rows(-point for point in points if point <= 0)
    add = rows(point for point in points if point > 0)
    result = 0
    for removed, added in zip(remove, add):
        while removed:
            bit = removed & -removed
            result |= added << (bit.bit_length() - 1)
            removed -= bit
    return result


def small_moves(points, order, size):
    middle = points[order - 2:order - 2 + size]
    top = middle[-1]
    distances = small_distances(points, top - 1)
    moves = {0: 0, 1: 1}
    for shift in range(1, min(size, top + 1)):
        loss = sum((distances >> (value - shift)) & 1 for value in middle if value >= shift)
        moves[loss] = top + 1 - shift
    return moves


def finish_extra(points, total, order, deficit, gains):
    excess = total - 2 * order
    unit = excess + 2
    repeats, rest = divmod(deficit, unit)
    slots = total - len(points) - repeats
    gains = gains[:slots]
    if slots < 0 or rest > sum(gains) + slots - len(gains):
        raise ValueError('Outside final extension interval')
    units = max(0, rest - sum(gains))
    rest -= units
    steps = []
    for index in reversed(range(len(gains))):
        options = small_moves(points, order, len(points) - 2 * order + 3 + index)
        loss = max(value for value in options if value <= rest)
        if rest > loss + sum(gains[:index]):
            raise ValueError('Missing small loss')
        steps.append(options[loss])
        rest -= loss
    for decrease in reversed(steps):
        insert_extreme(points, True, order, decrease)
    for _ in range(units):
        insert_extreme(points, True, order, 1)
    for _ in range(repeats):
        insert_extreme(points, True, order - 1, 1)
    while len(points) < total:
        insert_extreme(points, True, order, 0)
    if rest or len(points) != total:
        raise ValueError('Incomplete final extension')


def short_witness(total, order, length, deficit):
    excess = total - 2 * order
    if length == 3:
        points = [0, 1, 2, 4, 7][:total]
    elif length == 4:
        first, deficit = divmod(deficit, weight(excess, order - 2))
        points = [0, 1, 2, 3, 6 - first]
    else:
        points = list(range(5))
    if total >= 6:
        fourth, fifth = points[-2:]
        if length == 5:
            current = weight(excess, order - 3)
            higher = weight(excess, order - 2)
            choices = (0, current, higher, 2 * higher - current, 3 * higher - 2 * current)
            loss, left = max((loss, offset - 5) for offset, loss in enumerate(choices) if loss <= deficit)
            deficit -= loss
        else:
            left = -7 if length == 3 else -fifth - 1
            if excess >= 20 and order in (5, 6) and deficit >= weight(excess, order - 3):
                left = -8 if length == 3 else -fifth
                deficit -= weight(excess, order - 3)
            if total == 6 and deficit:
                left = -8 if length == 3 else -fifth
                deficit -= 1
        points.insert(0, left)
        if total >= 7 and order >= 3:
            current = weight(excess, order - 3)
            count = min(3 if left == -8 else 2, deficit // current)
            insert_extreme(points, True, 3, 4 if count == 3 else count)
            deficit -= count * current
        for degree in range(4, order + 1):
            options = pair_moves((fourth, fifth, left), total == 2 * degree)
            losses = ((paired_loss(excess, order - degree, rows, height), low, high)
                      for rows, height, low, high in options)
            loss, low, high = max(move for move in losses if move[0] <= deficit)
            add_pair(points, low, high)
            deficit -= loss
        if order >= 4 and excess:
            finish_extra(points, total, order, deficit, tail_gains(order, length, fourth, excess))
            deficit = 0
    while len(points) < total:
        decrease = min(1, deficit)
        insert_extreme(points, True, order, decrease)
        deficit -= decrease
    if deficit:
        raise ValueError('Incomplete paired construction')
    return points


def witness(total, order, target, length=0):
    if not 0 <= order <= total or not 0 <= length <= total:
        raise ValueError('Invalid order or block length')
    order = min(order, total - order)
    if not order * (total - order) + 1 <= target <= cap(total, order, length):
        raise ValueError('Target outside the prescribed block bounds')
    if order <= 1 or target == order * (total - order) + 1:
        return list(range(total))
    length = max(3, length)
    high = total
    while length + 1 < high:
        middle = (length + high) // 2
        if cap(total, order, middle) >= target:
            length = middle
        else:
            high = middle
    deficit = cap(total, order, length) - target
    if total - 2 * order > max(MAX_EXCESS, long_limit(length)):
        if batch_condition(total - 2 * order, order, length):
            return batch_witness(total, order, length, deficit)
        raise ValueError('Outside the proved central range')
    if total - 2 * order >= WIDE_START and order >= 4 and length <= 6:
        return wide_witness(total, order, length, deficit)
    if length >= 6:
        return long_witness(total, order, length, deficit)
    return short_witness(total, order, length, deficit)


def count_sums(points, order):
    masks = [1] + [0] * order
    for index, value in enumerate(points):
        for degree in range(min(index + 1, order), 0, -1):
            masks[degree] |= masks[degree - 1] << (value - points[0])
    return masks[order].bit_count()


def seven_sets(length, stable):
    if length == 6:
        for left in range(-7, -1):
            yield (left, 0, 1, 2, 3, 4, 5)
        if not stable:
            for last in range(5, 14):
                yield (-1, 0, 1, 2, 3, 4, last)
        return
    for fourth, fifth, left in OPENINGS:
        if length == (3 if fourth == 4 else 5 if fifth == 4 else 4):
            for shift in (1, 2, 3):
                yield (left, 0, 1, 2, fourth, fifth, fourth + fifth - left + shift)


def wide_gains(order, core):
    if core[5] == 4:
        return [3] + [4] * (min(order, 6) - 1)
    return tail_gains(order, 4, core[4], WIDE_START)


@cache
def local_coefficients(core, right):
    size = len(core) + 1
    sums = [{sum(part) for part in combinations(core, degree)} for degree in range(5)]
    bound = sum(map(abs, core)) + 1
    candidates = range(core[-1] + 1, bound + 1) if right else range(-bound, core[0])
    result = {}
    for point in candidates:
        coeffs = []
        for degree in (2, 3, 4):
            loss = len(sums[degree] & {point + value for value in sums[degree - 1]})
            coeffs.append(loss - sum(value * comb(size - 2 * index, degree - index)
                                     for index, value in enumerate(coeffs, 2)))
        result[point] = tuple(coeffs)
    return result


@cache
def wide_pairs(core, left):
    size = sum(map(abs, core))
    lows = {coeffs: point for point, coeffs in local_coefficients(core, False).items()
            if -point - left > size}
    highs = {coeffs: point for point, coeffs in local_coefficients((left,) + core, True).items()}
    return {tuple(first + second for first, second in zip(low, high)): (lows[low], highs[high])
            for low, high in product(lows, highs)}


def wide_weights(excess, power):
    return tuple(weight(excess, power + offset) for offset in (2, 1, 0))


def wide_loss(coeffs, weights):
    return sum(value * unit for value, unit in zip(coeffs, weights))


def wide_room(excess, order, core, left):
    room = tail_room(excess, excess - 1, wide_gains(order, core))
    for power in range(order - 4):
        weights = wide_weights(excess, power)
        best = 0
        for value in sorted(wide_loss(move, weights) for move in wide_pairs(core, left)):
            if value > room + best:
                break
            best = value
        room += best
    return room


@cache
def profile(points):
    return tuple(count_sums(points, degree) for degree in range(len(points) + 1))


def wide_bands(excess, order, length):
    total = 2 * order + excess
    upper = cap(total, order, length)
    stop = upper - cap(total, order, length + 1)
    stable = order >= INDUCTION_POWER + 4
    weights = wide_weights(excess, order - 4)
    for core in seven_sets(length, stable):
        first = -sum(map(abs, core)) - 1
        for left in range(first, core[0] if order <= 6 else first + 1):
            extended = (left,) + core
            initial = upper - sum(value * choose(total - 8, order - degree)
                                  for degree, value in enumerate(profile(extended)))
            if initial >= stop:
                continue
            room = wide_room(excess, order, core, left)
            size = sum(map(abs, extended))
            lower = core[-1] + core[-2]
            if order >= 5:
                lower = max(lower, size - core[-1])
            if stable:
                lower = size + 1
            for right, move in local_coefficients(extended, True).items():
                if right >= lower:
                    begin = initial + wide_loss(move, weights)
                    yield begin, begin + room, extended + (right,)


def wide_witness(total, order, length, deficit):
    excess = total - 2 * order
    for begin, end, start in wide_bands(excess, order, length):
        if begin <= deficit < end:
            break
    else:
        raise ValueError(('Uncovered opening', total, order, length, deficit))
    points = list(start)
    core = start[1:8]
    deficit -= begin
    for power in reversed(range(order - 4)):
        weights = wide_weights(excess, power)
        options = ((wide_loss(move, weights), pair)
                   for move, pair in wide_pairs(core, start[0]).items())
        loss, (low, high) = max(option for option in options if option[0] <= deficit)
        add_pair(points, low, high, 7)
        deficit -= loss
    finish_extra(points, total, order, deficit, wide_gains(order, core))
    shift = int(length == 6 and core[-1] > 5)
    return [point + shift for point in points]


def check_small(limit):
    checked = 0
    for total in range(4, limit + 1):
        for order in range(max(2, (total - MAX_EXCESS + 1) // 2), total // 2 + 1):
            length = total
            for target in range(order * (total - order) + 1, comb(total, order) + 1):
                while cap(total, order, length) < target:
                    length -= 1
                points = witness(total, order, target, length)
                if (len(set(points)) != total or not set(range(length)).issubset(points)
                        or count_sums(points, order) != target):
                    raise ValueError((total, order, target, length, points))
                checked += 1
    print(f'All {checked} targets through k={limit} checked at the longest possible block length')


def check_openings():
    checked = 0
    for opening in OPENINGS + EXTRA_OPENINGS:
        fourth, fifth, left = opening
        moves = pair_moves(opening)
        reached = {(0, 0)}
        for rows, height, _, _ in sorted(moves):
            if any((rows - across, height - up) in reached for across, up in product(range(2), repeat=2)):
                reached.add((rows, height))
        if opening in OPENINGS and not any(rows >= 6 and height >= 16 or rows >= 7 and height >= 13
                                           for rows, height in reached):
            raise ValueError(('local path', opening))
        for shift in ((-1, 1, 2, 3) if left == -8 else (1, 2, 3)):
            start = [left, 0, 1, 2, fourth, fifth, fourth + fifth - left + shift]
            if shift == -1 and (count_sums(start, 2) != 21 or count_sums(start, 3) != 31):
                raise ValueError(('extra seventh point', start))
            for rows, height, low, high in moves:
                points = start.copy()
                add_pair(points, low, high)
                for order in (3, 4):
                    before = sum(comb(2, chosen) * count_sums(start, order - chosen) for chosen in range(3))
                    if before - count_sums(points, order) != paired_loss(9 - 2 * order, order - 4, rows, height):
                        raise ValueError(('translated pair', points, order))
                available = {0}
                endpoint = 0
                for index, gain in enumerate(tail_gains(4, 4, fourth, MAX_EXCESS)):
                    options = small_moves(points, 4, 4 + index)
                    available = {prev + loss for prev in available for loss in options}
                    endpoint += gain
                    if not set(range(endpoint + 1)) <= available:
                        raise ValueError(('tail', points, index, gain))
                checked += 1
    print(f'All {checked} translated pairs and their first four small gains checked')


def check_ladder(core, left):
    previous = (0, 0, 0)
    for move in sorted(wide_pairs(core, left)):
        reached = True
        for first, second in product((39, 70), repeat=2):
            weights = (first * second, 10 * first, 100)
            value = wide_loss(move, weights)
            if value - wide_loss(previous, weights) > weights[0] - 2 * weights[1]:
                raise ValueError(('ladder gap', core, previous, move))
            reached &= value >= 4 * weights[0]
        if reached:
            return
        previous = move
    raise ValueError(('short ladder', core))


def check_wide():
    bands = starts = 0
    for length in range(3, 7):
        for core in seven_sets(length, True):
            left = -sum(map(abs, core)) - 1
            check_ladder(core, left)
            for excess in range(WIDE_START, MAX_EXCESS + 1):
                higher, current, _ = wide_weights(excess, INDUCTION_POWER)
                room = wide_room(excess, INDUCTION_POWER + 4, core, left)
                if room < higher - 2 * current:
                    raise ValueError(('induction base', excess, core, room))
                starts += 1
        for order in range(4, INDUCTION_POWER + 4):
            for excess in range(WIDE_START, MAX_EXCESS + 1):
                total = 2 * order + excess
                stop = cap(total, order, length) - cap(total, order, length + 1)
                reach = 0
                for begin, end, start in sorted(wide_bands(excess, order, length)):
                    if begin < 0 or begin > reach:
                        raise ValueError(('opening gap', excess, order, length, reach, begin, start))
                    reach = max(reach, end)
                    if reach >= stop:
                        break
                if reach < stop:
                    raise ValueError(('short band', excess, order, length, reach, stop))
                bands += 1
    print(f'All {bands} nine-point opening bands and {starts} induction bases checked')


def sums_in_range(points, order, lower, upper):
    if not 0 <= order <= len(points) or lower > upper:
        return
    if order == 0:
        if lower <= 0 <= upper:
            yield 0
        return
    if sum(points[:order]) > upper or sum(points[-order:]) < lower:
        return
    if -points[0] > points[-1]:
        point, rest = points[0], points[1:]
    else:
        point, rest = points[-1], points[:-1]
    yield from sums_in_range(rest, order, lower, upper)
    for value in sums_in_range(rest, order - 1, lower - point, upper - point):
        yield point + value


def recount(points, order):
    remaining = sorted(points)
    outer = []
    while remaining[-1] - remaining[0] > 100000:
        outer.append(remaining.pop(0 if -remaining[0] > remaining[-1] else -1))
    counts = [count_sums(remaining, degree) for degree in range(order + 1)]
    for point in reversed(outer):
        if len(remaining) < order:
            counts[len(remaining) + 1] = 1
        for degree in range(min(order, len(remaining)), 0, -1):
            lower = sum(remaining[:degree - 1]) + max(point, remaining[degree - 1])
            upper = sum(remaining[-degree:]) + min(0, point - remaining[-degree])
            overlap = 0
            if lower <= upper:
                without = set(sums_in_range(remaining, degree, lower, upper))
                with_point = {point + value for value in sums_in_range(
                    remaining, degree - 1, lower - point, upper - point)}
                overlap = len(without & with_point)
            counts[degree] += counts[degree - 1] - overlap
        remaining = [point] + remaining if point < remaining[0] else remaining + [point]
    return counts[order]


def check_batches():
    checked = 0
    for length, excess, order in ((9, 9, 8), (10, 11, 10), (13, 19, 13), (15, 30, 15),
                                  (120, 960, 81), (125, 1000, 100), (182, 2000, 150),
                                  (455, 10000, 500)):
        total = 2 * order + excess
        if length >= 80 and (not batch_condition(excess, order, length)
                             or batch_start(excess, order) != length):
            raise ValueError(('batch threshold', excess, order, length))
        schedule, stages = batch_stages(total, order, length)
        lower = upper = 0
        for size, (right, first) in enumerate(schedule, length + 1):
            if first is not None:
                top, bottom = (upper, lower) if right else (lower, upper)
                if first != max(top + 1, bottom + 2):
                    raise ValueError(('batch support', size, first, top, bottom))
            upper += int(right)
            lower += int(not right)
        if lower != order - 2 or upper != order - 2:
            raise ValueError('Unbalanced final schedule')
        room = total - length - len(schedule) + 1
        for first, size in reversed(stages):
            weights = batch_weights(total, order, first, size)
            if room < sum(value for _, value in weights):
                raise ValueError(('batch gap', total, order, length, size))
            room += sum(depth * value for depth, value in weights)
        initial = cap(total, order, length)
        span = initial - cap(total, order, length + 1)
        if room < span:
            raise ValueError('Insufficient batch interval')
        if length < 80:
            for index in range(11):
                deficit = (span - 1) * index // 10
                points = batch_witness(total, order, length, deficit)
                if len(set(points)) != total or recount(points, order) != initial - deficit:
                    raise ValueError(('batch recount', total, order, length, deficit))
                checked += 1
    print(f'All eight batch schedules through k=11000 and {checked} small witnesses checked')


def check_boundary():
    source = Random(42519)
    checked = 0
    for excess in (22, 21, 20, 19, 18, 17, 16, 14, 11, 10):
        for order in range(2, 7):
            total = 2 * order + excess
            for length in range(3, 10):
                lower = cap(total, order, length + 1) + 1
                upper = cap(total, order, length)
                targets = {lower, upper, (lower + upper) // 2}
                targets.update(source.randint(lower, upper) for _ in range(3))
                for target in sorted(targets):
                    points = witness(total, total - order, target, length)
                    actual = len({sum(part) for part in combinations(points, order)})
                    if (len(set(points)) != total or not set(range(length)).issubset(points)
                            or actual != target):
                        raise ValueError((total, order, length, target, actual, points))
                    checked += 1
    print(f'All {checked} boundary samples recounted by direct subset enumeration')
    checked = 0
    for excess in (23, 24, 30, 31, 32, 37, 44, 51):
        for order in (3, 4, 5, 6, 7, 12, 13, 14, 21):
            total = 2 * order + excess
            for length in range(3 if excess <= MAX_EXCESS else long_start(excess), 11):
                lower = cap(total, order, length + 1) + 1
                upper = cap(total, order, length)
                targets = {lower, upper, source.randint(lower, upper)}
                if (total, order, length) == (35, 6, 5):
                    targets.add(upper - 3556)
                for target in targets:
                    points = witness(total, order, target, length)
                    actual = recount(points, order)
                    if (len(set(points)) != total or not set(range(length)).issubset(points)
                            or actual != target):
                        raise ValueError((total, order, length, target, actual, points))
                    checked += 1
    print(f'All {checked} larger samples recounted with range pruning')


def check_short(excess, limit, order, fourth):
    gains = tail_gains(order, 4, fourth, excess)
    room = tail_room(excess, excess - 1, gains)
    initial = 0
    if excess >= 20:
        openings = OPENINGS + EXTRA_OPENINGS if order in (5, 6) else OPENINGS
        initial = order - 3
        current = weight(excess, initial)
        higher = weight(excess, initial + 1)
        margins = []
        for opening in openings:
            if opening[0] != fourth:
                continue
            local = room
            for power in range(initial):
                best = 0
                losses = sorted(paired_loss(excess, power, rows, height)
                                for rows, height, _, _ in pair_moves(opening))
                for loss in losses:
                    if loss > best + local:
                        break
                    best = loss
                local += best
            needed = higher - 2 * current
            if order in (5, 6):
                needed = current if opening in OPENINGS[:4] else higher - fourth * current
            if local < needed:
                raise ValueError(('initial gap', excess, order, opening, local, needed))
            margins.append(local)
        room = min(margins)
        if order < 7:
            return
    for power in range(initial, limit + 1):
        current = weight(excess, power)
        higher = weight(excess, power + 1)
        if room < max(current, higher - 2 * current):
            raise ValueError(('short gap', excess, power, room))
        if power + excess == 0:
            room += 2
        elif fourth == 4:
            room += 6 * higher + current
        else:
            room += min(6 * higher - 2 * current, 7 * higher - 8 * current)


def check_bounds(limit):
    for excess in range(WIDE_START):
        for fourth in (3, 4):
            check_short(excess, 1, 4, fourth)
            check_short(excess, limit, 5, fourth)
            if excess >= 20:
                check_short(excess, limit, 6, fourth)
                check_short(excess, limit, 7, fourth)
    bands = 0
    for total in range(5, limit + 1):
        for order in range(2, total // 2 + 1):
            excess = total - 2 * order
            if order >= 5 and excess >= 23:
                block = long_start(excess)
                lower = comb(total - block + 4, order)
                if lower > cap(total, order, block) or lower ** 24 <= comb(total, order) ** 23:
                    raise ValueError(('uniform lower interval', total, order))
            for length in range(5, total):
                if excess > long_limit(length):
                    continue
                stages = list(alternating(total, order, length))
                tail = total - length - len(stages)
                reach = tail_room(excess, tail, tail_gains(order, length, 3, excess)) - 1 if tail else 0
                for remaining, (_, _, weights) in enumerate(reversed(stages), start=tail):
                    if sum(value for _, value in weights) > reach + 1:
                        raise ValueError(('alternating gap', total, order, length, weights, reach))
                    reach += max(int(total - remaining >= 2 * order),
                                 sum(depth * value for depth, value in weights))
                if reach < cap(total, order, length) - cap(total, order, length + 1):
                    raise ValueError(('insufficient width', total, order, length))
                bands += 1
    print(f'All {bands} long bands through k={limit} and short recurrences through a={limit} checked')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--example', type=int, nargs=3, metavar=('K', 'H', 'TARGET'))
    parser.add_argument('--block', type=int, default=0)
    parser.add_argument('--limit', type=int, default=15)
    parser.add_argument('--bounds', type=int, default=80)
    parser.add_argument('--boundary', action='store_true', help='also recount boundary witnesses')
    args = parser.parse_args()
    if args.example:
        print(witness(*args.example, args.block))
    else:
        check_openings()
        check_wide()
        check_batches()
        check_small(args.limit)
        check_bounds(args.bounds)
        if args.boundary:
            check_boundary()


if __name__ == '__main__':
    main()
