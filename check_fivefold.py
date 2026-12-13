"""Finite checks in FIVEFOLD.md. Uses only the standard library."""

from math import comb, gcd
from pathlib import Path
from random import Random


DATA = Path(__file__).resolve().parent / 'data' / 'fourth_deficits.txt'
FIELDS = {
    17: (1, 4, 1387, 4070, 9714, 13268, 13873, 15744, 23810, 28328, 32755, 42540,
         48078, 66549, 75334, 80358, 81579),
    19: (1, 1883, 4262, 15438, 17120, 25685, 58932, 75401, 78742, 86475, 87365,
         94124, 97137, 99897, 110443, 124315, 126753, 127164, 129052),
    23: (1, 4, 16174, 17779, 19815, 38536, 49138, 59024, 74737, 86129, 93970,
         104659, 125088, 151383, 188916, 193550, 196932, 206078, 222232, 248384,
         260494, 267243, 279195),
}


def delta(budget):
    return sum(comb(budget, degree) for degree in range(1, 4))


def prefix(bits):
    """The largest endpoint of an initial interval of set bits starting at 0."""
    return ((bits + 1) & ~bits).bit_length() - 2


def insert(masks, value):
    return [1] + [masks[degree] | (masks[degree - 1] << value) for degree in range(1, 6)]


def profile(points):
    masks = [1, 0, 0, 0, 0, 0]
    for value in points:
        masks = insert(masks, value)
    return [mask.bit_count() for mask in masks]


def classify(points):
    if not points or points[0] < 0 or points != sorted(set(points)):
        raise ValueError('Invalid seed')
    size = len(points)
    counts = profile(points)
    if any(counts[degree] != comb(size, degree) for degree in range(4)):
        return None
    return size, comb(size, 4) - counts[4], comb(size, 5) - counts[5]


def seeds():
    """Every accepted triple comes from recomputing all six counts on actual points."""
    original = set()
    for line in DATA.read_text().splitlines():
        fields = line.partition('#')[0].split()
        if fields:
            item = classify(list(map(int, fields[2:])))
            if item is None or item[1] != int(fields[1]):
                raise ValueError(f'Bad fourth-order seed {line}')
            original.add(item)
    blocks = original.copy()
    random = Random(2345)
    for size in range(11, 20):
        for _ in range(6000):
            limit = int(10 ** random.uniform(2.85, 4.75))
            points = sorted([0] + random.sample(range(1, limit), size - 1))
            item = classify(points)
            if item is not None:
                blocks.add(item)
    for prime, field in FIELDS.items():
        modulus = prime**4 - 1
        for _ in range(550):
            mult = random.randrange(modulus)
            if gcd(mult, modulus) != 1:
                continue
            shift = random.randrange(modulus)
            values = sorted((mult * value + shift) % modulus for value in field)
            size = random.randint(prime - 3, prime)
            item = classify([value - values[0] for value in values[:size]])
            if item is not None:
                blocks.add(item)
    return original, blocks


def exact_reach(blocks, total, budget, cutoff):
    """Bit d certifies loss d at total size total, using at most the indicated budget."""
    prices = [(size, (total - size) * four + five)
              for size, four, five in blocks if size <= budget]
    clip = (1 << (cutoff + 1)) - 1
    reach = [1]
    for used in range(1, budget + 1):
        bits = reach[-1]
        if used <= total - 9:
            bits |= bits << 1
        for size, loss in prices:
            if size <= used and loss <= cutoff:
                bits |= reach[used - size] << loss
        reach.append(bits & clip)
    return reach


def block_cap(length, outside):
    return sum(comb(outside, 5 - degree) * (degree * (length - degree) + 1)
               for degree in range(min(5, length) + 1))


def check_band(length, outside, reach):
    total = length + outside
    high = block_cap(length, outside)
    width = high - block_cap(length + 1, outside - 1)
    base = [1, 0, 0, 0, 0, 0]
    for value in range(length):
        base = insert(base, value)
    missing = (1 << width) - 1

    def include(masks, used):
        nonlocal missing
        budget = outside - used
        full = sum(comb(budget, 5 - degree) * mask.bit_count()
                   for degree, mask in enumerate(masks))
        loss = high - full
        if loss < 0:
            raise ValueError('Parent exceeds the cap')
        if loss < width:
            missing &= ~(reach[budget] << loss)

    include(base, 0)
    for first in range(length + 1, 5 * length + 1):
        include(insert(base, first), 1)
    for first in range(length + 1, 5 * length + 1):
        if not missing:
            break
        parent = insert(base, first)
        for second in range(first + 1, first + 4 * length + 1):
            include(insert(parent, second), 2)
    random = Random(564 * outside + length)
    for _ in range(60000):
        if not missing:
            break
        used = random.randint(3, min(14, outside))
        bound = int(10 ** random.uniform(1.5, 4.15))
        extras = random.sample(range(length + 1, length + bound), used)
        masks = base
        for value in extras:
            masks = insert(masks, value)
        include(masks, used)
    if missing:
        target = high - ((missing & -missing).bit_length() - 1)
        raise ValueError(f'Missing k={total} m={length} t={target}')
    return width


def check_small(blocks):
    pairs = targets = 0
    for total in range(10, 66):
        reach = exact_reach(blocks, total, min(33, total - 3), 100000)
        for length in range(max(3, total - 33), (total + 1) // 2):
            targets += check_band(length, total - length, reach)
            pairs += 1
    print(f'Short blocks with r <= 33: {pairs} bands, {targets} targets')


def uniform_prefixes(blocks, low, high, initial, pure):
    """Extend a certified prefix by adjoining one block, uniformly for low <= k <= high."""
    offers = sorted(((high - size) * four + five, (low - size) * four + five, size)
                    for size, four, five in blocks if size <= low - 4)
    bounds = initial.copy()
    for budget in range(len(bounds), min(4095, high - 4) + 1):
        bound = max(bounds[-1], pure[min(budget, len(pure) - 1, low - 9)])
        for upper, lower, size in offers:
            if upper > bound + 1:
                break
            if size <= budget:
                bound = max(bound, bounds[budget - size] + lower)
        bounds.append(bound)
    for budget in range(max(33, low // 2), len(bounds)):
        if bounds[budget] < delta(budget):
            raise ValueError(f'Insufficient prefix for k in [{low},{high}], q={budget}')


def check_medium(original, blocks):
    for total in range(37, 200):
        masks = exact_reach(blocks, total, min(42, total - 4), 24000)
        uniform_prefixes(blocks, total, total, list(map(prefix, masks)), [0])
    pure_blocks = [item for item in blocks if item[1] == 0]
    pure = list(map(prefix, exact_reach(pure_blocks, 658, 649, 20000)))
    low = 200
    while low <= 8191:
        high = min(8191, low + low // (20 if low < 400 else 5))
        uniform_prefixes(original, low, high, [0], pure)
        low = high + 1
    print('All intermediate q = 33..4095 and q+4 <= k <= 2q+1 covered')


def check_paired():
    balanced = [0] * 3072
    for rows in range(4, len(balanced)):
        balanced[rows] = balanced[rows - 1] + (rows - 2)**2 // 4
    bounds = [0]
    for budget in range(1, 6144):
        bound = bounds[-1]
        for rows in range(4, budget // 2 + 1):
            previous = bounds[budget - 2 * rows]
            if balanced[rows] > previous + 1:
                break
            bound = max(bound, previous + balanced[rows])
        if budget >= 3072 and bound < budget**2 // 3:
            raise ValueError(f'Paired construction failed at b={budget}')
        bounds.append(bound)
    print('Paired construction: all induction bases b = 3072..6143 covered')


def main():
    check_paired()
    original, blocks = seeds()
    print(f'{len(blocks)} verified profiles including {len(original)} original profiles')
    check_medium(original, blocks)
    check_small(blocks)


if __name__ == '__main__':
    main()
