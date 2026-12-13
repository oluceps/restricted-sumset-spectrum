"""Consistency checks for the two paper proofs in RESEARCH.md."""

from itertools import combinations
from math import comb, isqrt


def multiply(left, right):
    return [sum(left[index] * right[degree - index] for index in range(degree + 1))
            for degree in range(len(left))]


def free(count, order):
    return [comb(count, degree) for degree in range(order + 1)]


def profile(points, order):
    return [len({sum(part) for part in combinations(points, degree)})
            for degree in range(order + 1)]


def check_long():
    cases = 0
    for size in range(4, 15):
        for order in range(2, size // 2 + 1):
            for length in range(max(3, (size + 1) // 2), size):
                block = list(range(length))
                count = size - length - 1
                last = multiply(profile(block + [length], order), free(count, order))[-1]
                for value in range(length + 1, order * length + 1):
                    base = block + [value]
                    top = multiply(profile(base, order), free(count, order))[-1]
                    for target in range(last + 1, top + 1):
                        points = base.copy()
                        deficit = top - target
                        for remaining in range(count, 0, -1):
                            if not deficit:
                                break
                            used = len(points) - length
                            limits = [sum(points[-degree:]) - sum(points[:degree-1])
                                      for degree in range(1, order + 1)]
                            before = profile(points, order)
                            best = 0
                            chosen = max(limits) + 1
                            for candidate in range(chosen, limits[used-1], -1):
                                after = profile(points + [candidate], order)
                                losses = [before[degree] + before[degree-1] - after[degree]
                                          for degree in range(1, order + 1)]
                                assert losses == [max(0, bound + 1 - candidate) for bound in limits]
                                cost = multiply([0] + losses, free(remaining - 1, order))[-1]
                                if cost > deficit:
                                    break
                                best, chosen = cost, candidate
                            deficit -= best
                            points.append(chosen)
                        assert not deficit
                        assert multiply(profile(points, order), free(size - len(points), order))[-1] == target
                        cases += 1
                    last = top
                assert last == multiply(profile(block, order), free(count + 1, order))[-1]
    print(f"Long blocks: {cases} new targets checked through k=14")


def relation(order, degree, rows):
    ordinary = free(degree, order)
    ordinary[1] -= 1
    ordinary[degree - 1] -= 1
    powers = [ordinary]
    while 2 ** len(powers) <= rows:
        powers.append(multiply(powers[-1], powers[-1]))
    result = [0] * (order + 1)
    for ambiguous in range(min(rows, order) + 1):
        term = [0] * (order + 1)
        for large in range(ambiguous + 1):
            weight = ambiguous + large * (degree - 2)
            if weight <= order:
                term[weight] += comb(rows, ambiguous)
        for bit, power in enumerate(powers):
            if (rows - ambiguous) >> bit & 1:
                term = multiply(term, power)
        result = [left + right for left, right in zip(result, term)]
    return result


def check_relation():
    for degree in range(2, 6):
        for rows in range(2, 5):
            if degree * rows > 16:
                continue
            points = []
            for index in range(rows):
                atoms = [16 ** (index * (degree - 1) + offset) for offset in range(1, degree)]
                points.extend(atoms + [sum(atoms) - 1])
            assert profile(points, len(points)) == relation(len(points), degree, rows)
    print("Relation blocks: exact profiles checked by enumerating subsets through 16 points")


def check_sparse():
    cases = 0
    for order in range(3, 13):
        count = 10000 * order**3
        for length in (3, order + 1, count):
            block = [degree * (length - degree) + 1 if degree <= length else 0
                     for degree in range(order + 1)]
            for value in (length + 1, 2 * length - 2, order * length):
                base = [1] + [block[degree] + block[degree-1] - max(0, degree * (length+1-degree) - value)
                              for degree in range(1, order + 1)]
                full = multiply(base, free(count, order))
                limit = sum(comb(count, index) for index in range(1, order - 1))
                for initial in (1, limit // 7, limit // 2, limit):
                    remaining = count
                    fixed = base
                    deficit = initial
                    for degree in range(2, order + 1):
                        weight = full[order - degree]
                        while deficit >= weight:
                            rows = (1 + isqrt(1 + 8 * (deficit // weight))) // 2
                            before = multiply(fixed, free(remaining, order))[-1]
                            remaining -= degree * rows
                            assert remaining >= 0
                            fixed = multiply(fixed, relation(order, degree, rows))
                            after = multiply(fixed, free(remaining, order))[-1]
                            assert deficit <= 6 * (before - after) <= 6 * deficit
                            deficit -= before - after
                    assert not deficit and after == full[-1] - initial
                    cases += 1
    print(f"Sparse blocks: {cases} exact profile calculations checked for h=3..12")


if __name__ == "__main__":
    check_long()
    check_relation()
    check_sparse()
