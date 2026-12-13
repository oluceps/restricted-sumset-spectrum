"""Verify the paper's construction for sums of three elements on small sets."""

from itertools import combinations
from math import comb


LARGEST_SET = 20


def count_sums(points, j):
    return len({sum(part) for part in combinations(points, j)})


def block_cap(m, r):
    """Choose 3-j points outside the block. The j-fold sums of the block fill j*(m-j)+1 values."""
    return sum(comb(r, 3-j) * (j*(m-j) + 1) for j in range(min(3, m) + 1))


def padded_count(m, v, q):
    """Count the triple sums of [0,m-1], v and q further points that create no coincidences."""
    return sum(comb(q, 3-j) * count_sums([*range(m), v], j) for j in range(4))


def append_points(points, count, deficit):
    """Let the first points create one coincidence each and the other points none."""
    points = list(points)
    for i in range(count):
        t = sum(points[-3:]) - sum(points[:2])
        points.append(t if i < deficit else t + 1)
    return points


def witness(k, m, target):
    """Build a k-element set with the given number of triple sums that contains [0,m-1]."""
    q = k - m - 1
    if m == 3:
        return append_points([0, 1, 2, 4, 8], q - 1, comb(k, 3) - target)
    v = next(v for v in range(m + 1, 3*m + 1) if padded_count(m, v, q) >= target)
    return append_points([*range(m), v], q, padded_count(m, v, q) - target)


def check_size(k, bounds):
    """Check all sizes for k-element sets, and that the i-th element is at most bounds[i]."""
    if count_sums(range(k), 3) != 3*k - 8:
        raise ValueError(f'wrong lower endpoint for k={k}')
    sizes = [3*k - 8]
    for m in range(k - 1, 2, -1):
        for target in range(block_cap(m + 1, k-m-1) + 1, block_cap(m, k-m) + 1):
            points = witness(k, m, target)
            if len(points) != k or points != sorted(set(points)) or points[:m] != [*range(m)]:
                raise ValueError(f'k={k} m={m}: invalid set {points}')
            if any(point > bound for point, bound in zip(points, bounds)):
                raise ValueError(f'k={k} m={m}: too large element in {points}')
            if count_sums(points, 3) != target:
                raise ValueError(f'k={k} m={m}: {points} does not have {target} triple sums')
            sizes.append(target)
    if sizes != list(range(3*k - 8, comb(k, 3) + 1)):
        raise ValueError(f'k={k}: the bands do not fill the interval')


def main():
    bounds = [0, 1, 2, 4, 8]
    for k in range(3, LARGEST_SET + 1):
        while len(bounds) < k:
            bounds.append(sum(bounds[-3:]))
        check_size(k, bounds)
        print(f'k={k:2}  [{3*k - 8}, {comb(k, 3)}]  verified by subsets of [0, {bounds[k-1]}]')


if __name__ == '__main__':
    main()
