"""Finite checks for the three ranges in UNIFIED.md."""

from fractions import Fraction
from functools import cache

from check_chains import FIVE, SEVEN, SIX, library, options, require, verify


def check_high_orders():
    digits = options((SEVEN, SIX))
    for width in range(1, 14):
        top = 6 if width == 4 else 7 if 5 <= width <= 11 else 1
        require(set(range(top + 1)) <= set(digits[width]), (width, digits[width]))
    rate = Fraction(6, 25)
    risk = rate ** 3 / (1 - rate) * (5 + Fraction(102, 100) * Fraction(13, 5) / (1 - rate))
    require(Fraction(4, 5) ** 2 + 2 * risk < 1, risk)
    print('High orders: all 13 fillers, initial digits and risk bound checked')


def check_blocks():
    for degree, size, top, tolerance in ((3, 14, 56, Fraction(1, 100)),
                                         (4, 16, 95, Fraction(3, 10))):
        found = {0}
        for length, word in library():
            if length > size or any(word[:degree - 3]):
                continue
            error = sum(Fraction(abs(value), 216 ** index)
                        for index, value in enumerate(word[degree - 2:], 1))
            if error <= tolerance:
                found.add(word[degree - 3])
        missing = set(range(top + 1)) - found
        require(not missing, (degree, missing))
        print(f'Order {degree}: digits 0..{top}, error at most {tolerance}')


@cache
def gain(groups, first, count):
    table = options(groups)
    room = Fraction(1)
    for width in range(first - count + 1, first + 1):
        for _ in range(4):
            top = 0
            for digit in table[width]:
                if digit - top > room:
                    break
                top = digit
            room += Fraction(99, 100) * top
    return room - 1


def check_scaled_chains():
    rate = Fraction(1, 216)
    risk = 2 * (32 * 199 + 1) * 12 * rate ** 5 / (1 - rate)
    require(Fraction(99, 100) ** 2 + 2 * risk < 1, risk)
    for order in range(5, 200):
        groups = (SEVEN,) + (FIVE,) * (1 if order <= 7 else 4)
        width = 8
        for degree in range(5, order + 1):
            if order == 5:
                count = 5
            elif order <= 7:
                count = 3 if degree == order else 2
            elif order <= 9:
                count = 1 if degree in (6, 7) else 2
            else:
                count = 1 if degree <= 12 else 2
            target = 1 + Fraction(32 * order, order - degree + 1)
            if degree == 5:
                target *= Fraction(17, 10)
            require(gain(groups, width, count) >= target, (order, degree, width, count))
            width += 2 - count
            used = 4 * (sum(map(len, groups)) + 2 * degree + 1 - width)
            require(used <= 18 * order, (order, degree, used))
    print('Fixed four-chain schedule verified for all 195 orders')


if __name__ == '__main__':
    check_high_orders()
    check_blocks()
    check_scaled_chains()
    verify(5, 199, include_central=True)
