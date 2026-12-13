"""Probe CENTRAL.md section 8 at excess 33 and 34, and the remaining block length 7."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from scripts import check_central as cc


def wide_issues(excess, orders):
    issues = []
    for length in range(3, 7):
        for core in cc.seven_sets(length, True):
            left = -sum(map(abs, core)) - 1
            higher, current, _ = cc.wide_weights(excess, cc.INDUCTION_POWER)
            if cc.wide_room(excess, cc.INDUCTION_POWER + 4, core, left) < higher - 2 * current:
                issues.append(('base', length, core))
        for order in orders:
            total = 2 * order + excess
            stop = cc.cap(total, order, length) - cc.cap(total, order, length + 1)
            reach = 0
            for begin, end, _ in sorted(cc.wide_bands(excess, order, length)):
                if begin > reach:
                    break
                reach = max(reach, end)
                if reach >= stop:
                    break
            if reach < stop:
                issues.append(('band', length, order, reach, stop))
    return issues


def ratio_bounds(excess, power=cc.INDUCTION_POWER):
    def ratio(index):
        return cc.weight(excess, index + 1) / cc.weight(excess, index)
    return max(ratio(index) for index in range(power, power + 400)), ratio(power + 2)


def seven_slack(excess, order, length=7):
    total = 2 * order + excess
    stages = list(cc.alternating(total, order, length))
    tail = total - length - len(stages)
    reach = cc.tail_room(excess, tail, cc.tail_gains(order, length, 3, excess)) - 1
    worst = None
    for remaining, (_, _, weights) in enumerate(reversed(stages), start=tail):
        slack = reach + 1 - sum(value for _, value in weights)
        worst = slack if worst is None else min(worst, slack)
        reach += max(int(total - remaining >= 2 * order),
                     sum(depth * value for depth, value in weights))
    return worst


def main():
    for excess in (33, 34):
        issues = wide_issues(excess, range(6, cc.INDUCTION_POWER + 4))
        if issues:
            raise ValueError(('section 8 fails', excess, issues[:3]))
        largest, third = ratio_bounds(excess)
        if largest > 7 or third > 6 + 1 - 2 / 3.9:
            raise ValueError(('ratio bounds', excess, largest, third))
        print(f'b={excess}: section 8 bands and bases pass for h>=6, 3<=m<=6; '
              f'max ratio {largest:.3f}, W(a+3)/W(a+2) at a=9 {third:.3f}')
        print(f'b={excess}: block length 7, worst alternating slack at h=6 is {seven_slack(excess, 6)}')


if __name__ == '__main__':
    main()
