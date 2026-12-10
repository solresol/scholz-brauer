"""Test how much of the {6,8} obstruction follows from its common four-point tile."""
from collections import Counter
from itertools import combinations
import json
import platform
import time

from clift109_box_dual import FULL, N, bits, odd_mask, popcount
from experiment_clift109_outer_boxes import dimensions
from experiment_clift109_remainder_blocks import starts, support


def packings(available, conflicts, count):
    """Choose disjoint tiles in increasing start order, without duplicates."""
    if count == 0:
        yield 0
        return
    while popcount(available) >= count:
        first = available & -available
        available ^= first
        for later in packings(available & ~conflicts[first], conflicts, count - 1):
            yield first | later


def role_stages(anchors, free):
    """Try an unordered pair of distinct dimensions on the eight tile starts."""
    rectangle = one_pair = False
    for v, d in combinations(free, 2):
        shape = support((v, d))
        for a in bits(starts(anchors, (v, d))):
            rectangle = True
            rest = anchors ^ (shape << a)
            # Either pair can be chosen first. Try both for the one-pair statistic.
            for x, y in ((v, d), (d, v)):
                for b in bits(starts(rest, (x,))):
                    one_pair = True
                    if starts(rest ^ (support((x,)) << b), (y,)):
                        return True, True, True
    return rectangle, one_pair, False


def run():
    started = time.monotonic()
    tile = support((6, 8))
    counts = Counter()
    stages = Counter()
    for ds, box in dimensions(6, 1, N - 1):
        if 6 not in ds or 8 not in ds:
            continue
        free = [x for x in ds if x not in (6, 8)]
        for t in range(N - sum(ds)):
            points = FULL ^ (box << t)
            if any(popcount(odd_mask(points, x)) > 7 for x in (6, 8)):
                continue
            counts['common_boxes'] += 1
            candidates = starts(points, (6, 8))
            shifts = {1 << a: tile << a for a in bits(candidates)}
            conflicts = {i: sum(j for j, other in shifts.items() if mask & other)
                         for i, mask in shifts.items()}
            reached = set()
            for anchors in packings(candidates, conflicts, 8):
                covered = sum(shifts[1 << a] for a in bits(anchors))
                if popcount(covered) != 32 or covered & points != covered:
                    raise ValueError('invalid eight-tile packing')
                flags = (True, *role_stages(anchors, free))
                for key, passed in zip(('eight_tiles', 'rectangle', 'one_pair', 'both_pairs'), flags):
                    if passed:
                        stages[key] += 1
                        reached.add(key)
            counts.update(reached)
    keys = ('eight_tiles', 'rectangle', 'one_pair', 'both_pairs')
    return dict(common_boxes=counts['common_boxes'],
                stages={k: dict(boxes=counts[k], packings=stages[k]) for k in keys},
                python=platform.python_version(), seconds=time.monotonic() - started)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
