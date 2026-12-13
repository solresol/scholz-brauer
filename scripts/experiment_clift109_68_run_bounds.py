"""Measure which odd-run bounds are needed for disjoint {6,8} large blocks."""
from collections import Counter
from itertools import combinations
import json
import platform
import time

from clift109_box_dual import FULL, N, bits, odd_mask, popcount
from experiment_clift109_outer_boxes import dimensions
from experiment_clift109_remainder_blocks import starts, support


def placement(points, free):
    for v, d2 in combinations(free, 2):
        core = (6, 8, v, d2)
        for a in bits(starts(points, core)):
            rest = points ^ (support(core) << a)
            for b in bits(starts(rest, (6, 8, v))):
                last = rest ^ (support((6, 8, v)) << b)
                candidates = starts(last, (6, 8, d2))
                if candidates:
                    return [v, d2, a, b, bits(candidates)[0]]


def run():
    started = time.monotonic()
    histogram = Counter()
    survivors = []
    boxes = 0
    for ds, box in dimensions(6, 1, N - 1):
        if 6 not in ds or 8 not in ds:
            continue
        for t in range(N - sum(ds)):
            boxes += 1
            points = FULL ^ (box << t)
            witness = placement(points, [d for d in ds if d not in (6, 8)])
            if witness is None:
                continue
            runs = tuple(popcount(odd_mask(points, d)) for d in (6, 8))
            histogram[runs] += 1
            survivors.append(dict(dimensions=ds, translation=t, runs=runs, placement=witness))
    return dict(boxes=boxes, with_placement=sum(histogram.values()),
                pass_6=sum(n for (x, y), n in histogram.items() if x <= 7),
                pass_8=sum(n for (x, y), n in histogram.items() if y <= 7),
                pass_both=sum(n for (x, y), n in histogram.items() if max(x, y) <= 7),
                survivors=survivors,
                python=platform.python_version(), seconds=time.monotonic() - started)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
