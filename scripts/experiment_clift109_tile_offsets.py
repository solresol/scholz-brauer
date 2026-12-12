"""Find minimum absolute tile-offset sets certifying all octet collisions at {6,8}."""
from collections import Counter
from itertools import combinations
import json
import platform
import time

from clift109_box_dual import FULL, N, bits, odd_mask, popcount
from experiment_clift109_outer_boxes import dimensions
from experiment_clift109_remainder_blocks import starts, support


def run():
    started = time.monotonic()
    tile = (0, 6, 8, 14)
    offsets = {abs(x - y) for x in tile for y in tile}
    patterns = Counter()
    boxes = 0
    cores = 0
    for ds, box in dimensions(6, 1, N - 1):
        if 6 not in ds or 8 not in ds:
            continue
        for t in range(N - sum(ds)):
            points = FULL ^ (box << t)
            if any(popcount(odd_mask(points, d)) > 7 for d in (6, 8)):
                continue
            boxes += 1
            for v, d2 in combinations((d for d in ds if d not in (6, 8)), 2):
                core = (6, 8, v, d2)
                for a in bits(starts(points, core)):
                    cores += 1
                    rest = points ^ (support(core) << a)
                    left, right = (6, 8, v), (6, 8, d2)
                    right_starts = list(bits(starts(rest, right)))
                    for b in bits(starts(rest, left)):
                        for c in right_starts:
                            hits = offsets.intersection(abs(i - j) for i in (b, b+v)
                                                        for j in (c, c+d2))
                            overlap = (support(left) << b) & (support(right) << c)
                            if not hits or not overlap:
                                raise ValueError((ds, t, v, d2, a, b, c))
                            patterns[tuple(sorted(hits))] += 1
    for size in range(len(offsets) + 1):
        covers = [s for s in combinations(sorted(offsets), size)
                  if all(set(s).intersection(p) for p in patterns)]
        if covers:
            break
    return dict(boxes=boxes, cores=cores, octet_pairs=sum(patterns.values()),
                minimum_covers=covers, patterns=[dict(offsets=p, count=n)
                for p, n in sorted(patterns.items())], python=platform.python_version(),
                seconds=time.monotonic()-started)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
