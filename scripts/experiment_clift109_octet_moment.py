"""Check moment-directed octet placements against unrestricted disjoint placements."""
from collections import Counter
from itertools import permutations
import json
import platform
import time

from clift109_box_dual import FULL, N, bits, odd_mask
from experiment_clift109_outer_boxes import dimensions
from experiment_clift109_remainder_blocks import starts, support


def check_core(points, u, v, d1, d2, a1, moment, counts):
    rest = points ^ (support((u, v, d1, d2)) << a1)
    xs = starts(rest, (u, d1, d2))
    ys = starts(rest, (u, d1, v))
    x_shape = support((u, d1, d2))
    y_shape = support((u, d1, v))
    expected = set()
    for x in bits(xs):
        after_x = rest ^ (x_shape << x)
        for y in bits(starts(after_x, (u, d1, v))):
            counts['disjoint_placements'] += 1
            remaining = after_x ^ (y_shape << y)
            # Independent reference uses the sum of the thirteen actual points.
            num = sum(bits(remaining)) - (4*a1 + 2*x + 3*u + 2*v + 3*d1 + 2*d2 + 2*(y-a1))
            s, rem = divmod(num, 7)
            if rem == 0 and 0 <= s < N and (remaining >> s) & 1:
                expected.add((s, x, y))

    found = set()
    for s in range((3*moment) % 10, N, 10):
        if not ((rest >> s) & 1):
            continue
        for x in bits(xs):
            y = (moment - 7*s) // 10 - x
            if y < 0 or not ((ys >> y) & 1):
                continue
            x_block, y_block = x_shape << x, y_shape << y
            if not (x_block & y_block or ((x_block | y_block) >> s) & 1):
                found.add((s, x, y))
    if found != expected:
        raise ValueError((a1, u, v, d1, d2, found ^ expected))
    counts['moment_placements'] += len(found)


def run():
    started = time.monotonic()
    counts = Counter()
    directions = [(1, 51), (51, 1), (1, 58), (58, 1)]
    for ds, box in dimensions(6, 1, N - 1):
        for u, d1 in directions:
            if u not in ds or d1 not in ds:
                continue
            free = [a for a in ds if a not in (u, d1)]
            for t in range(N - sum(ds)):
                points = FULL ^ (box << t)
                if any(odd_mask(points, a).bit_count() > 7 for a in (u, d1)):
                    continue
                total = sum(bits(points))
                for v, d2 in permutations(free, 2):
                    for a1 in bits(starts(points, (u, v, d1, d2))):
                        counts['core_placements'] += 1
                        m = total - 18*a1 - 19*(u+d1) - 14*(v+d2)
                        check_core(points, u, v, d1, d2, a1, m, counts)
    return dict(directions=directions, **counts, python=platform.python_version(),
                seconds=time.monotonic()-started)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
