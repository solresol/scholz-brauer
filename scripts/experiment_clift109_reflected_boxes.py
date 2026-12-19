"""Test translation reflection on the four ordered fixture directions."""
from collections import Counter
from itertools import permutations
import json
import platform
import time

from check_clift109_sparse827_rows import literal_rows
from clift109_box_dual import FULL, N, odd_mask, popcount
from experiment_clift109_box import decomposition
from experiment_clift109_outer_boxes import dimensions
from experiment_clift109_remainder_blocks import classify


def reflect(row):
    u, v, w, d1, d2, d3, t, p, q, a1, a2, a3 = row
    end = N - 1
    return (u, v, w, d1, d2, d3, end - sum(row[:6]) - t,
            d1 + d2 - p, d2 - q, end - u - v - d1 - d2 - a1,
            end - u - d1 - d2 - a2, end - d1 - d2 - a3)


def run():
    started = time.monotonic()
    directions = [(1, 51), (51, 1), (1, 58), (58, 1)]
    counts = Counter()
    found = set()
    for ds, support in dimensions(6, 1, N - 1):
        last = N - 1 - sum(ds)
        for u, d1 in directions:
            if u not in ds or d1 not in ds:
                continue
            counts['all_translations'] += last + 1
            free = [d for d in ds if d not in (u, d1)]
            for t in range(last // 2 + 1):
                counts['tested_translations'] += 1
                points = FULL ^ (support << t)
                if any(popcount(odd_mask(points, d)) > 7 for d in (u, d1)):
                    continue
                counts['pass_runs'] += 1
                for v, d2 in permutations(free, 2):
                    w, d3 = [d for d in free if d not in (v, d2)]
                    for anchors in classify(points, u, v, d1, d2, Counter()):
                        row = (u, v, w, d1, d2, d3, t, *anchors)
                        other = reflect(row)
                        if reflect(other) != row or other[6] != last - t:
                            raise ValueError(('reflection', row))
                        if decomposition(other) != list(range(N)):
                            raise ValueError(('reflected weights', other))
                        counts['direct_rows'] += 1
                        counts['midpoint_rows'] += 2 * t == last
                        found.update((row, other))
    fixtures = literal_rows('Clift109IntervalFixtures.lean', 'intervalFixtureRows')
    if sorted(found) != sorted(fixtures):
        raise ValueError('reflection replay differs from full fixture list')
    return dict(directions=directions, **counts, recovered_rows=len(found),
                python=platform.python_version(), seconds=time.monotonic() - started)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
