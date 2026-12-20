"""Replay one box per translation-reflection and transposition orbit on fixture directions."""
from collections import Counter
from itertools import permutations
import json
import platform
import time

from check_clift109_sparse827_rows import literal_rows
from clift109_box_dual import FULL, N, odd_mask, popcount
from experiment_clift109_box import decomposition
from experiment_clift109_outer_boxes import dimensions
from experiment_clift109_reflected_boxes import reflect
from experiment_clift109_remainder_blocks import classify


def transpose(row):
    u, v, w, d1, d2, d3, t, p, q, a1, a2, a3 = row
    return (d1, d2, w, u, v, d3, t, a3-a1, a2-a1, a1, a1+q, a1+p)


def run():
    start = time.monotonic()
    counts = Counter()
    recovered = set()
    interval = list(range(N))
    for ds, support in dimensions(6, 1, N-1):
        for d1 in (51, 58):
            u = 1
            if u not in ds or d1 not in ds:
                continue
            last = N-1-sum(ds)
            free = [x for x in ds if x not in (u, d1)]
            for t in range(last//2+1):
                counts['box_translations'] += 1
                points = FULL ^ (support << t)
                if any(popcount(odd_mask(points, d)) > 7 for d in (u, d1)):
                    continue
                counts['pass_runs'] += 1
                for v, d2 in permutations(free, 2):
                    w, d3 = [x for x in free if x not in (v, d2)]
                    for anchors in classify(points, u, v, d1, d2, Counter()):
                        counts['direct_rows'] += 1
                        row = (u, v, w, d1, d2, d3, t, *anchors)
                        mirror = reflect(row)
                        if 2*t == last and mirror < row:
                            continue
                        orbit = {row, mirror, transpose(row), transpose(mirror)}
                        for c in orbit:
                            if (decomposition(c) != interval or transpose(transpose(c)) != c
                                    or reflect(reflect(c)) != c or transpose(reflect(c)) != reflect(transpose(c))):
                                raise ValueError(('invalid orbit', c))
                        if recovered & orbit:
                            raise ValueError(('overlapping orbit', row))
                        counts['representatives'] += 1
                        counts['midpoint_representatives'] += 2*t == last
                        counts['orbit_size_' + str(len(orbit))] += 1
                        recovered.update(orbit)
    fixtures = literal_rows('Clift109IntervalFixtures.lean', 'intervalFixtureRows')
    if sorted(recovered) != sorted(fixtures):
        raise ValueError('orbit union differs from fixture literals')
    return dict(**counts, recovered_rows=len(recovered), python=platform.python_version(),
                seconds=time.monotonic()-start)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
