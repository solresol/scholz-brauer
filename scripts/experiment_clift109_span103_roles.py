"""Measure the exact core/octet proof obligations for all roles of the span-103 shape."""
from collections import Counter, defaultdict
from itertools import permutations
import json
import platform
import time

from check_clift109_sparse827_rows import literal_rows
from clift109_box_dual import FULL, N, bits
from experiment_clift109_box import decomposition
from experiment_clift109_remainder_blocks import finish, starts, support


AXES = (1, 2, 4, 15, 23, 58)


def run():
    started = time.monotonic()
    counts = Counter()
    stages = ("no_core", "no_disjoint_octets", "no_moment_singleton", "passes_moment")
    survivors = defaultdict(list)
    found = set()
    for axes in permutations(AXES):
        u, v, w, d1, d2, d3 = axes
        if w > d3:
            continue
        for t in range((N - 1 - sum(axes)) // 2 + 1):
            points = FULL ^ (support(AXES) << t)
            counts['box_inputs'] += 1
            stage = 0
            for a in bits(starts(points, (u, v, d1, d2))):
                stage = max(stage, 1)
                rest = points ^ (support((u, v, d1, d2)) << a)
                for x in bits(starts(rest, (u, d1, d2))):
                    after_x = rest ^ (support((u, d1, d2)) << x)
                    for y in bits(starts(after_x, (u, v, d1))):
                        stage = max(stage, 2)
                        tail = after_x ^ (support((u, v, d1)) << y)
                        q = y - a
                        # Sum the singleton and the other twelve tail points.
                        z, rem = divmod(sum(bits(tail)) - (4*a + 2*x + 3*u
                                           + 2*v + 3*d1 + 2*d2 + 2*q), 7)
                        if rem or z < 0 or not (tail >> z) & 1:
                            continue
                        stage = 3
                        counts['moment_triples'] += 1
                        for anchors in finish(tail, u, v, d1, d2, a, x, q):
                            row = (*axes, t, *anchors)
                            if decomposition(row) != list(range(N)):
                                raise ValueError(row)
                            found.add(row)
            counts[stages[stage]] += 1
            if stage == 3:
                survivors[axes].append(t)
    fixtures = literal_rows('Clift109IntervalFixtures.lean', 'intervalFixtureRows')
    expected = {r for r in fixtures if tuple(sorted(r[:6])) == AXES and r[6] <= 2}
    if found != expected:
        raise ValueError(sorted(found ^ expected))
    return dict(axes=AXES, counts=counts, moment_boxes=[
        dict(roles=k, translations=v, exact_rows=sum(r[:6] == k for r in found))
        for k, v in survivors.items()],
        exact_rows=len(found), python=platform.python_version(), seconds=time.monotonic()-started)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
