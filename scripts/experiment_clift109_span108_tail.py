"""Measure which tail-block containment tests separate the span-108 roles."""
from collections import Counter
from itertools import permutations
import json
import platform
import time

from check_clift109_sparse827_rows import literal_rows
from clift109_box_dual import FULL, N, bits, popcount
from experiment_clift109_box import decomposition
from experiment_clift109_remainder_blocks import starts, support


def run():
    start = time.monotonic()
    dims = (1, 2, 4, 15, 28, 58)
    # The source box spans 0..108, so containment forces translation zero.
    if sum(dims) != N - 1 or popcount(support(dims)) != 64:
        raise ValueError("expected 64 distinct box points spanning the interval")
    points = FULL ^ support(dims)
    counts = Counter()
    by_role = []
    found = set()
    for axes in permutations(dims):
        u, v, w, d, e, f = axes
        if w > f:
            continue
        counts["canonical_roles"] += 1
        stages = Counter()
        for a in bits(starts(points, (u, v, d, e))):
            rest = points ^ (support((u, v, d, e)) << a)
            for x in bits(starts(rest, (u, d, e))):
                after = rest ^ (support((u, d, e)) << x)
                for y in bits(starts(after, (u, v, d))):
                    tail = after ^ (support((u, v, d)) << y)
                    # blockMomentTest gives seven times the singleton s = A3 + p.
                    seven = (sum(range(N)) - 32 * sum(dims) - 18 * a
                             - 19 * (u + d) - 14 * (v + e) - 10 * (x + y))
                    s, rem = divmod(seven, 7)
                    if rem or s < 0 or not (tail >> s) & 1:
                        continue
                    stages["moment_triples"] += 1
                    free = tail ^ (1 << s)
                    for h in bits(starts(free, (u, v))):
                        # The first rectangle origin h = A1 + p fixes both p and A3.
                        p = h - a
                        z = s - p
                        q = y - a
                        left = free ^ (support((u, v)) << h)
                        stages["first_rectangles"] += 1
                        for label, origin, shape in (
                            ("second_rectangles", z, (d, e)),
                            ("first_pairs", x + p, (u,)),
                            ("second_pairs", z + q, (d,)),
                        ):
                            if origin < 0:
                                break
                            block = support(shape) << origin
                            if left & block != block:
                                break
                            left ^= block
                            stages[label] += 1
                        else:
                            row = (*axes, 0, p, q, a, x, z)
                            if left or decomposition(row) != list(range(N)):
                                raise ValueError(row)
                            found.add(row)
        if stages:
            by_role.append(dict(roles=axes, counts=dict(stages)))
            counts.update(stages)
    expected = {r for r in literal_rows('Clift109IntervalFixtures.lean', 'intervalFixtureRows')
                if tuple(sorted(r[:6])) == dims and r[2] < r[5]}
    if expected != found:
        raise ValueError(sorted(expected ^ found))
    return dict(dimensions=dims, translation=0, counts=dict(counts), by_role=by_role,
                distinct_rows=len(found), python=platform.python_version(),
                seconds=time.monotonic() - start)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
