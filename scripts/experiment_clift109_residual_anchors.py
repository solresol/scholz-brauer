"""Recover the signed residual anchors from the sum and least remaining point."""
from collections import Counter
from itertools import permutations
import json
import platform
import time

from check_clift109_sparse827_rows import literal_rows
from clift109_box_dual import FULL, N, bits, odd_mask, popcount
from experiment_clift109_outer_boxes import dimensions
from experiment_clift109_remainder_blocks import classify, finish


def run():
    started = time.monotonic()
    counts = Counter()
    rows = []
    directions = {(1, 51), (51, 1), (1, 58), (58, 1)}

    def recover(points, u, v, d1, d2, a1, a2, q):
        residual = bits(points)
        assert len(residual) == 13
        counts['large_placements'] += 1
        left = (a1, a1 + u, a1 + v, a1 + u + v, a2, a2 + u)
        right = (0, d1, d2, d1 + d2, q, q + d1)
        singleton, rem = divmod(sum(residual) - sum(left) - sum(right), 7)
        found = []
        if rem == 0 and singleton in residual:
            counts['singleton_pass'] += 1
            least = min(x for x in residual if x != singleton)
            offsets = {least - min(left), singleton - least + min(right)}
            counts['candidates'] += len(offsets)
            for p in sorted(offsets):
                a3 = singleton - p
                weights = [x + p for x in left] + [x + a3 for x in right]
                if sorted(weights + [singleton]) == residual:
                    found.append((p, q, a1, a2, a3))
        assert sorted(found) == sorted(finish(points, u, v, d1, d2, a1, a2, q))
        yield from found

    for ds, box in dimensions(6, 1, N - 1):
        for u, d1 in sorted(directions):
            if u not in ds or d1 not in ds:
                continue
            free = [x for x in ds if x not in (u, d1)]
            for t in range(N - sum(ds)):
                counts['ordered_boxes'] += 1
                points = FULL ^ (box << t)
                if any(popcount(odd_mask(points, x)) > 7 for x in (u, d1)):
                    continue
                for v, d2 in permutations(free, 2):
                    w, d3 = [x for x in free if x not in (v, d2)]
                    for anchors in classify(points, u, v, d1, d2, Counter(), recover):
                        rows.append((u, v, w, d1, d2, d3, t, *anchors))
    fixtures = literal_rows('Clift109IntervalFixtures.lean', 'intervalFixtureRows')
    assert sorted(rows) == sorted(fixtures) and len(set(rows)) == len(rows)
    return dict(directions=sorted(directions), **counts, fixture_matches=len(rows),
                python=platform.python_version(), seconds=time.monotonic() - started)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
