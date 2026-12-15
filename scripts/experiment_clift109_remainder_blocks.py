"""Enumerate the normalized interval by placing its 16-, 8- and 8-point blocks first."""
from collections import Counter
from functools import lru_cache
from itertools import permutations
import hashlib
import json
from pathlib import Path
import platform
import time

from check_clift109_sparse827_rows import literal_rows
from clift109_box_dual import FULL, N, bits, odd_mask, popcount
from experiment_clift109_box import decomposition
from experiment_clift109_outer_boxes import dimensions


@lru_cache(maxsize=None)
def support(dims):
    mask = 1
    for step in dims:
        mask |= mask << step
    return mask


def starts(points, dims):
    """Every retained bit x has all its translated subset sums in points."""
    for step in dims:
        points &= points >> step
    return points


def finish(points, u, v, d1, d2, a1, a2, q):
    """The remaining five blocks have sizes 4, 2, 4, 2 and 1."""
    for rectangle in bits(starts(points, (u, v))):
        p = rectangle - a1
        if a2 + p < 0:
            continue
        rest = points ^ (support((u, v)) << rectangle)
        pair = support((u,)) << (a2 + p)
        if rest & pair != pair:
            continue
        rest ^= pair
        for a3 in bits(starts(rest, (d1, d2))):
            if a3 + q < 0 or a3 + p < 0:
                continue
            last = (support((d1, d2)) << a3) | (support((d1,)) << (a3 + q)) | (1 << (a3 + p))
            # rest has seven points. Equality also checks disjointness of the 4+2+1.
            if last == rest:
                yield p, q, a1, a2, a3


def classify(points, u, v, d1, d2, counts, complete=finish):
    """For one role assignment, recover the three large blocks and then all anchors."""
    shared = (u, d1)
    core = shared + (v, d2)
    anchors = starts(points, core)
    if not anchors:
        return
    counts['roles_with_16'] += 1
    with_octets = False
    with_disjoint_octets = False
    q_block = shared + (v,)
    a2_block = shared + (d2,)
    for a1 in bits(anchors):
        remaining = points ^ (support(core) << a1)
        if not starts(remaining, q_block):
            continue
        for a2 in bits(starts(remaining, a2_block)):
            with_octets = True
            after_a2 = remaining ^ (support(a2_block) << a2)
            for a1_plus_q in bits(starts(after_a2, q_block)):
                with_disjoint_octets = True
                remaining_thirteen = after_a2 ^ (support(q_block) << a1_plus_q)
                yield from complete(remaining_thirteen, u, v, d1, d2, a1, a2, a1_plus_q - a1)
    counts['roles_with_both_octets'] += with_octets
    counts['roles_with_disjoint_octets'] += with_disjoint_octets


def run():
    started = time.monotonic()
    counts = Counter()
    stages = {}
    solutions = []
    interval = list(range(N))
    for ds, box in dimensions(6, 1, N - 1):
        counts['sorted_dimension_lists'] += 1
        for t in range(N - sum(ds)):
            counts['translated_boxes'] += 1
            points = FULL ^ (box << t)
            good = [x for x in ds if popcount(odd_mask(points, x)) <= 7]
            for u, d1 in permutations(good, 2):
                stage = stages.setdefault((u, d1), Counter())
                stage['common_boxes'] += 1
                free = [x for x in ds if x != u and x != d1]
                for v, d2 in permutations(free, 2):
                    # w and d3 occur only in the box. The fixture convention is w < d3.
                    for anchors in classify(points, u, v, d1, d2, stage):
                        w, d3 = [x for x in free if x != v and x != d2]
                        c = (u, v, w, d1, d2, d3, t, *anchors)
                        if decomposition(c) != interval:
                            raise ValueError(f'invalid weights for {c}')
                        solutions.append(c)
                        stage['solutions'] += 1
    reference = Path(__file__).resolve().parents[1] / 'results/2026-10-18-clift109-box-exclusion.json'
    reference_bytes = reference.read_bytes()
    fixtures = sorted(map(tuple, json.loads(reference_bytes)['configurations']))
    if sorted(literal_rows('Clift109IntervalFixtures.lean', 'intervalFixtureRows')) != fixtures:
        raise ValueError('Lean interval literals differ from the saved coordinates')
    if len(solutions) != len(set(solutions)) or sorted(solutions) != fixtures:
        raise ValueError('full coordinate list differs from independent enumeration')
    keys = ['common_boxes', 'roles_with_16', 'roles_with_both_octets',
            'roles_with_disjoint_octets', 'solutions']
    report = {key: dict(total=sum(s[key] for s in stages.values()),
                        ordered_directions=sum(bool(s[key]) for s in stages.values())) for key in keys}
    special = {str(pair): dict(stages[pair]) for pair in [(7, 11), (6, 14), (6, 8)]}
    return dict(**counts, stages=report, roadmap_cases=special,
                ordered_solution_counts=[dict(steps=pair, count=s['solutions'])
                                         for pair, s in sorted(stages.items()) if s['solutions']],
                matched_coordinates=len(fixtures), reference_sha256=hashlib.sha256(reference_bytes).hexdigest(),
                python=platform.python_version(),
                seconds=time.monotonic() - started)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
