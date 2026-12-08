"""Check the source and sink rectangle roles on the same translated box."""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import platform
import time

from clift109_box_dual import FULL, N, bits, odd_mask, popcount
from experiment_clift109_common_box import odd_runs
from experiment_clift109_outer_boxes import dimensions


def mask_placements(rest, side, step, free):
    """All rectangle dimensions and starts leaving at most three odd runs."""
    edges = rest & (rest >> side)
    placements = set()
    for width in free:
        rectangle = 1 | (1 << side) | (1 << width) | (1 << (side + width))
        for start in bits(edges & (edges >> width)):
            if popcount(odd_mask(rest ^ (rectangle << start), step)) <= 3:
                placements.add((width, start))
    return placements


def direct_placements(points, side, step, free):
    placements = set()
    for width in free:
        for start in points:
            rectangle = {start, start + side, start + width, start + side + width}
            if rectangle <= points and odd_runs(points - rectangle, step) <= 3:
                placements.add((width, start))
    return placements


def common_box_counts():
    reference = Path(__file__).resolve().parents[1] / 'results/2026-11-13-common-box.json'
    return {tuple(row['pair']): row for row in json.loads(reference.read_text())['counts']}


def check(u, d):
    """Independently replay every placement for one unordered pair."""
    started = time.monotonic()
    rows = common_box_counts()
    if (u, d) not in rows or (d, u) not in rows:
        raise ValueError('both step orders must occur in the common-box input')
    counts = Counter(dimension_lists=0, packing_boxes=0, common_boxes=0,
                     sink_boxes=0, source_boxes=0, both_boxes=0, distinct_role_boxes=0)
    for ds, support in dimensions(6, 1, N - 1):
        if u not in ds or d not in ds:
            continue
        counts['dimension_lists'] += 1
        free = [k for k in ds if k not in (u, d)]
        sums = {0}
        for k in ds:
            sums |= {x + k for x in sums}
        for t in range(N - sum(ds)):
            counts['packing_boxes'] += 1
            points = set(range(N)) - {x + t for x in sums}
            rest = FULL ^ (support << t)
            if points != set(bits(rest)) or len(points) != 45:
                raise ValueError(f'complement mismatch at {ds}, {t}')
            run_counts = [odd_runs(points, k) for k in (u, d)]
            if run_counts != [popcount(odd_mask(rest, k)) for k in (u, d)]:
                raise ValueError(f'odd-run mismatch at {ds}, {t}')
            if max(run_counts) > 7:
                continue
            counts['common_boxes'] += 1
            roles = []
            for side, step in ((u, d), (d, u)):
                placements = mask_placements(rest, side, step, free)
                if placements != direct_placements(points, side, step, free):
                    raise ValueError(f'rectangle mismatch at {ds}, {t}, {side}, {step}')
                roles.append({width for width, _ in placements})
            sink, source = roles
            counts['sink_boxes'] += bool(sink)
            counts['source_boxes'] += bool(source)
            counts['both_boxes'] += bool(sink and source)
            counts['distinct_role_boxes'] += any(v != d2 for v in sink for d2 in source)

    for pair in ((u, d), (d, u)):
        row = rows[pair]
        if (counts['packing_boxes'], counts['common_boxes']) != (
                row['packing_boxes'], row['both_odd_run_boxes']):
            raise ValueError(f'box counts disagree with independent enumeration for {pair}')
    return dict(steps=[u, d], counts=counts, python=platform.python_version(),
                seconds=time.monotonic() - started)


def scan():
    """Recount common boxes and find the pairs admitting distinct rectangle roles."""
    started = time.monotonic()
    expected = {pair: row['both_odd_run_boxes'] for pair, row in common_box_counts().items()
                if row['both_odd_run_boxes']}
    if any(expected.get((d, u)) != n for (u, d), n in expected.items()):
        raise ValueError('asymmetric common-box input')
    expected = {pair: n for pair, n in expected.items() if pair[0] < pair[1]}
    counts = Counter()
    survivors = set()
    for ds, support in dimensions(6, 1, N - 1):
        pairs = [pair for pair in combinations(ds, 2) if pair in expected]
        if not pairs:
            continue
        for t in range(N - sum(ds)):
            rest = FULL ^ (support << t)
            good = {k for k in ds if popcount(odd_mask(rest, k)) <= 7}
            for u, d in pairs:
                if u not in good or d not in good:
                    continue
                counts[u, d] += 1
                if (u, d) in survivors:
                    continue
                free = [k for k in ds if k not in (u, d)]
                sink = mask_placements(rest, u, d, free)
                source = mask_placements(rest, d, u, free)
                if any(v != d2 for v, _ in sink for d2, _ in source):
                    points = set(bits(rest))
                    if (sink != direct_placements(points, u, d, free) or
                            source != direct_placements(points, d, u, free)):
                        raise ValueError(f'positive rectangle mismatch at {ds}, {t}, {u}, {d}')
                    survivors.add((u, d))
    if counts != expected:
        raise ValueError('common-box counts differ from independent enumeration')
    exclusions = []
    for u, d in sorted(expected.keys() - survivors):
        replay = check(u, d)
        if replay['counts']['distinct_role_boxes'] != 0:
            raise ValueError(f'direct replay found compatible rectangle roles for {u}, {d}')
        exclusions.append(dict(steps=[u, d], counts=replay['counts']))
    return dict(unordered_inputs=len(expected), common_boxes=sum(counts.values()),
                replayed_exclusions=exclusions,
                retained_ordered=2 * len(survivors), python=platform.python_version(),
                seconds=time.monotonic() - started)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('steps', type=int, nargs='*',
                        help='two steps for a point-set replay, or omit to scan the common-box domain')
    args = parser.parse_args()
    if len(args.steps) not in (0, 2):
        parser.error('supply two steps or omit both')
    print(json.dumps(check(*args.steps) if args.steps else scan(), indent=2))
