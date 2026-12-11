"""Test a union-capacity bound for the two octets after fixing the 16-block."""
from collections import Counter
from itertools import combinations
import json
import platform
import time

from clift109_box_dual import FULL, N, bits, odd_mask, popcount
from experiment_clift109_outer_boxes import dimensions
from experiment_clift109_remainder_blocks import starts, support


def occupied(anchors, dims):
    """All points occurring in at least one legal translate of this octet."""
    for step in dims:
        anchors |= anchors << step
    return anchors


def run():
    started = time.monotonic()
    counts = Counter()
    example = None
    capacities = Counter()
    forced_sizes = Counter()
    for ds, box in dimensions(6, 1, N - 1):
        if 6 not in ds or 8 not in ds:
            continue
        free = [d for d in ds if d not in (6, 8)]
        for t in range(N - sum(ds)):
            points = FULL ^ (box << t)
            if any(popcount(odd_mask(points, d)) > 7 for d in (6, 8)):
                continue
            counts['boxes'] += 1
            for v, d2 in combinations(free, 2):
                core = (6, 8, v, d2)
                for a in bits(starts(points, core)):
                    counts['core_placements'] += 1
                    rest = points ^ (support(core) << a)
                    dims = [(6, 8, v), (6, 8, d2)]
                    anchors = [starts(rest, ds8) for ds8 in dims]
                    if not all(anchors):
                        continue
                    masks = [occupied(s, ds8) for s, ds8 in zip(anchors, dims)]
                    placements = []
                    forced = []
                    for s, ds8, mask in zip(anchors, dims, masks):
                        common = rest
                        union = 0
                        translates = []
                        for b in bits(s):
                            placed = support(ds8) << b
                            translates.append(placed)
                            common &= placed
                            union |= placed
                        if union != mask:
                            raise ValueError('octet union mismatch')
                        forced.append(common)
                        placements.append(translates)
                    if any(left & right == 0 for left in placements[0] for right in placements[1]):
                        raise ValueError('disjoint octets found')
                    capacity = popcount(masks[0] | masks[1])
                    capacities[capacity] += 1
                    forced_sizes[popcount(forced[0] & forced[1])] += 1
                    if capacity >= 16 and not forced[0] & forced[1]:
                        counts['unresolved'] += 1
                        if example is None:
                            example = dict(dimensions=ds, translation=t, axes=[v, d2],
                                           core_start=a, octet_starts=[list(bits(s)) for s in anchors],
                                           union_size=capacity)
    return dict(counts=counts, first_unresolved=example, union_sizes=dict(sorted(capacities.items())),
                common_forced_sizes=dict(sorted(forced_sizes.items())),
                python=platform.python_version(), seconds=time.monotonic() - started)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
