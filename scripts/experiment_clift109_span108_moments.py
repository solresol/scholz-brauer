"""Solve the signed span-108 tail offset from the second and third moments."""
import argparse
from collections import Counter
from itertools import permutations
import json
from math import isqrt
import platform
import time

from check_clift109_sparse827_rows import literal_rows
from clift109_box_dual import FULL, N, bits
from experiment_clift109_box import decomposition
from experiment_clift109_remainder_blocks import classify, support


def run(dims=(1, 2, 4, 15, 28, 58), t=0, *, check_bounds=False):
    started = time.monotonic()
    box = support(dims) << t
    if box & ~FULL or len(bits(box)) != 64:
        raise ValueError("invalid translated box")
    points = FULL ^ box
    counts = Counter(zero_slopes=0, undetermined_offsets=0, integral_linear_offsets=0)
    placements = Counter()
    roots = set()
    linear_rows = set()
    cubic_rows = set()
    fixtures = set()

    def recover(mask, u, v, d, e, a, x, q):
        residual = bits(mask)
        if len(residual) != 13:
            raise ValueError("invalid residual cardinality")
        left = [a, a+u, a+v, a+u+v, x, x+u]
        right = [0, d, e, d+e, q, q+d]
        s, rem = divmod(sum(residual) - sum(left) - sum(right), 7)
        if rem or s not in residual:
            return
        counts['first_moment_triples'] += 1
        # Remaining groups are left+p, shifted-p and the singleton s.
        shifted = [r+s for r in right]
        linear = 2*(sum(left) - sum(shifted))
        constant = (sum(j*j for j in left + shifted) + s*s
                    - sum(j*j for j in residual))
        # The cubic powers of p cancel between the two groups of six.
        quadratic3 = 3*(sum(left) + sum(shifted))
        linear3 = 3*(sum(j*j for j in left) - sum(j*j for j in shifted))
        constant3 = (sum(j**3 for j in left + shifted) + s**3
                     - sum(j**3 for j in residual))
        # Eliminate p^2 using the second moment.
        slope = 12*linear3 - quadratic3*linear
        intercept = 12*constant3 - quadratic3*constant
        if slope == 0:
            counts['zero_slopes'] += 1
            if intercept == 0:
                counts['undetermined_offsets'] += 1
        elif intercept % slope == 0:
            counts['integral_linear_offsets'] += 1
            p = -intercept // slope
            linear_rows.add((*axes, t, p, q, a, x, s-p))
        # Independently enumerate all integral second-moment roots.
        disc = linear*linear - 48*constant
        if disc < 0 or isqrt(disc)**2 != disc:
            return
        counts['square_discriminants'] += 1
        for numerator in sorted({-linear-isqrt(disc), -linear+isqrt(disc)}):
            p, rem = divmod(numerator, 24)
            if not rem:
                yield (p, q, a, x, s-p), slope*p + intercept == 0

    for axes in permutations(dims):
        u, v, w, d, e, f = axes
        if w > f:
            continue
        counts['canonical_roles'] += 1
        for anchors, cubic_pass in classify(points, u, v, d, e, placements, recover):
            row = (*axes, t, *anchors)
            roots.add(row)
            if cubic_pass:
                cubic_rows.add(row)
            if decomposition(row) == list(range(N)):
                fixtures.add(row)
    expected = {r for r in literal_rows('Clift109IntervalFixtures.lean', 'intervalFixtureRows')
                if tuple(sorted(r[:6])) == dims and r[6] == t and r[2] < r[5]}
    projected = linear_rows
    if check_bounds:
        # Both translated rectangles must have their extreme vertices in [0,108].
        projected = {r for r in linear_rows if
                     0 <= r[9]+r[7] < N-r[0]-r[1] and 0 <= r[11] < N-r[3]-r[4]}
    if counts["zero_slopes"] or projected != fixtures:
        raise ValueError(("linear projection mismatch", sorted(projected ^ fixtures)))
    if cubic_rows != fixtures:
        raise ValueError(sorted(cubic_rows ^ fixtures))
    if fixtures != expected:
        raise ValueError(sorted(fixtures ^ expected))
    if check_bounds:
        counts['fixture_rows'] = len(fixtures)
        counts['integer_root_rows'] = len(roots)
        return counts, sorted(linear_rows-fixtures)
    return dict(dimensions=dims, translation=t, counts=dict(counts),
                integer_root_rows=len(roots), third_moment_rows=len(cubic_rows), fixture_rows=len(fixtures),
                second_moment_only_rows=sorted(roots-fixtures), python=platform.python_version(),
                seconds=time.monotonic()-started)


def remaining():
    started = time.monotonic()
    shapes = []
    extras = []
    for k in (8, 15):
        for j in (23, 28):
            for l in (51, 58):
                dims = (1, 2, 4, k, j, l)
                if sum(dims) in (103, 108):
                    continue
                counts = Counter()
                last = (N-1-sum(dims)) // 2
                for t in range(last+1):
                    part, rejected = run(dims, t, check_bounds=True)
                    counts.update(part)
                    extras.extend(rejected)
                shapes.append(dict(dimensions=dims, max_translation=last, counts=dict(counts)))
    return dict(shapes=shapes, rejected_by_rectangle_bounds=extras,
                python=platform.python_version(), seconds=time.monotonic()-started)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--remaining', action='store_true',
                        help='test the six remaining fixture shapes with rectangle bounds')
    print(json.dumps(remaining() if parser.parse_args().remaining else run(), indent=2))
