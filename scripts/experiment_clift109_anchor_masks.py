"""Find the smallest residual vertex tests sufficient for six fixture shapes."""
from collections import Counter
from itertools import combinations, permutations, product
import json
import platform
import time

from check_clift109_sparse827_rows import literal_rows
from clift109_box_dual import FULL, N, bits
from experiment_clift109_box import decomposition
from experiment_clift109_remainder_blocks import classify, support


def minimal_tests(failures):
    # Each rejected row must miss at least one selected vertex.
    for size in range(13):
        tests = [indices for indices in combinations(range(12), size)
                 if all(sum(1 << i for i in indices) & mask for mask in failures)]
        if tests:
            return dict(size=size, count=len(tests), first=tests[0])
    raise ValueError("membership alone cannot exclude every nonfixture")


def run():
    start = time.monotonic()
    fixtures = literal_rows('Clift109IntervalFixtures.lean', 'intervalFixtureRows')
    shapes = []
    combined = set()
    for k, j, l in product((8, 15), (23, 28), (51, 58)):
        dims = (1, 2, 4, k, j, l)
        if sum(dims) in (103, 108):
            continue
        last = (108-sum(dims)) // 2
        expected = {r for r in fixtures if tuple(sorted(r[:6])) == dims
                    and r[6] <= last and r[2] < r[5]}
        found = set()
        projected = set()
        failures = set()
        roles = set()
        counts = Counter()

        def recover(mask, u, v, d, e, a, x, q):
            seven = 5886 - 64*t - 32*sum(dims) - 18*a - 19*(u+d) - 14*(v+e) - 10*(x+a+q)
            s, rem = divmod(seven, 7)
            if rem or s < 0 or not (mask >> s & 1):
                return
            counts['triples'] += 1
            roles.add((*axes, t))
            rest = mask ^ (1 << s)
            # Index 0 is compulsory here because it generates the signed offset.
            for b in bits(rest):
                p = b-a
                z = s-p
                vertices = (b, b+u, b+v, b+u+v, x+p, x+p+u,
                            z, z+d, z+e, z+d+e, z+q, z+q+d)
                # Replay the proposed four tests directly, independently of
                # the search for minimal hitting sets below.
                if all(h >= 0 and (rest >> h & 1) for h in (b+u, x+p, z, z+q)):
                    projected.add((*axes, t, p, q, a, x, z))
                missing = sum(1 << i for i, h in enumerate(vertices)
                              if h < 0 or not (rest >> h & 1))
                if missing:
                    failures.add(missing)
                else:
                    yield p, q, a, x, z

        for t in range(last+1):
            points = FULL ^ (support(dims) << t)
            for axes in permutations(dims):
                u, v, w, d, e, f = axes
                if w > f:
                    continue
                for anchors in classify(points, u, v, d, e, Counter(), recover):
                    row = (*axes, t, *anchors)
                    if decomposition(row) != list(range(N)):
                        raise ValueError(("overlap", row))
                    found.add(row)
        if found != expected:
            raise ValueError(sorted(found ^ expected))
        if projected != expected:
            raise ValueError(("four tests", sorted(projected ^ expected)))
        combined.update(failures)
        shapes.append(dict(dimensions=dims, last=last, roles=len(roles),
                           triples=counts['triples'], fixtures=len(found),
                           additional_tests=minimal_tests(failures)))
    return dict(shapes=shapes, common_tests=minimal_tests(combined),
                python=platform.python_version(), seconds=time.monotonic()-start)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
