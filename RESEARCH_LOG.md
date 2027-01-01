# Research log

## 2 January 2027 Sydney — residual mask tests for signed recovery

The [exact replay](results/2027-01-02-anchor-masks.json) gives a shorter
candidate checker for the six remaining fixture shapes. For each lower
translation from 0 through floor((108−span)/2) and all 360 orders with
w < d3, place the disjoint core and octets using classify. Retain the
singleton s by the blockMomentTest formula and remove it from the 13
residual bits. For each of the 12 remaining bits b, set p = b−A1 and
z = s−p. Test membership in those same 12 bits at **b+u, A2+p, z, z+q**.
These necessary conditions give exactly the 104 canonical fixture rows.
Full decomposition independently checked equality to 0 through 108.
For span 94 the 40 role/translation entries give 120 triples and 24 rows.
Here A2+p, z+d1 and z+q alone suffice after choosing b.

For minimality within this test family, record which of the twelve
vertices in script order are missing for each rejected candidate. Search
index subsets by size for one hitting every missing set. There are twelve
minimum common choices of size four and one span-94 choice of size three.
This does not measure kernel runtime. Next prove the tests necessary
using peel_block and check fixture containment for each table entry.
No Lean coverage or exclusion follows yet. Counts 226 and 278 are unchanged.

From repository root at [c0ce858](https://github.com/solresol/scholz-brauer/tree/c0ce858f4e969afaebd5c8dd8b2a88b767533414),
run `python3 scripts/experiment_clift109_anchor_masks.py` (Python 3.12.14,
standard library and repository imports, 0.367 s, deterministic, no seed).
Reviewed the [26 December handoff](https://github.com/solresol/scholz-brauer/blob/c0ce858f4e969afaebd5c8dd8b2a88b767533414/results/2026-11-06-literature-review.md#26-december-2026-sydney-checkpoint)
on 2 January Sydney. It is a week old with no newer handoff in main.
No external claim or published chain data was used.

## 1 January 2027 Sydney — span 94 role coverage

For axes 1,2,4,8,28,51, `span94_interval_roles` proves that every interval
labelling reaches the first-moment table after reflection to the lower
translation and sorting the two box-only roles. The kernel checks all
720 permutations at each translation 0 through 7 with blockMomentTest.
The lists contain 4,4,4,0,4,8,12,4 entries respectively. In particular
`span94_translation_exclusion` rules out 3 and 11. The 40 entries are
necessary possibilities only. Next certify signed recovery and fixture
membership for their core/octet placements. The 108-doubling exclusion
remains open and the computational 226 and formal 278 counts are unchanged.

Published startup check passed. From lean/ with Lean 4.27.0 and mathlib
a3a10db0, `lake build ScholzBrauer.Clift109Span94Roles` passed (169 s
module time). A focused `lake env lean` audit importing this module and
running both new Audit.lean lines reported only propext, Classical.choice
and Quot.sound. Deterministic kernel checks use no seed. Reviewed the
[26 December handoff](https://github.com/solresol/scholz-brauer/blob/0fb433597eed9b9cbc6f4f0a16eb54a9a2bb8839/results/2026-11-06-literature-review.md#26-december-2026-sydney-checkpoint)
on 1 January. No external result or published chain data is used.

## 31 December 2026 Sydney — bounded signed recovery in Lean

The empty and full subsets of each residual rectangle force the four
endpoint inequalities below, even without axis sign assumptions.
For nonnegative u, v, d1, d2, `intervalResidualPairs_complete` proves
that any actual interval labelling retains (p,A3) after subtracting the
box and large blocks, testing singleton divisibility and membership,
and solving the signed linear equation with endpoint checks. Zero slope
uses the existing exact two-anchor search. This proves necessity only.
Full replay and all-role coverage of the six shapes remain open. Neither
the 226 computational nor the 278 formal candidate count changes.

Checked with the published startup gate, pinned Lean 4.27.0 and mathlib
a3a10db0. From lean/, `lake build ScholzBrauer.Clift109ResidualMoments`
passed (11 s module time). A focused `lake env lean` audit importing that
module and running the four Audit.lean entries from residual_linear_offset
through intervalResidualPairs_complete reported only propext, Classical.choice
and Quot.sound. Reviewed the [26 December handoff](https://github.com/solresol/scholz-brauer/blob/7c7d3a99d493966794364cb3002d22cf40c51b99/results/2026-11-06-literature-review.md#26-december-2026-sydney-checkpoint)
on 31 December. No external claim or published chain data is used.

## 30 December 2026 Sydney — four false positives in signed recovery

The linear identity alone admits spurious integral offsets. For the six
fixture shapes still awaiting all-role coverage, endpoint bounds suffice
to repair the projection computationally. Take axes 1,2,4 and one each
from {8,15}, {23,28}, {51,58}, omitting spans 103 and 108. For each
translation from 0 through floor((108−span)/2), test all 360 permutations
with w < d3. Of 14,400 role/translation inputs, the disjoint core and
octet search yields 492 triples passing the first moment and singleton
membership. None has zero slope. Of 108 integral linear solutions, four
at axes {1,2,4,8,28,51}, t=7 violate at least one of

    0 ≤ A1+p ≤ 108−u−v
    0 ≤ A3   ≤ 108−d1−d2.

These follow from the extreme vertices of the two residual rectangles
for positive axes. The remaining 104 rows equal the corresponding fixture
subset. Independently solving the quadratic then checking the cubic gives
the same rows, verified by full weight replay. This does not cover other
outer boxes or prove a new Lean exclusion. Candidate counts are unchanged.

Run `python3 scripts/experiment_clift109_span108_moments.py --remaining`
with Python 3.12.14, standard library and existing local block, box and
fixture helpers, no seed. [Output](results/2026-12-30-rectangle-bounds.json)
includes all four rejected rows and timing (0.088 s). Default replay
matches 28 December except timing. Published startup checks passed.

Read the [26 December handoff](https://github.com/solresol/scholz-brauer/blob/84d9bdb/results/2026-11-06-literature-review.md#26-december-2026-sydney-checkpoint)
and checked the [signed identity](https://github.com/solresol/scholz-brauer/blob/84d9bdb/lean/ScholzBrauer/Clift109ResidualMoments.lean)
for the actual residual and singleton A3+p against the
[block definitions](https://github.com/solresol/scholz-brauer/blob/84d9bdb/lean/ScholzBrauer/Clift109RemainderBlocks.lean)
at 84d9bdb on 30 December Sydney. No external claims or chain data used.

## 29 December 2026 Sydney — signed residual offset and span-108 cap exclusion

Lean proves the signed offset equation for the actual 13-weight residual of
any gauge coordinates. Writing the singleton as s = A3+p, the two six-weight
templates contribute with shifts +p and −p. Expanding their power sums in
the existing multiset decomposition gives the quadratic and cubic moment
equations. Eliminating the quadratic term gives (12E−DB)p + (12F−DC) = 0
with the coefficients from the 28 December experiment. The proof allows
repeated weights, arbitrary signed anchors and a zero slope.

Read the [26 December handoff](https://github.com/solresol/scholz-brauer/blob/b78311370b2471370f0732ea849d6c8ebbc3f718/results/2026-11-06-literature-review.md#26-december-2026-sydney-checkpoint)
on 29 December Sydney. The argument uses the repository's primary
[block identities](https://github.com/solresol/scholz-brauer/blob/b78311370b2471370f0732ea849d6c8ebbc3f718/lean/ScholzBrauer/Clift109RemainderBlocks.lean)
at b783113, inspected on that date. It needs no external chain data or
claim about the unrestricted conjecture. The published startup checks passed
with Lean 4.27.0 and mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.

For axes {1,2,4,15,28,58}, the existing role projection requires an exact
109-weight interval and a permutation of these six axes. It forces t=0
and eight canonical role assignments. The existing complete multiset
placement checker suffices after splitting each role by its 16-point
core origin. Four roles have eight possible core starts each and four have
four. For every one of these 48 cases the kernel checks that every returned
placement belongs to the fixture list. Exactly eight stored rows have these
canonical roles. Swapping w and d3 preserves interval weights. The existing
cap exclusion accepts this swap in the original coordinates. Hence the
selected graph admits no budget-108 labelling with this dimension multiset.
Coverage uses exact multiset placement independently of the linear identity.
The global interval coverage and cap exclusion remain open.

Primary sources inspected on 29 December Sydney at b783113 include the
[role projection](https://github.com/solresol/scholz-brauer/blob/b78311370b2471370f0732ea849d6c8ebbc3f718/lean/ScholzBrauer/Clift109Span108Roles.lean),
[placement completeness](https://github.com/solresol/scholz-brauer/blob/b78311370b2471370f0732ea849d6c8ebbc3f718/lean/ScholzBrauer/Clift109MomentPlacements.lean)
and [fixture cap theorem](https://github.com/solresol/scholz-brauer/blob/b78311370b2471370f0732ea849d6c8ebbc3f718/lean/ScholzBrauer/Clift109FixtureCaps.lean).
The first unsplit kernel evaluation reached the 12 GiB guard and was
inconclusive. The split build and audit used the guarded pinned Lake/Lean
binaries and two threads. The first successful coverage build took 272 s
for its new module. The target commands were
`lake build ScholzBrauer.Clift109ResidualMoments ScholzBrauer.Clift109Span108Coverage`
and `lake env lean .Audit29.lean`, with the latter importing those two
modules and checking the four new public theorems with `#print axioms`.
Their dependencies are confined to propext, Classical.choice and Quot.sound.
No random seed or new external data was used.

## 28 December 2026 Sydney — linear recovery of the span-108 tail

At translation zero with axes {1,2,4,15,28,58}, the second and third
residual moments together determine the signed offset without scanning
rectangle starts. This is a bounded computational result for this shape.

For core and octet starts a, x and a+q, write L = [a,a+u,a+v,a+u+v,x,x+u]
and R = [0,d,d2,d+d2,q,q+d], where d = d1. With singleton s = A3+p,
the 13 residual weights are L+p, (R+s)−p and s (elementwise shifts).
The first moment fixes s. Match the second and third power sums to those
of the actual complement. The resulting equations are
12p² + Bp + C = 0 and Dp² + Ep + F = 0. The two six-element groups have
opposite shifts, so their cubic terms cancel. Subtracting D times the
first equation from 12 times the second yields
(12E−DB)p + (12F−DC) = 0.

Across all 360 orderings with w<d3, the existing core/octet classifier
places disjoint blocks within 0..108. Exactly 32 triples admit the forced
singleton in the residual. The linear slope is nonzero at all 32. Only
eight have an integral solution. Their full signed coordinates agree as
a set with the eight fixture literals for these ordered axes, and all eight
replay to the exact interval. Independent integer discriminant evaluation
of the second-moment equation alone yields 16 rows, eight spurious.
The [result](results/2026-12-28-span108-moments.json) lists these false
positives. No bound on p, random seed or numerical approximation is used.

Ran `python3 scripts/experiment_clift109_span108_moments.py` with Python
3.12.14, standard library and the repository's exact mask, decomposition
and fixture readers (0.0034 s). Startup checks passed for the published
environment with the existing pins. Reviewed the
[26 December handoff](https://github.com/solresol/scholz-brauer/blob/21725c102e6f0ae6cf7adfcdb2c7e0b1eb6f9386/results/2026-11-06-literature-review.md#26-december-2026-sydney-checkpoint)
and inspected the primary
[remainder identity](https://github.com/solresol/scholz-brauer/blob/21725c102e6f0ae6cf7adfcdb2c7e0b1eb6f9386/lean/ScholzBrauer/Clift109RemainderBlocks.lean)
and [role projection](https://github.com/solresol/scholz-brauer/blob/21725c102e6f0ae6cf7adfcdb2c7e0b1eb6f9386/lean/ScholzBrauer/Clift109Span108Roles.lean)
at 21725c1 on 28 December Sydney. The complement identity assumes exact
interval equality. The projection additionally requires a permutation of
the specified axes. No external theorem, counterexample claim or published
chain data enters this experiment. The linear identity and eight-row
coverage still require Lean certification before applying the fixture cap
theorem in the original roles. The formal 228-pair domain is unchanged.

## 2026-12-26 UTC / 27 December Sydney — span-108 role projection and residual rectangles

The shape is {1,2,4,15,28,58} in Clift's selected 109 graph. The first
and reflected interval translations are both nonnegative and sum to zero.
At translation zero, `span108_interval_roles` applies the existing necessary
block moment test to all 720 permutations. Sorting just w and d3 in the
conclusion gives the eight explicit canonical roles in `span108MomentRoles`.
The hypothesis allows arbitrary signed anchors. This projection alone
does not exclude any of the eight assignments.

The [tail replay](results/2026-12-27-span108-tail.json) tests a smaller
remaining proof obligation than full anchor enumeration. For every canonical
ordering (w<d3), it places the core and two octets disjointly in 0..108.
Their starts (a,x,y) determine the singleton s by the existing first-moment
identity. Remove s before testing a translated {u,v} rectangle. Each viable
rectangle origin h forces p=h−a and A3=s−p. Remove the rectangle and test
the {d1,d2} rectangle at A3. Across 360 orderings, 32 moment-compatible
triples give 20 first-rectangle placements in four roles. Just eight placements
in two roles admit the second rectangle. Both remaining pairs fit at their
forced starts in all eight cases. Exact weight replay and literal fixture
set equality agree. No arbitrary search cutoff or random seed was used.
The rectangle counts are executable evidence. The next Lean obligation is
to certify this tail reduction and apply fixture cap exclusion in the
original roles. The graph-wide minimum 109 remains computational and the
formal 228 ordered-pair domain is unchanged.

Ran `python3 scripts/experiment_clift109_span108_tail.py` with Python
3.12.14. The JSON records enumeration time. Reviewed the [26 December
literature handoff](https://github.com/solresol/scholz-brauer/blob/94fc1de76cddb76cc354d9ebd080648b8aa7eb80/results/2026-11-06-literature-review.md#26-december-2026-sydney-checkpoint)
on 27 December Sydney. The separate counterexample claim was not used or
independently validated. No published chain data or outside result enters
the argument. The primary [block-moment theorem](https://github.com/solresol/scholz-brauer/blob/94fc1de76cddb76cc354d9ebd080648b8aa7eb80/lean/ScholzBrauer/Clift109BlockMoment.lean)
requires natural axes, a natural translation and exact interval equality.
The [small remainder decomposition](https://github.com/solresol/scholz-brauer/blob/94fc1de76cddb76cc354d9ebd080648b8aa7eb80/lean/ScholzBrauer/Clift109RemainderBlocks.lean)
supplies the signed block origins. Both were inspected at 94fc1de on the
same date. The published startup gate passed with Lean 4.27.0 and mathlib
a3a10db0e9d66acbebf76c5e6a135066525ac900.

The first full build hit the published 12 GiB process-group guard while
compiling pre-existing prerequisites together. With the same limits, the
guarded `lake build ScholzBrauer.Clift109Span108Roles` passed (18 s for
the new module). Built `ScholzBrauer.Clift109ProjectionBlocks` and
`ScholzBrauer.Clift109RectangleCases` sequentially, then `lake build`
passed all 1,215 jobs. The full
`python3 scripts/verify_integration.py --output .git/sunday-integration.json`
passed 33 commands in 441.60 s, including 432 fixture intervals across
96 box inputs. The axiom audit passed all 597 declarations. The new
theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

## 2026-12-25 UTC / 26 December Sydney — all roles of the {1,2,4,15,23,58} shape

Lean excludes this entire dimension multiset from a budget-108 labelling
of Clift's selected 109 graph. The hypothesis specifies the axes by
permutation. It leaves the translation, five signed anchors, graph roles
and natural cap allocation unrestricted. This closes yesterday's 1,076
canonical lower-half inputs. Other dimension multisets still need coverage.
The formal necessary domain has 228 ordered step pairs. The graph-wide
minimum of 109 doublings remains an exact computational result.

`blockMomentTest_complete` applies to any six natural axes and natural
translation that admit an interval. It places the actual 16-, 8- and
8-point blocks in successive residual masks. The box complement has sum
`109·108/2 − 64t − 32·(sum of the six axes)`. Once the three starts are
fixed, the existing first-moment identity determines seven times the
singleton. The proof requires that this is a nonnegative multiple of seven
and that the singleton's bit remains after all three removals. It reuses
the block-removal and marked-start lemmas from the {6,8} exclusion.

For {1,2,4,15,23,58}, the kernel checked the necessary projection over all
720 permutations at each of t=0,1,2, including both orders of w and d3.
Only the four previously classified canonical inputs or their w/d3 swaps
can admit an interval, all at t=0. The two crossed assignments are
impossible. The others reach fixtures. Reflection transfers coverage to
t=3,4,5 and returns the fixture in the original roles for
`interval_fixture_caps_excluded`. The computation uses mathlib's
structurally recursive `List.permutations'` and its membership theorem.
The initial `List.permutations` expression did not reduce in the kernel.

The published startup check passed on the clean fast-forward from c7a9a07
to 542ef87. Lean 4.27.0 and mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900` matched the recorded pins.
The guarded `lake build ScholzBrauer.Clift109Span103Roles` passed 1,158
jobs in 23.03 s, including 20 s for the new module. The full `lake build`
passed 1,214 jobs. Sequential preparation and the full build took
3,072.65 s under the published two-thread and 12 GiB settings.
The integration verifier passed all 33 commands in 402.13 s, including
the 216-row reconstruction, fixture replay and `lake env lean Audit.lean`.
All 596 declarations passed the axiom allowlist. The six added audit
entries use only `propext`, `Classical.choice` and `Quot.sound`.
The command was `python3 scripts/verify_integration.py --output .git/integration.json`.

The 12 December literature handoff linked from TODO.md was stale. Read
the primary block identities, mask lemmas, reflection theorem, role
classifications and fixture cap hypotheses at the verified base on
26 December Sydney. The proof uses the project's interval decomposition
and fixture data and needs no external theorem or published chain list.
[Lean source at 542ef87](https://github.com/solresol/scholz-brauer/tree/542ef8707fdc45092531c59b7371f82c347ae1c8/lean/ScholzBrauer)
and [12 December handoff](https://github.com/solresol/scholz-brauer/blob/542ef8707fdc45092531c59b7371f82c347ae1c8/results/2026-11-06-literature-review.md#12-december-2026-sydney-checkpoint).

For the next shape, {1,2,4,15,28,58}, the span is 108 and only t=0 fits.
An exact Python replay of all 360 assignments with w<d3 rejected 240 at
core containment, 96 at disjoint octets and 16 at the singleton test.
Eight assignments passed the moment test. Exact completion returned four
rows for (1,2,4,58,28,15), four for its transpose and zero for the other
six. The replay checked equality with the restricted fixture literals.
These are computational counts. The next obligation is kernel coverage
of these eight assignments and exact classification of their completions.
[Replay output](results/2026-12-26-span108-roles.json).

Both deterministic replays used Python 3.12.14, standard-library and
repository code, with no random seed. Replaying the existing span-103
experiment took 0.0073 s. The span-108 replay took 0.00465 s.
Run from the repository root with the following commands.

```sh
python3 scripts/experiment_clift109_span103_roles.py
PYTHONPATH=scripts python3 - <<'PY'
import json
import experiment_clift109_span103_roles as r

r.AXES = (1, 2, 4, 15, 28, 58)
print(json.dumps(r.run(), indent=2))
PY
```

## 2026-12-24 UTC / 25 December Sydney — transposition of the span-103 classifications

Lean proves closure of the 216 interval fixture rows under `transposeInterval`.
Transposing the signed coordinates sends an interval at ordered axes
`(58,23,4,1,2,15)` to the previously classified `(1,2,4,58,23,15)` box.
Involutivity and closure return the result to the original graph roles.
The coverage includes every translation and the w/d3 exchange. For the
crossed assignment `(1,23,4,58,2,15)` and its transpose
`(58,2,4,1,23,15)`, reflection sends t=5 to t=0. Both endpoints are
excluded for both w/d3 orders and all five signed anchors.

This classifies the four inputs retained by the previous computational
first-moment projection. The next obligation is a completeness proof for
that projection on the remaining 1,076 canonical lower-half inputs.
The formal domain remains 228 ordered pairs. The selected-graph minimum
of 109 remains an exact computational result.

The startup gate passed with Lean 4.27.0 and mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900`. The guarded
`lake build ScholzBrauer.Clift109Span103Transpose` passed (1,154 jobs,
12 s for the new module). An initial elaboration timeout in the endpoint
proof was resolved by supplying the transformed coordinates explicitly.
Two full-build attempts hit the 12 GiB process-group guard while compiling
existing modules concurrently. Building the outstanding modules sequentially
under the same guard allowed `lake build` to pass all 1,211 jobs.
`python3 scripts/verify_integration.py --output .git/integration.json`
passed in 192.48 s, including the fixture replay and the axiom audit of 590
declarations. The three new public results use only the standard axioms
`propext`, `Quot.sound` and, for the two classification results,
`Classical.choice`.

Read the fixture literals, the two direct classifications, the symmetry
identities and their actual interval hypotheses at
[79c936b](https://github.com/solresol/scholz-brauer/tree/79c936b0aa2a11050f112869d6b2e7228494b50d/lean/ScholzBrauer)
on 25 December Sydney. The linked 12 December literature handoff is stale.
This proof uses no external theorem or published chain data.

## 2026-12-23 UTC / 24 December Sydney — crossed roles in the span-103 shape

Lean proves `span103_crossed_zero_no_interval` for axes
`(u,v,w,d1,d2,d3)=(1,23,4,58,2,15)`, translation zero and all five signed
anchors. The complete core-origin list is 8,9,10,11. For each origin the
existing moment placement checker returns the empty list by kernel reduction.
Its completeness transfers this finite check to every interval at that box.
The normalized interval necessity thus rules out budget 108 there.

Bounded exact experiment: run
`python3 scripts/experiment_clift109_span103_roles.py` (Python 3.12.14,
standard library and repository modules, deterministic, 0.0054 s). With
axes 1,2,4,15,23,58, enumerate every permutation with w<d3 and every t=0,1,2,
without an odd-run prefilter. Of 1,080 inputs, 744 lack a contained core,
320 more lack two disjoint octets after the core, and 12 more fail the
singleton first-moment test. The four remaining inputs are all at t=0,
with 24 surviving core/octet triples in total. Exact completion returns
4,0,0,4 rows respectively in the order in
[the report](results/2026-12-24-span103-roles.json), exactly the restricted
fixture literals. As a cross-check, using `classify` without moment
filtering on all 720 permutations and all six translations recovered
32 distinct rows in 0.015 s, exactly the fixtures and their w/d3 swaps
at these axes. This projection and its stage counts are computational.

Startup checks passed. Base main 2bd5e7a; Lean 4.27.0, pinned mathlib
a3a10db0e9d66acbebf76c5e6a135066525ac900. Under the published resource
guard, `lake build ScholzBrauer.Clift109Span103Crossed` passed 1,096 jobs
(new module 25 s). A targeted `lake env lean` audit reported propext,
Classical.choice and Quot.sound. No full integration replay. The first build
needed explicit simplification of the numerical axis projections.

Reviewed the 12 December literature handoff. It is older than a week;
no later handoff was linked. No external theorem or published chain data
was used. Definitions, checker hypotheses and fixture data were read from
[the base revision](https://github.com/solresol/scholz-brauer/tree/2bd5e7a5067989135dbe542a1693aac7d5098de5)
on 24 December Sydney. Next: certify the staged projection and transport
the direct cases to their transposes. The formal domain remains 228 ordered
pairs. The selected-graph minimum of 109 remains computational.

## 2026-12-22 UTC / 23 December Sydney — full translation coverage at one span-103 box

Lean proves `span103_fixture_coverage` for ordered axes
`(u,v,w,d1,d2,d3)=(1,2,4,58,23,15)` and their w/d3 exchange.
The five signed anchors and translation are unrestricted in the statement.
Membership of the box origin in the interval gives t ≥ 0. Reflection
pairs t with 5−t, so the lower translations are exactly the candidates
0, 1 and 2. At each, Lean computes the four possible core origins
8+t through 11+t. At each of these twelve inputs ordinary kernel
reduction checks that every output of the complete moment placement
checker is a fixture. Reflection and the box-only exchange transport
the result back to the original roles for the existing fixture cap theorem.

Independent exact replay used Python 3.12, no seed. For t=0,…,5, call
`classify(FULL ^ (support((1,2,4,58,23,15)) << t),1,2,58,23,Counter())`
from `scripts/experiment_clift109_remainder_blocks.py`. Prepend the six axes
and t to each returned anchor tuple. The counts were 4,0,0,0,0,4.
All eight decompositions gave 0,…,108 and their set matched the fixture
literals restricted to these ordered axes (0.002 s or less in process).

The full published startup check passed. Base main was 438c474;
Lean 4.27.0, mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.
Under the published resource guard, `lake build ScholzBrauer.Clift109Span103`
completed 1,102 jobs with the new module taking 60 s. The first attempt
timed out in tactic simplification after the finite checks; explicit
rewrites fixed it. A targeted `lake env lean` audit imported the new
module and printed the theorem's axioms: propext, Classical.choice,
Quot.sound. The full integration suite was not replayed for this slice.

The 12 December weekly handoff in TODO was reviewed. The full weekly
review output was unavailable. No external mathematical result was used.
The optional (8,27) branch is already closed by
`sparse827_interval_excluded`. The new proof covers two assignments in
one six-axis family. All other assignments still require coverage unless
separately certified. The domain remains at 228 ordered step pairs;
the exact selected-graph minimum of 109 remains computational.

## 2026-12-21 UTC / 22 December Sydney — interval reflection in Lean

For arbitrary signed gauge coordinates on the selected 109 graph,
`coordinateWeights_reflect` maps the entire weight multiset by `x ↦ 108 - x`.
Complementing the selected axes of a translated subset-sum block of span S
takes its start a to 108 − S − a. Applying this identity to the common box
and the eight remainder blocks gives the result with multiplicities.
Reflection is an involution and commutes with exchanging w and d3.

Lean checks closure on all 216 fixture literals by ordinary `decide`.
`interval_lower_translation` now permits checking the smaller of t and
108 − (u+v+w+d1+d2+d3) − t, including their midpoint. A fixture obtained
there, in either box-only assignment, transports back to the original
coordinates, where the existing cap exclusion applies. No cap inequalities
are required of the reflected coordinates. Exhaustiveness over the remaining
outer inputs is open; the formal domain still has 228 ordered step pairs.

Primary repository sources read 21 December UTC at d90f1e2:
[reflection formulas](https://github.com/solresol/scholz-brauer/blob/d90f1e2e12690e87e5269be04a68b16a86ae705d/scripts/experiment_clift109_reflected_boxes.py),
[block decomposition](https://github.com/solresol/scholz-brauer/blob/d90f1e2e12690e87e5269be04a68b16a86ae705d/lean/ScholzBrauer/Clift109RemainderBlocks.lean),
and [fixture literals](https://github.com/solresol/scholz-brauer/blob/d90f1e2e12690e87e5269be04a68b16a86ae705d/lean/ScholzBrauer/Clift109IntervalFixtures.lean).
The latest literature handoff is still the 12 December Sydney checkpoint.
This proof uses no external theorem from the handoff or published chain data.

Verification used Lean 4.27.0 and mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.
The reflection module built in 20 s. Two overlapping-build attempts reached
the 12 GiB group limit. Building the expensive existing certificate modules
sequentially under that limit allowed `lake build` to finish all 1,208 jobs.
`python3 scripts/verify_integration.py --output lean/.lake/reflection-integration.json`
passed all 33 commands in 290.52 s. Its `lake env lean Audit.lean` run
checked 585 declarations, including the six new ones, in 35.87 s using
only the permitted standard axioms.

## 2026-12-20 UTC / 21 December Sydney — joint symmetry on the fixture directions

On the selected Clift 109 graph, 54 canonical rows suffice to generate the 216
saved interval tuples by transposition and translation reflection. The exact
search starts with every dissociated sorted positive six-axis list of sum at
most 108 containing (1,51) or (1,58). It tests 4,423 lower-half translated
boxes, including midpoints. Both odd-run bounds retain 2,270. For each box it
tries all twelve ordered choices of v,d2 and keeps w < d3. Exact placement
returns 60 rows. At a midpoint, keeping the lexicographically smaller of a row
and its reflection selects six representatives from twelve midpoint rows.
The resulting 54 four-element orbits are disjoint. Their union agrees exactly
with the Lean fixture literals. For every member the run checked all 109
weights, both involutions and commutation. This is finite computational
evidence on the four fixture directions. It does not certify outer coverage
in Lean or reduce the 228-pair formal domain.

Command: `python3 scripts/experiment_clift109_fixture_orbits.py`, Python
3.12.14, standard library, deterministic with no seed, 5.93 s.
[Recorded counts](results/2026-12-21-fixture-orbits.json).
The published startup checks passed. Primary sources accessed 20 December UTC
at main 65e9302: [transposition, including its unconditional weight identity](https://github.com/solresol/scholz-brauer/blob/65e930251ffeba8873bc28ad3c6f60ced97f0967/lean/ScholzBrauer/Clift109IntervalTranspose.lean),
[translation reflection](https://github.com/solresol/scholz-brauer/blob/65e930251ffeba8873bc28ad3c6f60ced97f0967/scripts/experiment_clift109_reflected_boxes.py)
and [fixture literals](https://github.com/solresol/scholz-brauer/blob/65e930251ffeba8873bc28ad3c6f60ced97f0967/lean/ScholzBrauer/Clift109IntervalFixtures.lean).
The latest weekly handoff on main was still the 12 December checkpoint.
No external theorem or published chain data enters this check.

## 2026-12-19 UTC / 20 December Sydney — translation reflection for interval coverage

The outer checker currently treats translations independently. On the four
ordered directions containing fixtures, checking just the lower translation
from each reflected pair recovers the entire saved list. This includes boxes
absent from the fixture list. Midpoint translations must be included.

For the interval 0..108 put D=d1+d2. Keep all six dimensions and replace
(t,p,q,A1,A2,A3) by (108−sum(dimensions)−t, D−p, d2−q,
108−u−v−D−A1, 108−u−D−A2, 108−D−A3). The formula comes from the actual
multiset factors: reflection about D/2 sends each subset sum of d1,d2 to
its complementary subset sum, p to D−p, and the q,q+d1 pair to the pair
starting at d2−q. Complementing the u,v factors on the 28-block and the u
factor on the 10-block gives the displayed anchor shifts; the seven-block
uses only the reflected terminal offsets. The box uses complementary subsets
of all six axes. Applying the coordinate substitution twice restores every
input. This argument concerns interval weights; the original cap readout
must still be applied in the original roles.

**Exact replay.** Starting from all dissociated positive six-axis lists of
sum at most 108, retain (u,d1)=(1,51),(51,1),(1,58),(58,1). Write
L=108−sum(dimensions). Of 16,674 ordered box/translation inputs before
free-role assignment, the run tested 8,846 with 0≤t≤floor(L/2). Both odd-run
bounds retained 4,540. For each, enumerate the twelve ordered choices of
v,d2, put w<d3, and reuse the exact disjoint-block and residual checker.
There were 120 direct rows, including 24 at midpoint translations. Closing
under reflection produced exactly the 216 distinct canonical fixture
tuples. The script checked all 109 reflected weights and involution on
each direct output. This is a computational replay, not kernel coverage.
No step-pair count or cap theorem changes.

Command: `python3 scripts/experiment_clift109_reflected_boxes.py`. Python
3.12.14, standard library, no random seed, 3.38 seconds.
[Output](results/2026-12-20-reflected-boxes.json).
Primary sources inspected 19 December UTC at
[7eb38f5, normalized weight factors](https://github.com/solresol/scholz-brauer/blob/7eb38f5f707fab1fec9c0f42d2543e15a82a18e3/lean/ScholzBrauer/Clift109Normalize.lean)
and [exact placement checker](https://github.com/solresol/scholz-brauer/blob/7eb38f5f707fab1fec9c0f42d2543e15a82a18e3/scripts/experiment_clift109_remainder_blocks.py).
The published startup gate passed. The latest weekly handoff on main
was still the [12 December checkpoint](results/2026-11-06-literature-review.md#12-december-2026-sydney-checkpoint).
No external theorem or published chain data enters this replay.
Next: prove the weight reflection and fixture closure in Lean, then
transport lower-half interval coverage to all translations before cap dispatch.

## 2026-12-18 UTC / 19 December Sydney — fixed-box interval placement and cap exclusion at translation five

At fixed box roles and translation, the Lean checker enumerates the admissible
16-point core origins. For each core it tests up to eleven singleton values
in a single residue class,
scans the first octet origin and tests the forced second origin against the
other octet's allowed starts. The residual checker recovers p and A3. Final
multiset equality detects overlap or an out-of-range weight even when
truncated subtraction erased an excess occurrence. Soundness is unconditional.
Completeness requires the interval equation and nonnegative u, v, d1, d2.
The seven box inputs determine the list independently of the five input anchors.

For (u,v,w,d1,d2,d3,t) = (1,2,4,51,23,8,5), the kernel checked that the
complete list of core origins is [0,1,21,22,23,24]. At each origin every
interval output belongs to the cap-excluded fixture list. Together with
normalization and the existing cap theorem, this rules out an original
budget-108 labelling at these box inputs and at their w/d3 exchange, with
arbitrary signed anchors. This extends the earlier translation-zero result.
The (1,51) ordered step pair elsewhere is still open.

For every one of the 216 listed rows the kernel checked the interval equation
and the four axis signs in batches of twelve. Completeness then puts the row
in the checker output for its box. Weight invariance under exchange of w and
d3 gives the same conclusion for the swapped row. This proves witness
recovery for all rows. It does not require the converse for the other boxes.

A separate executable Lean comparison ran the new checker on every one
of the 48 distinct saved box inputs, then on their 48 swaps. It compared
the distinct full output tuples to the fixture rows per box, with no
fixture anchors supplied. The two lists agree up to permutation at all
96 inputs, giving 432 distinct intervals (216 in each role order).
The bounds are core and octet origins 0 through 108 and singleton
quotients 0 through 10. From `lean/`, `lake env lean FixtureCoreReplay.lean`
took 6.17 s including guarded runner startup, with Lean 4.27.0, mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900`, two threads and no random seed.

The guarded `lake build ScholzBrauer.Clift109MomentFixtures` kernel-checked
the fixture module in 271 s. The full `lake build` passed 1,207 jobs.
`python3 scripts/verify_integration.py --output .integration.json` passed
33 commands in 321.40 s, including the graph certificate checks and
`lake env lean Audit.lean`. All 579 declarations passed the axiom allowlist;
the nine new entries use only propext, Classical.choice and Quot.sound.

The published startup check passed. Read the [12 December handoff](results/2026-11-06-literature-review.md#12-december-2026-sydney-checkpoint);
no 19 December checkpoint was present at live main. No external literature
theorem or published chain data enters this increment. Primary inputs inspected
18 December UTC at revision `8ef5c01` were the
[moment and residual hypotheses](https://github.com/solresol/scholz-brauer/blob/8ef5c0160a2debe445b6f6cdc12737eeac20b5b2/lean/ScholzBrauer/Clift109RemainderBlocks.lean),
[fixture coordinates](https://github.com/solresol/scholz-brauer/blob/8ef5c0160a2debe445b6f6cdc12737eeac20b5b2/lean/ScholzBrauer/Clift109IntervalFixtures.lean)
and [original-role cap theorem](https://github.com/solresol/scholz-brauer/blob/8ef5c0160a2debe445b6f6cdc12737eeac20b5b2/lean/ScholzBrauer/Clift109FixtureCaps.lean).
The next obligation is converse coverage on the remaining outer box inputs,
including inputs absent from the fixtures. The formal necessary domain still
has 228 ordered pairs. The fixed graph's previously computed minimum is 109.

## 2026-12-17 UTC / 18 December Sydney — forcing the second octet start

For a normalized interval, fix the common box, the roles and the 16-block
origin A1. Let T be the sum of the box complement and put
M = T − 18A1 − 19(u+d1) − 14(v+d2). The new Lean identity is
M = 10(x+y) + 7s, where x=A2 and y=A1+q are the two octet origins and
s=A3+p is the actual singleton. Thus s ≡ 3M (mod 10), and
y = (M−7s)/10 − x. The interval bounds give eleven possible quotients
0 through 10 for s, irrespective of the signs of q,p,A3. The theorem
`interval_octet_start_choices` uses only the interval premise. For each
core origin the checker may now scan one octet start, compute the second,
and check the blocks and singleton for containment and disjointness.

On the four ordered directions (1,51), (51,1), (1,58), (58,1), the bounded
replay checked the exact set of (s,x,y) for **each** of 117,532 role/core
placements. The comparison enumerated disjoint octets without a moment
filter, then tested the residual sum and membership on its thirteen points.
There were 66,764 disjoint placements and both algorithms retained the same
1,988 triples counted across cores. This checks the search transformation;
it supplies no new pair removal. The 228-pair formal domain remains open.

Command: `python3 scripts/experiment_clift109_octet_moment.py`, Python 3.12.14
standard library, 5.80 s, no seed. All six positive dissociated dimensions of
span ≤108 containing the prescribed directions, translations 0 through
108−span, both odd-run counts ≤7, every ordered choice of v,d2 and every
core start were included; w,d3 are unused except in the symmetric common box.
The published startup gate passed. The pinned Lean 4.27.0 module build
(`lake build ScholzBrauer.Clift109RemainderBlocks`) passed all 1094 jobs,
and the three new audit entries reported propext, Classical.choice and
Quot.sound only.

Reviewed the 12 December weekly handoff. This run uses the primary
[block definitions and residual identity at 5fd5140](https://github.com/solresol/scholz-brauer/blob/5fd514059227c6907e3cf5cd70433d204218c0d6/lean/ScholzBrauer/Clift109RemainderBlocks.lean)
and [disjoint-start reference at the same revision](https://github.com/solresol/scholz-brauer/blob/5fd514059227c6907e3cf5cd70433d204218c0d6/scripts/experiment_clift109_remainder_blocks.py),
inspected 17 December UTC. No literature theorem or published chain data
enters the calculation. Next integrate the forced octet starts into a
complete placement checker and discharge coverage of the 216 fixtures up
to w/d3 exchange.

## 2026-12-16 UTC / 17 December Sydney — kernel recovery of both residual anchors

For a normalized interval on Clift's selected 109 graph, subtract the common box
and the three actual large blocks (16+8+8) as multisets. The resulting 13
weights determine at most two candidates for the signed pair (p,A3).
`interval_residualAnchorPairs` proves that the executable checker returns the
actual pair. Its soundness theorem proves that each returned pair reconstructs
the entire supplied residual with multiplicities.

Writing R for the residual, subtract
4A1 + 2A2 + 3u + 2v + 3d1 + 2d2 + 2q from its sum. The result is
exactly 7s with s = A3+p. Erase one occurrence of s. When u,v,d1,d2 are
nonnegative, the least remaining point m is the smaller of the two translated
template minima. Hence p is either m − min(A1,A2) or s − m + min(0,q).
Set A3 = s − p and test the exact multiset for both candidates. Signed
translations and repeated values require no extra hypotheses. This proof
covers all normalized placements satisfying the interval premise, independently
of which step directions were sampled in the prior experiment.

The published startup check passed. The proof used Lean 4.27.0 and the
unchanged manifest (mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900).
`lake build ScholzBrauer.Clift109RemainderBlocks` succeeded and all five
new audit entries depended only on propext, Classical.choice and Quot.sound.
The 12 December weekly literature handoff was reviewed. The primary inputs
inspected 16 December UTC were the [formal residual decomposition](https://github.com/solresol/scholz-brauer/blob/5188fe4be3dd2a70fcea4bc672f24611ec301a4c/lean/ScholzBrauer/Clift109RemainderBlocks.lean)
and the [bounded Python reconstruction](https://github.com/solresol/scholz-brauer/blob/5188fe4be3dd2a70fcea4bc672f24611ec301a4c/scripts/experiment_clift109_residual_anchors.py).
The proof needs no published chain data or external classification.

Next enumerate all legal large-block starts on the remaining directions,
recover q and A2 from the octets, and dispatch the checker outputs to the
216 fixtures up to w/d3 exchange. The formal necessary domain still has
228 ordered pairs. Excluding all 108-doubling labellings remains open.

## 2026-12-15 UTC / 16 December Sydney — recovering the residual singleton

After disjoint placement of the 16+8+8 blocks, the 13-point residual
multiset R has the form (L+p) + (D+A3) + {s}, where s = p+A3 and
addition between blocks denotes multiset union. The fixed six-entry
templates are L = [A1,A1+u,A1+v,A1+u+v,A2,A2+u] and
D = [0,d1,d2,d1+d2,q,q+d1]. Hence sum(R)-sum(L)-sum(D) = 7s.
Reject a nonintegral quotient or a quotient absent from R. Remove the
singleton once and take m, the minimum of the other twelve points.
Either p = m-min(L) or p = s-m+min(D), since one translated template
attains m. For each distinct candidate set A3 = s-p and compare the
entire reconstructed multiset with R. This needs no scan over anchors
and permits negative offsets. The argument assumes an actual disjoint
placement and alone supplies no coverage of the large blocks.

The deterministic Python experiment tested every ordered large-block
placement for (1,51), (51,1), (1,58), (58,1) after both odd-run bounds.
It enumerated dissociated six-axis boxes of span at most 108, all
translations 0 through 108 minus span, and every ordered choice of
v,d2 among the other four axes (w<d3). Of 16,674 ordered translated
boxes before run filtering, the block search produced 66,764 placements.
The singleton test kept 1,988, giving 3,976 candidate anchor pairs.
Exact multiset equality recovered all 216 distinct Lean fixtures.
Every placement, including each empty output, agreed with the prior
exhaustive residual-anchor checker. These four directions were chosen
from the earlier computational classification. This test does not
establish exclusion of other directions or change the formal domain.

Run `timeout 300 python3 scripts/experiment_clift109_residual_anchors.py`
from the repository root (Python 3.12.14, standard library and existing
repository modules, 4.88 s, no seed). See the
[recorded counts](results/2026-12-15-residual-anchors.json).
The original all-direction classifier also reproduced every field of its
10 December report except elapsed time (42.11 s with
`timeout 120 python3 scripts/experiment_clift109_remainder_blocks.py`).
The published startup gate passed. The 12 December literature handoff
was reviewed. No published chain table or external theorem is required.
Primary sources inspected 15 December UTC at revision a79b334 were the
[small-block multiset definition](https://github.com/solresol/scholz-brauer/blob/a79b334eacc8c96ad76754b012f53c90cb67d35d/lean/ScholzBrauer/Clift109RemainderBlocks.lean)
and the [independent residual scan](https://github.com/solresol/scholz-brauer/blob/a79b334eacc8c96ad76754b012f53c90cb67d35d/scripts/experiment_clift109_remainder_blocks.py).
Next prove the singleton and minimum identities in Lean and dispatch
the two candidates by exact multiset equality.

## 2026-12-14 UTC — kernel exclusion of both orders of {6,8}

A normalized interval on Clift's selected 109 graph cannot have steps
`(u,d1) = (6,8)` or `(8,6)`. The proof takes the actual three large blocks
from the multiset decomposition. The absence of repeated weights lets us
remove the box, the 16-point core, and the first octet in order by XOR.
At each removal the residual bit mask represents exactly the remaining
multiset. Consequently the actual anchors are marked by `blockStarts`,
including the second octet after both preceding blocks have been removed.

For fixed steps 6 and 8 the four sorted free axes have total at most 94.
For each prefix x,y, the checker extends the suffix with `freeDimensions`
and tests all translations from 0 through 94 minus the free-axis sum.
It uses both existing independent-set obstructions at capacity 26. On
every surviving row it tests every ordered pair of distinct free axes
in the two octet roles. The other two roles affect only the common box.
The proof routes every actual projected row into a batch by its first
axis and the quotient of its second axis by four. Interval transposition
then handles the opposite step order.

The 12 December weekly handoff was reviewed. No external theorem or
published chain table is used. Primary definitions inspected 14 December
2026 at [6080801, projected domain and coverage](https://github.com/solresol/scholz-brauer/blob/60808010da0f396374f58364c8f4b5fb5d6bcf46/lean/ScholzBrauer/Clift109Projected827.lean)
and [6080801, multiset decomposition and marked starts](https://github.com/solresol/scholz-brauer/blob/60808010da0f396374f58364c8f4b5fb5d6bcf46/lean/ScholzBrauer/Clift109RemainderBlocks.lean).
The new proof evaluates the complete projected domain directly. An
independent rerun of `timeout 120 python3 scripts/experiment_clift109_68_run_bounds.py`
reproduced all eight previously recorded placement witnesses among 23,401
boxes before run filtering, with zero passing the step-8 bound (2.82 s,
Python 3.12.14, deterministic, no seed). The kernel proof does not assume
those rows or their count.

The published startup gate passed. With pinned Lean 4.27.0 and mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900`, a single reduction over
the whole projected list reached the 12 GiB memory guard and established
no result. The batched `lake build ScholzBrauer.Clift109Placement68`
kernel-checked the certificate and interval transport in 244 s.
The two orders reduce the formal necessary domain from 230 ordered pairs
to 228, and from 115 increasing representatives to 114. The budget theorem
transports the exclusion back to the original graph. The 216 cap fixtures
still require exhaustive interval coverage across the remaining directions.
The fixed graph's exact computational minimum remains 109.

The first downstream build compiled two older certificates concurrently and
hit the same group guard. Rebuilding the dependencies serially succeeded.
`lake build ScholzBrauer.Clift109PlacementDomain` checked the new domain
module in 73 s, and the full `lake build` passed all 1,205 jobs.
`python3 scripts/verify_integration.py --output /tmp/sb68-integration.json`
passed all 32 commands in 287.25 s. Its `lake env lean Audit.lean` check
took 33.10 s and validated all 562 declarations against the allowlist.
The new interval exclusions and budget-domain theorem depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

## 2026-12-13 UTC — a single odd-run bound suffices for the {6,8} placement test

Before either odd-run filter, exactly eight of 23,401 translated boxes admit
three pairwise disjoint large blocks. All eight have nine odd 8-runs in the
box complement. Four have seven odd 6-runs and four have nine. Thus the
step-8 bound of seven alone excludes all eight computationally. The step-6
bound alone admits explicit witnesses. This suggests a smaller *output*
certificate: prove placement implies one of eight boxes, then check their
8-runs. Kernel cost for that larger input domain is unmeasured.

[Replay and all eight witnesses](results/2026-12-13-tile-run-bounds.json).
Run `timeout 120 python3 scripts/experiment_clift109_68_run_bounds.py`
from the repo root. Python 3.12.14, standard library and existing enumerators,
4.54 seconds, deterministic, no seed. Inputs are sorted dissociated positive
six-tuples containing 6 and 8, sum at most 108, every translation from zero
through 108 minus that sum, and all six unordered free-axis pairs. Exchanging
the two free axes exchanges octets and preserves the core. The decision for
each box stops at its first placement, recorded as [v,d2,core start,left octet
start,right octet start]. Independent explicit subset sums checked all eight
witnesses cover 32 distinct complement points and direct walks reproduced
their two run counts. The eight rows count boxes, not all anchor assignments.

Reviewed the 12 December weekly handoff. No external theorem or published
chain data enters this test. Primary sources inspected 13 December at
[6f81130, Lean block definitions](https://github.com/solresol/scholz-brauer/blob/6f81130a0884fb0daa3b26a598f98ec04ec22dc6/lean/ScholzBrauer/Clift109RemainderBlocks.lean)
and the [dimension generator](https://github.com/solresol/scholz-brauer/blob/6f81130a0884fb0daa3b26a598f98ec04ec22dc6/scripts/experiment_clift109_outer_boxes.py).
The environment readiness gate passed. Formal coverage and the 230 ordered
pair count are unchanged.

## 2026-12-12 UTC — which shared-tile offsets are indispensable at {6,8}?

Write each legal octet as two translates of the tile T={0,6,8,14}.
Tile starts x and y collide exactly when |x-y| belongs to {0,2,6,8,14},
by enumerating T−T. For octets anchored at b and c the four differences
come from {b,b+v} against {c,c+d2}. This gives a collision test with four
absolute differences, and no uniform proper subset of the five offsets
works on the actual finite domain.

The [replay](results/2026-12-12-tile-offsets.json) checks all 690 translated
boxes and 2,948 legal core placements. Of the 17,094 pairs of individually
legal octets, respectively 6,918, 220, 1,878, 4,024 and 176 have the indicated
offset as their *only* collision offset. Every pair also intersects under
direct translated-support bit masks. This certifies minimality within this
class of offset tests computationally. The Lean obligation is still to
transport actual placements to a finite checker and certify its coverage.

Reproduce from the repository root with
`timeout 90 python3 scripts/experiment_clift109_tile_offsets.py`.
Python 3.12.14, standard library and existing project enumerators, 7.57 s,
deterministic, no seed. Inputs are every sorted dissociated positive
six-tuple of sum at most 108 containing 6 and 8, every translation from
zero through 108 minus the sum, at most seven odd runs in each direction,
and all six unordered free-axis pairs. Swapping axes swaps the octets
and preserves absolute differences. The primary block definitions were
read on 12 December at [53b13b5](https://github.com/solresol/scholz-brauer/blob/53b13b5f638470c61b08989d82af3fcd7ac1c6dc/lean/ScholzBrauer/Clift109RemainderBlocks.lean).
The 12 December weekly handoff was reviewed. No external theorem or chain
dataset enters the computation. Formal counts remain 230 and 115.

## 2026-12-11 UTC — can octet capacity replace disjoint placement at {6,8}?

No. Fix a legal 16-point block. For each octet shape, take the union of
all its legal translates in the remaining points and their intersection
(the points forced by that shape). Two disjoint octets require at least
16 points in the combined union, and the two forced sets must be disjoint.
The [bounded exact replay](results/2026-12-11-octet-capacity.json) finds
1,019 core placements satisfying both tests, although every pair of actual
octet translates overlaps. Thus these two necessary statistics cannot
replace the disjoint-placement check in the Lean coverage obligation.

The domain is all six distinct positive dissociated dimensions of sum at
most 108 containing 6 and 8, every translation from 0 to 108 minus the sum,
and at most seven odd runs in both directions. All six unordered choices
of two free axes are tried. Swapping the axes swaps the octets and preserves
both tests. There are 690 boxes, 2,948 (box, axes, core-start) placements,
and 1,629 placements admitting each octet separately. For example, take
dimensions (1,4,6,8,16,32), translation 0, axes 1 and 4 and core start
64. The octets have 11 and 9 possible starts, their union has 27 points,
and no point is forced by both. All 99 pairs overlap. The replay checks
all start pairs for every eligible placement and cross-checks the union
mask by explicitly accumulating translates.

Command from the repository root: `timeout 90 python3 scripts/experiment_clift109_octet_capacity.py`.
Python 3.12.14, standard library and existing dimension, mask, support and
start enumerators, 4.73 seconds, deterministic with no seed. The primary
inputs are the [project block definitions at c05cf13](https://github.com/solresol/scholz-brauer/blob/c05cf1311f766eec0f0954e8ca16c2058dbad16f/lean/ScholzBrauer/Clift109RemainderBlocks.lean),
accessed 2026-12-11. The 13 November weekly handoff remains stale. No
external theorem or published chain data enters this test. It establishes
a limitation of the relaxation only. Formal counts remain 230 ordered
pairs and 115 increasing representatives.

## 2026-12-11 Sydney — how much of the {6,8} block shape is necessary?

The disjoint 16+8+8 coverage obligation admits a smaller geometric description.
At {6,8} each large block is a union of translates of the common tile
{0,6,8,14}. Among the eight tile starts, the 16 needs a translated rectangle
with dimensions v,d2. The two octets need a v-pair and a d2-pair disjoint from
that rectangle and from each other. This follows by expanding the subset sums
in [the block identity](lean/ScholzBrauer/Clift109RemainderBlocks.lean).
Exchanging the free roles exchanges the axes and the two pairs, so checking
all six unordered pairs from the four free dimensions covers all twelve role
assignments for this test.

The [exact replay](results/2026-12-11-shared-tiles.json) resolves whether
tile cardinality, or even the rectangle plus one pair, suffices to reject
the 690 common boxes. Eight disjoint tiles fit in 557 boxes, in 11,344
packings. A free-role rectangle fits among their starts in 516 boxes (5,400
packings). Requiring an additional disjoint pair along either rectangle axis
still admits all 516 boxes (4,834 packings). Requiring both pairs along their
respective axes admits zero. Counts of packings distinguish different sets
of eight starts within a box, and count each such set once per stage across
all choices of axes. Thus the final pair condition matters even when the
other 32-point containment constraints are retained in this relaxation.

Reproduction from the repository root:
`timeout 90 python3 scripts/experiment_clift109_shared_tiles.py`. Python
3.12.14, standard library and the repository's existing mask, dimension and
block helpers, 4.59 s, deterministic with no seed. Inputs are all six sorted
positive dissociated dimensions of sum at most 108 containing 6 and 8, all
translations from zero through 108 minus that sum, and at most seven odd runs
in each direction. A conflict edge means two explicitly shifted tile masks
intersect. Increasing-start recursion enumerates disjoint eight-subsets.
A second enumeration used descending starts, explicit point-set intersections,
and all three partitions of four remaining starts into pairs. All four box
and packing counts matched. The independent direct 16+8+8 replay on current main also reports zero for
this slice. Both computations concern interval geometry only.

Sources accessed 11 December Sydney at
[project revision cf62811](https://github.com/solresol/scholz-brauer/tree/cf62811057670bf51ebd68ae417755de2933b686).
The 13 November literature handoff remains stale. This test uses only project
definitions and derives its input from dimension bounds. It uses no external
chain data. The next formal obligation remains soundness and kernel evaluation
of the disjoint block test on the 690 boxes. Formal counts remain 230 ordered
pairs and 115 increasing representatives.

## 2026-12-10 Sydney — rectangle containment, remainder blocks and cap bounds

The Lean interval exclusion now covers **{7,11}, {6,14}, {1,7} and
{7,18} in both orders**. The budget theorem leaves **230 ordered steps**
and the transposition theorem leaves **115 increasing interval cases**.
The new cap theorem excludes an original budget-108 labelling whenever its
minimum coordinates belong to the 216 saved tuples, in either assignment
of the two box-only roles. The missing step in the selected-109 proof is
kernel-checked coverage of this list. The minimum of 109 doublings for
this graph remains an exact computational result.

**Why containment matters.** The earlier width-one rectangle starting at
5 in the (11,7) branch meets its box at 16. In an actual interval, nodup
of the 109 weights makes the two support masks disjoint, and the largest
rectangle point is at most 108. Lean checks these properties together
with the existing residual capacity of nineteen pairs and three exceptions.
Every actual free role and every start in 0..108 is covered. The
projection and contained-rectangle tests give these four exclusions.

| Sink rectangle side, halving step | Packing boxes | Common boxes | Common boxes admitting a contained rectangle with residual capacity |
|---|---:|---:|---:|
| 11, 7 | 6,634 | 16 | 0 |
| 6, 14 | 6,339 | 21 | 0 |
| 7, 1 | 10,667 | 26 | 0 |
| 7, 18 | 5,266 | 94 | 0 |

The packing counts come from the [common-box enumeration](results/2026-11-13-common-box.json).
The kernel verifies each complete list of surviving free-dimension/offset
pairs and tests its rectangle roles. Transposition transfers the four
interval exclusions to their reverses. The ordered cap theorem uses the
original selected steps, endpoint and sum of caps.

**A smaller interval search.** In the normalized coordinates let
SS(D) denote all subset sums of D with multiplicity. The 45 weights
outside the 64-point box split into eight translated subset-sum blocks.

| Start | Dimensions | Points |
|---|---|---:|
| A1 | u, v, d1, d2 | 16 |
| A1+q | u, v, d1 | 8 |
| A2 | u, d1, d2 | 8 |
| A1+p | u, v | 4 |
| A2+p | u | 2 |
| A3 | d1, d2 | 4 |
| A3+q | d1 | 2 |
| A3+p | none | 1 |

Lean proves the multiset identity and disjointness in an interval. It also
proves that swapping w and d3 preserves the entire weight multiset. For
a mask M, intersecting M with M shifted right by s retains starts with
both endpoints present. Repeating this for the dimensions gives exactly
the starts of translates of SS(D). The experiment places the 16 and
two disjoint 8s first. This determines A1, A2 and q. Of the remaining
13 points, a rectangle start determines p, and the other rectangle start
determines A3. The final pair and singleton must exhaust the residual
set. Negative p and q are allowed.

The [block replay](scripts/experiment_clift109_remainder_blocks.py)
starts with all 31,048 sorted dissociated six-dimension lists of sum at
most 108 and all 263,256 translations in 0..108. It tests both ordered
halving steps against the seven-odd-run bounds, then all 12 assignments
of v and d2 among the four free dimensions. The two unassigned dimensions
enter the interval only through the box and are stored as w < d3. The
search starts from the dimension bounds alone and reads the fixtures
only to compare the final list. The original 109-weight equation passed
for every output. All twelve coordinates of all 216 rows matched the
October independent searches and the new Lean literals.

| Ordered steps | Solutions with w < d3 |
|---|---:|
| (1,51) | 72 |
| (51,1) | 72 |
| (1,58) | 36 |
| (58,1) | 36 |

At (6,8), 690 common boxes admit 2,330 role assignments with a 16-point
block. For 1,750 assignments both 8s fit outside the same 16, but none
admits disjoint 8s. This supplies a short finite target for the next
kernel check. The [complete run](results/2026-12-10-remainder-blocks.json)
took 28.58 seconds with `timeout 300 python3 scripts/experiment_clift109_remainder_blocks.py`.
A separate full run reproduced the stage counts and all solutions in
27.04 seconds. Direct set tests also agreed with the bit starts on all
256 subsets of 0..7 and all 64 choices of at most three distinct steps
from 1..7 (16,384 comparisons). Python 3.12.14, standard library and repository modules,
exact integers, no random seed.

The [185-box slice](results/2026-12-10-sparse-pairs.json) independently
checked both (3,27) orders over 3,366 packing boxes and 80,784 role inputs
per order. The 420 and 120 exact halves, respectively, admitted zero
seven-weight translates. The earlier incremental computational domain
therefore moves from 196 to **194**. The full block search recovers the
four actual interval directions directly. Run
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 185 --max-boxes 185 --count-translates`
(19.06 seconds, repeat 18.55 seconds). Further pair-by-pair Python
interval scans are superseded by the full replay.

**Cap exclusion conditional on interval coverage.** A signed edge
functional gives a lower bound on the cap sum if its coefficients
balance at every interior vertex and its positive coefficients at each
tail sum to at most one. The first condition cancels the potential,
and the second bounds the positive terms by the cap at that tail.
Nonnegative edge labels bound the remaining terms. From the 3,456 saved
graph cases the existing min-cost solver yields 527 distinct optimal
coefficient vectors. Greedily choosing a vector covering the most
remaining cases at threshold 109 gives 46 forms in the twelve signed
coordinates. Run `timeout 120 python3 scripts/check_clift109_fixture_bounds.py`
(2.74 seconds, same Python and no seed). This verifies balance, capacity,
and equality of the dual and saved optimum for every case, then compares
the 46 formulas with the Lean table.

Lean proves each form is at most the sum of caps under the graph's
nonnegativity and edge upper bounds. Sorting the two inputs of
each equal-parent step at 2, 4 and 8 preserves those inequalities and
all twelve minimum coordinates. The remaining three signs are checked
in all eight combinations for each listed tuple and for its w/d3 swap.
This covers all 64 original orientations. The theorem
`interval_fixture_caps_excluded` applies to arbitrary original natural
labels and caps with one of those minimum readouts. The list's interval
coverage and the computation that originally found the forms are separate
from the kernel proof of these inequalities.

**Sources and checkout.** The clean local branch advanced by verified
fast-forward to [54831a7](https://github.com/solresol/scholz-brauer/tree/54831a78b3cdd22b94196a9067b1e36a33f85fb7).
On 9 December UTC / 10 December Sydney the undated
[Clift page](https://www.additionchains.com/ScholzBrauer.html) and
[selected graph diagram](https://www.additionchains.com/LargeNonHansen.png)
matched both SHA-256 values in the [source record](data/2026-10-08-clift109-source.json).
The eleven parent pairs match `selectedSteps`, including 8=4+4. The
[13 November literature handoff](results/2026-11-06-literature-review.md#13-november-2026-checkpoint)
is stale. This work uses the selected graph and the repository reductions.

**Verification.** The published startup gate passed. The guarded runs
used the installed Lean 4.27.0 and mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900` with two threads.
From `lean/`, the sequential `lake build ScholzBrauer.Clift109RectangleContainment`
and `lake build ScholzBrauer.Clift109EmptyProjections` targets checked
the rectangle theorem (104 s), its four projections (271 s) and the new
domain (286 s). The remainder-block and fixture-cap modules took 3 s
and 40 s respectively. The full `lake build` passed all 1,203 jobs
in 6.15 s with the compiled modules in place.
Running `python3 scripts/verify_integration.py --output /tmp/sb10-integration.json`
passed all 32 commands in 284.81 s, including the independent block replay,
the 3,456 graph certificates and the 46 cap forms. The transitive
`lake env lean Audit.lean` check took 31.60 s. All 554 declarations
passed the allowlist of `propext`, `Classical.choice` and `Quot.sound`,
including the new interval and cap theorems.

**Next.** Use disjointness of the three large blocks to certify {6,8}.
Then prove coverage of the 216 tuples up to the two box-only roles across
the remaining interval representatives. That coverage would discharge
the membership hypothesis of `interval_fixture_caps_excluded` for the
original selected graph.

## 2026-12-09 Sydney — interval transposition and the remaining empty projections

For Clift’s selected 109 graph, the Lean necessary domain for a labelling
with at most 108 doublings falls from 259 to **238 ordered halving-step
pairs**. Transposition reduces the interval classification to **119
increasing representatives**. The separate exact computations below reduce
their necessary domain from 200 to **196 ordered pairs**. The minimum of
109 doublings for this graph remains computational. Cap feasibility for
all surviving interval configurations remains open in Lean.

**Interval symmetry.** In the 45-weight remainder the row shapes are a
rectangle with steps (u,v), a pair at u and a singleton, starting at
A1, A2 and A3. The column shapes are a rectangle with steps (d1,d2),
a pair at d1 and a singleton, starting at 0, q and p. Each row shape
combines with each column shape except for the pair-by-pair product.
This gives 7·7 − 2·2 = 45 weights, with multiplicities. Transposing the
two factors swaps u with d1 and v with d2, keeps w, d3 and t, and sends

    (p,q,A1,A2,A3) ↦ (A3−A1, A2−A1, A1, A1+q, A1+p).

Lean proves the transformation is an involution and preserves the entire
109-weight multiset at arbitrary signed coordinates. A computational
cross-check permutes the 216 saved configurations in 108 two-cycles.
Keeping the two box-only dimensions fixed preserves the saved convention
w < d3. Exclusions of the interval equation transfer in either direction.
The original graph’s oriented cap inequalities still apply to each
surviving tuple in its original roles.

**Kernel exclusions.** The eight remaining empty common-box projections
are exhausted over all six positive dissociated dimensions of total at most
108 and every translation from 0 through the unused span.

| Steps, either order | Packing boxes per order |
|---|---:|
| 9,14 | 3,551 |
| 14,18 | 4,032 |
| 9,11 | 4,367 |
| 8,14 | 6,342 |
| 2,14 | 8,942 |
| 1,3 | 9,649 |
| 2,6 | 13,022 |
| 1,5 | 30,231 |

Packing counts come from the [common-box enumeration](results/2026-11-13-common-box.json).
For either step the 45-point complement must be nineteen pairs and seven
exceptions, so 27 independent points exclude a box. At positive step d a
run has length at most ⌊108/d⌋+1. The checker now allows ⌊⌊108/d⌋/2⌋+1
rounds of consuming successive pairs and stops early on an empty mask.
It checks the resulting independent set directly. This resolves the prior
(1,5) example. The kernel checks translations in blocks of 96 sorted
free-dimension lists and then checks the entire remaining suffix. The
block split follows from list concatenation. The existing projection
coverage retains the permutation of the four free roles. These sixteen
ordered exclusions give the intermediate cardinality 243.

For (7,9) and (8,11), Lean checks the projections onto eight explicit
translated boxes per direction. For each box it checks all four rectangle
dimensions and all 109 starts. In every case the residual independent
set exceeds the capacity of nineteen pairs and three exceptions.
Transposition excludes (9,7) and (11,8), and transfers the existing
(8,27) exclusion to (27,8). The final theorem `interval_pairs_of_budget`
uses the original selected-step equations, endpoint and cap budget.
The increasing-representative theorem applies to the interval equation.

**Exact interval slice.** Both (29,56) orders have 182 packing boxes and
all 182 pass both odd-run tests. There are 4,368 assignments per order
after expanding the four free roles. Placement counts below precede the
last six role permutations.

| Ordered steps | Disjoint triples | Fingerprint matches | Exact halves | Admit a seven-weight translate | Interval solutions |
|---|---:|---:|---:|---:|---:|
| (29,56) | 8,703,942 | 260 | 260 | 0 | 0 |
| (56,29) | 5,854,641 | 962 | 962 | 218 | 0 |

Run `timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 182 --max-boxes 182 --count-translates`.
The [saved run](results/2026-12-09-sparse-pairs.json) took 13.75 s. A second
run reproduced every count and both empty solution lists in 15.84 s. The
checker compares singleton run parity with exact peeling for every placement
and tests the complete prescribed half for every residual role assignment.

**A shared rectangle dimension blocks (6,8).** The two rectangle tests
must hold on the same translated box.
The sink rectangle has dimensions u and v, the source rectangle d1 and d2.
Their free dimensions v and d2 must be different because the six box
dimensions have distinct subset sums. Deleting either actual rectangle
leaves nineteen pairs at its corresponding halving step plus three
exceptions, hence at most three odd runs.

The [experiment](scripts/experiment_clift109_joint_rectangles.py) counts
161,457 common boxes over all 123 unordered nonempty directions. It finds
distinct rectangle roles for 111 directions and checks a positive placement
set directly for each. It independently replays every box of the twelve
excluded directions with explicit point sets, leaving 222 orders at this
stage. Of these twelve exclusions, eleven already occurred in the earlier
interval slices. Reproduce the saved scan with
`timeout 240 python3 scripts/experiment_clift109_joint_rectangles.py`
(10.55 s).

For (6,8) the experiment checks all 2,471 dimension lists containing 6
and 8 and all 23,401 translated boxes. Of the 690 common boxes, 58 pass the sink rectangle test,
290 pass the source test, and 36 pass both. **Every one of the 36 forces
the same free dimension on both sides.** Reversing the steps exchanges
the two counts. Every admissible rectangle lies inside the complement.
The bit-mask and explicit point-set implementations agree on the entire
set of (dimension, start) placements on each side of every common box.
Packing and common-box counts agree with the independent November
enumeration. Both implementations also retain the actual starts and
dimensions on both sides of each of the 216 saved interval fixtures.

Run `timeout 120 python3 scripts/experiment_clift109_joint_rectangles.py 6 8`
(4.54 s) and repeat with `8 6` (5.69 s). The [result](results/2026-12-09-joint-rectangles.json)
and both 182-box interval exclusions remove four distinct orders from the
previous 200. All Python runs used 3.12.14, standard library and existing
repository modules, exact integers and no random seed.

**Sources and checkout.** The clean `work` branch matched the authorized
origin. Fetch and a fast-forward-only merge confirmed live main at
[7a4dcb7](https://github.com/solresol/scholz-brauer/tree/7a4dcb72236b41261dd889b969ba81062e5c701f).
On 8 December UTC / 9 December Sydney, the undated
[Clift page](https://www.additionchains.com/ScholzBrauer.html) and
[selected graph diagram](https://www.additionchains.com/LargeNonHansen.png)
matched both SHA-256 hashes in the [source record](data/2026-10-08-clift109-source.json).
The eleven selected parent pairs match Lean, including 8=4+4. The
[13 November weekly handoff](results/2026-11-06-literature-review.md#13-november-2026-checkpoint)
is stale. These results use the graph data and the repository’s own
reductions. No external impossibility theorem enters the argument.

**Verification.** The published startup check passed. The guarded builds
used the installed Lean 4.27.0, mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900`, and two threads. The eight
larger empty projections took 827 s in `Clift109ProjectionBlocks`. An
overlapping full-build attempt hit the 12 GiB group guard. Checking the
expensive targets sequentially kept the same limits. From `lean/`, use
`lake build ScholzBrauer.Clift109ProjectionBlocks`, then
`lake build ScholzBrauer.Clift109RectangleCases`, then `lake build`.
The rectangle target took 270.25 s, including both eight-box checks. The
full library build completed all 1,199 jobs in 217.18 s.
The full `python3 scripts/verify_integration.py --output /tmp/sb-dec9-integration.json`
run passed all 30 commands in 259.35 s, including replay of the 3,456
graph cases and their computational minimum of 109. The transitive
`lake env lean Audit.lean` check took 30.95 s. All 541 declarations
passed the allowlist of `propext`, `Classical.choice` and `Quot.sound`,
including the new interval, cardinality and representative theorems.

**Next.** At (11,7), a width-one rectangle starting at 5 passes the
capacity test on an actual projected box, but both contain weight 16.
This kernel check took 5.01 s with `lake env lean` on the following file.

```lean
import ScholzBrauer.Clift109Rectangle
open ScholzBrauer.Clift109

example :
    ([1,14,28,44],1) ∈ projectedBoxes 11 7 ∧
    obstructs (boxRectangleMask 11 7 ([1,14,28,44],1) 1 5) 7 22 = false ∧
    ((subsetMask [1,14,28,44,11,7]) <<< 1).testBit 16 = true ∧
    ((subsetMask [1,11]) <<< 5).testBit 16 = true := by
  constructor
  · apply List.mem_filter.mpr
    constructor <;> decide +kernel
  · decide +kernel
```

Combine rectangle containment in the complement with the capacity test
for the 16-box projection. Transposition can then cover (7,11). The
21-box case {6,14} and the two-sided role check for {6,8} are further
Lean targets. The next exact interval slice is (3,27) and its reverse,
with 185 common boxes per order.

## 2026-12-08 Sydney — eight empty projections exclude sixteen ordered pairs

For Clift’s selected 109 graph, the formal necessary domain for a labelling
of budget at most 108 falls from 275 to 259 ordered halving-step pairs.
In a separate exact interval calculation the computational domain falls from
202 to 200. The minimum of 109 doublings for this graph remains an exact
computational result. The full lower bound and cap classification remain open
in Lean.

**Empty projections.** Each fixed pair determines two of the six positive
dimensions of a dissociated subset-sum box. The other four are sorted during
enumeration. Their sum together with the fixed steps is at most 108, and the
translation ranges from zero through the remaining span. For either step,
the 45 points outside the box must be covered by nineteen pairs at that step
and seven exceptions. A set of 27 of those points with no two separated by
the step makes that covering impossible.

| Fixed steps (either order) | Packing boxes per order before the tests |
|---|---:|
| 6, 18 | 360 |
| 18, 27 | 465 |
| 18, 28 | 491 |
| 18, 54 | 624 |
| 9, 27 | 1,143 |
| 3, 9 | 1,216 |
| 11, 55 | 1,318 |
| 11, 27 | 1,553 |

The packing counts are from the [independent enumeration](results/2026-11-13-common-box.json).
Lean evaluates `projectedBoxes` to the empty list on each representative.
`projectedBoxes_swap` transfers emptiness to the reverse order.
`projectedBoxes_coverage` supplies a row for every actual interval and
retains the permutation identifying the four free roles. Thus emptiness
excludes every role order and translation. `common_box_pairs_of_budget`
applies this argument to the original selected-step equations, outgoing caps,
endpoint and budget. `card_commonBoxStepPairs` certifies the 259 count.
These sixteen orders had already failed the computational common-box test.

**Exact interval slice.** Starting at the same [common-box input](results/2026-11-13-common-box.json),
the existing classifier exhausts both orders with 180 common boxes. Each order
has 1,252 packing boxes, 30,048 inputs after expanding the four free roles,
and 4,320 role inputs after the two odd-run tests. Rectangle dimension and
exception positions are counted before the final six role assignments.

| Ordered steps | Disjoint triples | Signed fingerprint matches | Exact halves | Halves admitting all seven translated exceptions |
|---|---:|---:|---:|---:|
| (9,55) | 7,254,156 | 586 | 586 | 0 |
| (55,9) | 5,774,340 | 7,146 | 940 | 0 |

The singleton parity checker agrees with exact peeling on every disjoint
triple. Every recovered half fails a necessary condition for the prescribed
nineteen weights, so neither order admits an interval tuple. Reproduce with
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 180 --max-boxes 180 --count-translates`.
Python 3.12.14, standard library and existing repository modules, exact integer
arithmetic, deterministic without a seed, 18.09 seconds. The [result rows](results/2026-12-08-sparse-pairs.json)
and prior dated interval exclusions remove 46 distinct ordered pairs from
the 246 nonempty common-box candidates, leaving 200.

**A limit of the seven-round test.** For steps (1,5), free dimensions
[2,9,18,38] and translation 1, the current projected list contains the row.
Yet the complement has 27 independent points at step 1. These two kernel
checks reproduce the obstacle. They passed in 4.01 seconds with
`lake env lean` on the following file using the same pins.

```lean
import ScholzBrauer.Clift109Projected827
open ScholzBrauer.Clift109

example : ([2,9,18,38],1) ∈ projectedBoxes 1 5 := by
  apply List.mem_filter.mpr
  constructor <;> decide +kernel

example :
    let m := subsetMask ([2,9,18,38] ++ [1,5]) <<< 1
    let pts := [0,5,14,23,32,37,43,52,61,70,75,77,79,81,83,85,87,89,91,93,
                95,97,99,101,103,105,107]
    pts.length = 27 ∧ pts.Nodup ∧ ∀ i ∈ pts, i < 109 ∧ m.testBit i = false ∧ i+1 ∉ pts := by
  decide +kernel
```

This supplies a specific row that a stronger independent-set test must
reject to certify the computational (1,5) exclusion.

**Source check.** Current main at the start of the run was
[`1c301f8`](https://github.com/solresol/scholz-brauer/tree/1c301f8b1102ae5a629cdd540403389ddf0a7297).
On 7 December UTC / 8 December Sydney the undated [Clift page](https://www.additionchains.com/ScholzBrauer.html)
and [selected diagram](https://www.additionchains.com/LargeNonHansen.png)
matched both SHA-256 hashes in the [source record](data/2026-10-08-clift109-source.json).
The diagram gives the eleven selected parent pairs in `Clift109.lean`,
including the two edges from 4 to 8. The proof uses those graph equations.
The [13 November literature handoff](results/2026-11-06-literature-review.md#13-november-2026-checkpoint)
is still the latest one linked in TODO and is stale. No external theorem was
used for these exclusions.

**Verification.** The saved environment startup check passed. The guarded
build used the installed Lean 4.27.0 and mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900` with two threads. From `lean/`,
`lake build` passed all 1,196 jobs in 129.14 seconds, including 121 seconds
for the new proof module. The full repository check
`python3 scripts/verify_integration.py --output /tmp/sb-dec8-integration.json`
passed in 330.22 seconds. The `lake env lean Audit.lean` step took 39.20
seconds. All 529 audited theorems passed the axiom allowlist. Of the four
new theorems, the empty-projection evaluation uses only `propext`. The other
three use `propext`, `Classical.choice` and `Quot.sound`.

**Next.** The smallest remaining computationally empty common-box case is
(9,14) and its reverse, with 3,551 packing boxes per order. The next exact
interval slice is (29,56) and its reverse, with 182 common boxes per order.

## 2026-12-07 Sydney — rectangle capacity for both orders of {8,18}

Lean excludes (8,18) and (18,8) for every budget-108 labelling of Clift's
selected 109 graph. The kernel-checked necessary domain goes from 277 to
275 ordered pairs. Both orders had already been excluded computationally.
A separate exact computation excludes the two 179-box orders, (4,29) and
(29,4), reducing the computational necessary domain from 204 to 202.
The exact minimum of 109 doublings for this graph remains computational.

**Kernel argument.** For arbitrary natural steps, `projectedBoxes_coverage`
takes an interval tuple with nonnegative box coordinates to a sorted
free-dimension list and translation, preserving all four roles by a
permutation. It reuses the dissociated-box generator and the two independent
set tests derived from the nineteen-pair decompositions. For (8,18), the
kernel reduces the resulting list to exactly two rows.
Both have free dimensions [2,5,32,41], with translations 0 and 2.
The reverse projection follows from symmetry of the subset sums and the
two box tests. The subsequent rectangle test uses each order separately.

Fix one of these boxes and the four sink rectangle weights. The remaining
weights must be nineteen pairs separated by the sink step and three
exceptions. A set with no two points separated by that step uses at most
one point per pair, hence at most 22 points. In each order, on both boxes,
for every one of the four rectangle dimensions and all 109 possible starts,
Lean checks a set of at least 23 such points outside the box and rectangle.
The rectangle test covers all assignments of the three remaining roles
because these roles do not affect either occupied support or the capacity.
This excludes the interval before the exceptional pair, singleton, anchors,
orientations or caps have to be enumerated. `rectangle_pairs_of_budget`
transports the exclusion to the original graph equations and cap budget.

**Exact computation.** The input is every positive dissociated sextuple of
sum at most 108 containing 4 and 29, every translation from 0 to the
unused span, and all 24 free-role orders. Of 3,327 translated boxes per
order, 179 pass both seven-odd-run bounds. Position triples count rectangle
dimension and rectangle, pair and singleton starts before the remaining six
role permutations. The checker compares singleton parity to exact peeling
on every disjoint triple and checks the signed fingerprint on each exact half.

| Ordered steps | Disjoint triples | Match fingerprint | Exact halves | Admit seven-weight translate | Interval solutions |
|---|---:|---:|---:|---:|---:|
| (4,29) | 7,849,023 | 358 | 358 | 64 | 0 |
| (29,4) | 6,071,442 | 13,200 | 0 | 0 | 0 |

On (4,29), the prescribed half fails for all remaining free-role assignments,
including the 64 placements which admit a translate. Reproduce with
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 179 --max-boxes 179 --count-translates`.
Python 3.12.14, standard library and repository modules, 11.79 seconds,
exact integer arithmetic, deterministic with no seed. The
[result rows](results/2026-12-07-sparse-pairs.json) give both orders.
Replaying the dated exclusions against the nonempty common-box domain
leaves exactly 202 distinct ordered pairs.

**Sources.** The weekly handoff linked in TODO is still the
[13 November checkpoint](results/2026-11-06-literature-review.md#13-november-2026-checkpoint).
It is stale. No external theorem supplies an exclusion here. On 6 December
UTC the undated [Clift page](https://www.additionchains.com/ScholzBrauer.html)
and [diagram](https://www.additionchains.com/LargeNonHansen.png) matched
the two SHA-256 values in the [archived source record](data/2026-10-08-clift109-source.json).
All eleven diagram parent choices matched `selectedSteps`, including 8 = 4 + 4.
The [classifier and checkers](https://github.com/solresol/scholz-brauer/tree/2726e3b5f257b610802eb3b87295555c4dbdbe29/scripts)
and [common-box input](https://github.com/solresol/scholz-brauer/blob/2726e3b5f257b610802eb3b87295555c4dbdbe29/results/2026-11-13-common-box.json)
were inspected at this revision on the same date.

**Verification.** The shared startup check passed. The guarded build used
the installed Lean 4.27.0 binaries, two threads and pinned mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900`. From `lean/`, `lake build`
passed all 1,195 jobs in 111.20 seconds. The new module took 105 seconds.
The existing `python3 scripts/check_clift109_sparse827_rows.py` replay
matched the 64 isolated rows and 14 unrestricted halves in 5.67 seconds.
The full `python3 scripts/verify_integration.py --output /tmp/sb-dec7-integration.json`
suite passed in 236.44 seconds, including `lake env lean Audit.lean`
in 27.49 seconds. All 525 theorem audits passed. The nine new entries
use only standard Lean axioms.

The next formal target is the smallest empty common-box projection, (6,18)
and (18,6). Both orders have 360 packing boxes before the odd-run tests.
The next exact interval slice is (9,55) and (55,9), with 180 common boxes
each. The full budget-108 exclusion and cap classification remain open in Lean.

## 2026-12-06 Sydney — interval exclusion for both 160-box orders

For budget 108 on Clift’s selected 109 graph, the exact interval scan removes
(5,18) and (18,5) from the 206 computational candidates. This leaves 204.
The Lean necessary domain still contains 277 pairs.

| Ordered steps | Boxes | Both run bounds | Disjoint triples | Match fingerprint | Exact halves | Admit translate |
|---|---:|---:|---:|---:|---:|---:|
| (5,18) | 7,108 | 160 | 8,453,484 | 1,642 | 0 | 0 |
| (18,5) | 7,108 | 160 | 4,353,414 | 28,256 | 38 | 0 |

The inputs cover sorted positive dissociated sextuples of sum at most 108,
all translations from zero to the unused span, and all 24 free-role orders.
The two odd-run bounds are seven. Triples count rectangle, pair and singleton
positions and the rectangle-step choice before the six remaining permutations.
The classifier compares singleton run parity against exact peeling on every
disjoint triple. In the reverse order every recovered half fails the necessary
common translation of the seven weights. Neither order reaches the caps.

Reproduce with
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 160 --max-boxes 160 --count-translates`.
Python 3.12.14, standard library and repository modules, 14.61 seconds,
deterministic with no seed. See the [result rows](results/2026-12-06-sparse-pairs.json).
The [classifier sources](https://github.com/solresol/scholz-brauer/tree/8aa57e3012ab0f0be876935cfbf98b3de95703af/scripts)
and [projected input](https://github.com/solresol/scholz-brauer/blob/8aa57e3012ab0f0be876935cfbf98b3de95703af/results/2026-11-13-common-box.json)
were inspected on 5 December UTC. The undated [Clift page](https://www.additionchains.com/ScholzBrauer.html)
and [graph diagram](https://www.additionchains.com/LargeNonHansen.png) matched
both archived [source hashes](data/2026-10-08-clift109-source.json) on that date.
The weekly handoff linked in TODO is still dated 13 November and is stale.
No external theorem enters the computation. The next computational slice is
(4,29) and (29,4), with 179 boxes each. The next Lean target is (8,18).

## 2026-12-05 Sydney — Lean excludes the ordered (8,27) branch

Every budget-108 labelling of Clift's selected 109 graph must now have its
ordered halving steps in a kernel-checked set of **277** pairs. The proof
removes (8,27) from the previous 278. The computational domain is still
206 because the November interval scan had already removed this pair.
The exact graph minimum of 109 doublings remains a computational result.

The fixed steps consume 35 units of the box span. The Lean generator
extends their subset-sum support by four increasing positive dimensions
of total at most 73 and considers every translation from zero through
the remaining budget. It generates 423 dimension lists and 2,824
dimension/translation pairs. A rejected box contains, in its complement,
27 distinct points with no two separated by the tested step. Nineteen
pairs can cover at most 19 of these points, and the seven exceptions
cover at most seven more. Testing both steps leaves the following boxes.

| Four sorted free dimensions | Translations |
|---|---|
| 1, 5, 10, 48 | 1–8 |
| 1, 5, 11, 48 | 0, 1, 2, 6, 7, 8 |
| 1, 5, 11, 54 | 0, 1, 2 |
| 1, 6, 11, 48 | 0, 1, 2, 5, 6, 7 |

Lean checks all 23 rows and 24 distinct permutations per row. The
coverage theorem carries the actual dimension roles through the sort.
For each possible rectangle step, the existing signed residue equation
fixes the digit of the singleton after the rectangle and pair starts are
chosen. A bounded kernel check inverts that digit on all of 0..108.
Requiring seven distinct positions outside the translated box puts every
actual placement in the existing tables. The 64 isolated rows fail
unrestricted pairing. The 14 rows with unrestricted halves fail the
seven compulsory translated weights for every remaining role order.
This closes the branch before caps. The proof uses no JavaScript result
or assumed row coverage.

Primary project sources inspected on 5 December Sydney at
[cc962d5](https://github.com/solresol/scholz-brauer/tree/cc962d529224836a7eebf370358684f6a19659d9/lean/ScholzBrauer)
include the outer box constraints, the two nineteen-pair factorizations,
the signed sink fingerprint, singleton parity, and the isolated and
translated-exception certificates. The latest linked weekly literature
handoff is still [13 November](results/2026-11-06-literature-review.md#13-november-2026-checkpoint).
On 5 December Sydney both the undated [Clift page](https://www.additionchains.com/ScholzBrauer.html)
and [graph diagram](https://www.additionchains.com/LargeNonHansen.png) matched
the SHA-256 values in the [source record](data/2026-10-08-clift109-source.json).
All eleven parent pairs in `selectedSteps` match the archived graph, including
8 = 4 + 4. The mathematical exclusion follows from those fixed graph equations.

Verification used Lean 4.27.0, mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900`, and Python 3.12.14.
The saved environment's startup check passed. From `lean/`, `lake build`
passed all 1,194 jobs in 119.16 seconds using the installed pinned binaries
and the environment's resource guard. The independent replay
`python3 scripts/check_clift109_sparse827_rows.py` matched all 64 isolated
rows and all 14 unrestricted halves in 3.77 seconds. All checks are
deterministic. The branch check uses no seed or new dependency.

The complete repository suite, `python3 scripts/verify_integration.py
--output /tmp/sb5integration.json`, passed in 320.69 seconds, including
`lake env lean Audit.lean` in 37.64 seconds. All 516 audit entries
passed. The ten new entries depend only on the standard Lean axioms
`propext`, `Classical.choice` and `Quot.sound`.

The next formal target is (8,18), with two projected boxes in the
[computed outer domain](results/2026-11-13-common-box.json). The next
computational slice is (5,18) and (18,5), with 160 projected boxes each.

## 2026-12-04 Sydney — interval exclusion for four ordered pairs

At budget 108 on Clift's selected 109 graph, all four ordered step pairs
in the next two common-box sizes fail the interval equation. For (5,7)
exact halving already fails. For the other three pairs, every recovered
half fails to contain a common translate of the seven compulsory weights.
This reduces the computational necessary domain from 210 to 206. The
kernel-checked domain is still 278. No cap test was needed on this slice.

| Ordered steps | Boxes before run bounds | After both bounds | Disjoint triples | Exactly halvable | Admit translate |
|---|---:|---:|---:|---:|---:|
| (4,18) | 16694 | 134 | 9721998 | 134 | 0 |
| (18,4) | 16694 | 134 | 4194216 | 4 | 0 |
| (5,7) | 12160 | 146 | 5767008 | 0 | 0 |
| (7,5) | 12160 | 146 | 5054166 | 56 | 0 |

The enumeration covers positive dissociated sextuples of sum at most 108,
every translation from zero to 108 minus the sum, and all 24 assignments of
the four free dimensions. Both odd-run counts must be at most seven.
Triples include the choice of rectangle step before expanding the remaining
six role orders. The checker compares singleton parity with exact peeling
on every disjoint triple, checks the residue fingerprint on every exact
half and checks projected box counts against the saved common-box table.

Reproduce with
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 121 --max-boxes 146 --count-translates`.
Python 3.12.14, standard library and repository modules, 19.13 seconds,
deterministic with no seed. See the [result rows](results/2026-12-04-sparse-pairs.json).
The [primary classifier sources](https://github.com/solresol/scholz-brauer/tree/112fa986ecc01643251d4c622c9a5172d270f4eb/scripts)
and [common-box input](https://github.com/solresol/scholz-brauer/blob/112fa986ecc01643251d4c622c9a5172d270f4eb/results/2026-11-13-common-box.json)
were inspected on 3 December UTC. The latest linked weekly literature
handoff is dated 13 November and is stale. No external theorem or published
chain data enters this computation. The next computational slice is the
160-box pair in both orders. Formal outer coverage for (8,27) remains open.

## 2026-12-03 Sydney — interval exclusion for six ordered pairs

The next nonempty common-box sizes are 100 and 115. Exhausting the interval
classifier for both sizes removes six of the 216 computational candidates for
a 108-doubling labelling of Clift's selected 109 graph. This leaves 210.
The kernel-checked domain remains 278. On (55,5), 56 placements admit a
translate of all seven compulsory weights. Across all six orders of the
remaining roles and every anchor in the recovered half, none gives the
prescribed half. The other five pairs already fail the translation test.
No cap classification is needed for these six pairs.

| Ordered steps | Boxes | After both run bounds | Disjoint triples | Exact halves | Admit translate |
|---|---:|---:|---:|---:|---:|
| (5, 9) | 14226 | 100 | 5537766 | 34 | 0 |
| (5, 55) | 2648 | 100 | 6782256 | 192 | 0 |
| (6, 9) | 4484 | 115 | 6812988 | 4 | 0 |
| (9, 5) | 14226 | 100 | 4275726 | 550 | 0 |
| (9, 6) | 4484 | 115 | 5724342 | 0 | 0 |
| (55, 5) | 2648 | 100 | 2826720 | 442 | 56 |

Triples count the rectangle-step choice before expanding the six other role
orders. Dimensions are sorted positive dissociated sextuples with sum at
most 108. Translations range from zero through 108 minus that sum. Each box
has 24 free-role orders. Both odd-run counts must be at most seven. All
disjoint placements lie in 0..108. Exact peeling and singleton run parity
are compared on every triple, and each recovered half passes the residue
fingerprint. Projected box counts agree with the saved common-box table.

Reproduce with
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 100 --max-boxes 120 --count-translates`.
Python 3.12.14, standard library and repository modules, 32.88 seconds,
deterministic, no seed. A second run reproduced all six rows. See the [result rows](results/2026-12-03-sparse-pairs.json).
Primary sources inspected 2 December 2026 UTC at
[28c5bc5](https://github.com/solresol/scholz-brauer/tree/28c5bc51104be5d964c467fb39d357815bd4bb58/scripts)
include the outer-box generator, gap-slice enumerator and sink classifier.
The latest linked weekly literature handoff is stale (13 November).
This experiment uses no external theorem or published chain data. The next
formal obligation is outer coverage for (8,27), starting with the projected
boxes and their role permutations.

## 2026-12-02 Sydney — interval exclusion for the 73- and 94-box pairs

All four ordered pairs with 60 through 99 common boxes after both odd-run
bounds fail the prescribed interval equation for Clift's selected 109 graph
at budget 108. The computational necessary domain falls from 220 to 216.
The formal domain remains 278. No signed cap test was needed on this slice.

| Ordered steps | Boxes before / after run bounds | Disjoint triples | Fingerprint matches | Exact halves | Admit seven translated exceptions |
|---|---:|---:|---:|---:|---:|
| (5,11) | 10,751 / 73 | 3,903,588 | 2,398 | 8 | 0 |
| (11,5) | 10,751 / 73 | 2,473,848 | 15,940 | 492 | 80 |
| (7,18) | 5,266 / 94 | 4,242,888 | 730 | 0 | 0 |
| (18,7) | 5,266 / 94 | 2,437,734 | 3,754 | 28 | 0 |

Each triple includes the choice of rectangle step. On (11,5), translation
alone leaves 80 placements. Testing all six orders of the remaining roles
and every anchor in the recovered half gives zero interval tuples.

Reproduce with
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 60 --max-boxes 99 --count-translates`.
Python 3.12.14, standard library and repository modules, 14.38 seconds,
deterministic, no seed. Inputs range over sorted positive dissociated
sextuples of sum at most 108, translations from zero through 108 minus the
sum, all 24 free-role orders and disjoint positions in 0..108. The bound
on each odd-run count is seven. The checker compares run parity with exact
peeling on every triple and verifies projected counts against the common-box
table. A second run reproduced every [result row](results/2026-12-02-sparse-pairs.json).

Primary project sources inspected on 2 December Sydney at
[da0934e](https://github.com/solresol/scholz-brauer/tree/da0934e5d26866a6b33bb7c122593eb52b646ea6/scripts):
`experiment_clift109_outer_boxes.py`, `experiment_clift109_gap_slice.py` and
`experiment_clift109_sink_classifier.py`. The latest linked literature
handoff is still dated 13 November. No external theorem or published chain
data enters this computation. The next formal obligation is executable
odd-run counting and outer coverage for (8,27).

## 2026-12-01 Sydney — four further ordered pairs fail the interval classifier

On live main at 394c782, 224 computational pairs remained. Exhausting all
pairs with 50 through 59 translated boxes after both odd-run bounds removes
four, leaving 220. These are computational exclusions for Clift's selected
109 graph at budget 108. The kernel-checked necessary domain remains 278.

| Ordered steps | Boxes before / after run bounds | Disjoint triples | Fingerprint matches | Exact halves | Contain a translate of the seven exceptions |
|---|---:|---:|---:|---:|---:|
| (4,11) | 15,999 / 50 | 2,014,701 | 1,600 | 6 | 0 |
| (11,4) | 15,999 / 50 | 1,721,460 | 4,048 | 44 | 4 |
| (6,11) | 9,868 / 59 | 3,023,787 | 1,518 | 22 | 0 |
| (11,6) | 9,868 / 59 | 2,709,330 | 9,282 | 318 | 0 |

Counts of triples include the choice of rectangle step v and precede the
six assignments of the other free roles. In particular, translation alone
does not exclude (11,4). The prescribed-half classifier tried every role
assignment and each possible anchor in the recovered half, yielding zero
interval tuples across all four branches. Caps were not needed.

Reproduce with
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 50 --max-boxes 59 --count-translates`.
Python 3.12.14, standard library and repository modules, 11.65 seconds, no
seed. Inputs were sorted positive dissociated sextuples of sum at most 108,
all integer offsets from zero through 108 minus the sum, 24 free-role
assignments and disjoint positions in 0..108. Both odd-run bounds were seven.
The checker validates the projected counts and compares singleton run parity
with exact peeling on every disjoint triple. A second run reproduced every
row of the [output](results/2026-12-01-sparse-pairs.json).

Primary project sources inspected 1 December Sydney at 394c782:
[box domain](https://github.com/solresol/scholz-brauer/blob/394c782/scripts/experiment_clift109_outer_boxes.py),
[placement enumeration](https://github.com/solresol/scholz-brauer/blob/394c782/scripts/experiment_clift109_gap_slice.py),
[prescribed-half check](https://github.com/solresol/scholz-brauer/blob/394c782/scripts/experiment_clift109_sink_classifier.py).
The linked weekly handoff is still dated 13 November. No external theorem or
published chain data enters the experiment.

For the open (8,27) Lean branch, the projected count has a specific
evaluation obstacle: `oddRunCount` uses classical equality on quotient
classes. `runRoot_eq_iff` identifies these classes on nonnegative supports
for a positive step. Transporting counts of odd classes to counts of
distinct integer roots would allow evaluation on a single translated
support independently of the free-role permutation. The 23-box projection
and completeness of the row dispatch remain unproved.

## 2026-11-30 Sydney — translated exceptions exclude both 49-box branches

For Clift's selected 109 graph at budget 108, the ordered pairs (6,27) and
(27,6) both fail before signed cap testing. Each had 2,825 translated boxes
before assigning the four free roles and 49 after both odd-run bounds. The
following counts include the choice of v but precede the six permutations of
the three remaining roles.

| Ordered steps | Disjoint position triples | Fingerprint matches | Exact halves | Halves containing a translate of the seven exceptions |
|---|---:|---:|---:|---:|
| (6,27) | 3,313,518 | 238 | 92 | 0 |
| (27,6) | 1,921,374 | 3,540 | 2 | 0 |

The run checked singleton parity against exact peeling for every disjoint
triple. For each recovered half it tried mapping the singleton to each point
of the half and testing membership of all seven translated points. The full
prescribed-half checker also returned zero interval solutions. This removes
two more ordered pairs computationally, leaving 224. The formal domain
remains 278 and the (8,27) coverage proof remains open.

Reproduce with
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 49 --max-boxes 49 --count-translates`.
Python 3.12.14, standard library and project modules, 7.90 seconds, deterministic
with no seed. Inputs were all positive sorted dissociated sextuples of sum at
most 108 containing both steps, offsets from zero through 108 minus the sum,
all 24 free-role assignments, and disjoint exception positions in 0..108.
Both odd-run bounds were seven. The classifier checked the pre- and post-pruning
input counts against the stored common-box projection. See the
[exact output](results/2026-11-30-sparse-pairs.json).

Primary project sources inspected 30 November Sydney at commit 0492369:
[box generator](https://github.com/solresol/scholz-brauer/blob/0492369/scripts/experiment_clift109_outer_boxes.py),
[position and translate checks](https://github.com/solresol/scholz-brauer/blob/0492369/scripts/experiment_clift109_gap_slice.py),
[prescribed half](https://github.com/solresol/scholz-brauer/blob/0492369/scripts/experiment_clift109_sink_classifier.py).
The latest linked weekly literature handoff is dated 13 November and is stale.
This calculation uses no external theorem or published chain data.

## 2026-11-29 Sydney — the two 47-box branches fail at different stages

For Clift's selected 109 graph at budget 108, neither ordered step pair
(3,19) nor (19,3) yields an interval tuple. Each orientation has 163,824
role/offset inputs, of which 1,128 pass both odd-run bounds. Counts below
are position triples before the six permutations of the remaining roles.

| Steps | Disjoint triples | Fingerprint matches | Exact halves | Halves admitting translated exceptions |
|---|---:|---:|---:|---:|
| (3,19) | 2,346,708 | 96 | 32 | 0 |
| (19,3) | 1,075,776 | 36,504 | 636 | 92 |

The 92 reverse-order survivors show why translating all seven exceptions
alone cannot close that branch. The existing prescribed nineteen-weight
shape classifier returned zero tuples across all role assignments and anchors.
Neither branch reaches signed cap testing. This computational exclusion reduces
the necessary domain from 228 to 226; the kernel-checked domain remains 278.
The outer coverage proof for the 78 (8,27) rows remains open.

Reproduce with
`timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 47 --max-boxes 47 --count-translates`.
Python 3.12.14, standard library and existing project modules, 6.61 seconds,
deterministic (no seed). The common-box count selects both orientations.
Enumerated positive sorted dissociated sextuples of sum at most 108 containing
the two steps, every translation from zero through 108 minus that sum, all
roles and disjoint exception positions in 0..108 subject to both odd-run
bounds of seven. The scan checks the common-box projection counts and compares
run-based singleton selection against exact peeling. Full counts are in
[the result](results/2026-11-29-sparse-pairs.json).

Primary sources inspected 29 November Sydney at
[0f83058](https://github.com/solresol/scholz-brauer/tree/0f83058a5e2191d106303e98068ba3b71e1506eb):
[outer domain](https://github.com/solresol/scholz-brauer/blob/0f83058/scripts/experiment_clift109_outer_boxes.py),
[position and translate tests](https://github.com/solresol/scholz-brauer/blob/0f83058/scripts/experiment_clift109_gap_slice.py),
[prescribed half classifier](https://github.com/solresol/scholz-brauer/blob/0f83058/scripts/experiment_clift109_sink_classifier.py).
The linked weekly literature checkpoint is still dated 13 November and is stale.
This calculation uses no external theorem or published chain data.

## 2026-11-28 Sydney — isolated points exclude 64 fingerprint matches on (8,27)

After deleting the translated box and the seven exceptions, any point x in
an unrestricted half together with its translate must have x−27 or x+27 in
the remainder. This necessary condition follows from multiset membership
even with repeated or signed weights. The new certificate gives one isolated
point for each of 64 concrete rows. `isolated827_no_half` excludes all halves
on each row. `isolated827_no_interval` applies the result to any matching
gauge coordinates, including every permutation of the unassigned roles.

The deterministic replay enumerates positive sorted dissociated sextuples
containing 8 and 27 with sum ≤108, offsets from 0 through 108 minus the
sum, and the four possible rectangle steps. With both odd-run bounds ≤7,
it checks the disjoint positions and signed fingerprint before comparing the
full surviving halves and least isolated witnesses to the Lean literals.
Of the 78 matches, 10 have two isolated points, 14 have four, 24 have six,
12 have eight, and four have ten. The remaining 14 have none and reproduce
the earlier nineteen-weight halves exactly. Run
`timeout 120 python3 scripts/check_clift109_sparse827_rows.py` (4.53 s,
Python 3.12.14, standard library and existing project modules, no seed).

The certificate checks individual rows. Exhaustiveness of the 78 rows is
still computational. The next obligation is to transport every actual tuple
through the outer box and position enumerators into their union. The domains
remain 228 ordered pairs computationally and 278 in Lean. The full selected
graph exclusion and the conjecture remain open in this development.

Primary project sources inspected on 28 November Sydney at
[6fae668](https://github.com/solresol/scholz-brauer/tree/6fae668b3e5cb947e835dc545157ca3fedbb6103):
[the outer domain](https://github.com/solresol/scholz-brauer/blob/6fae668/scripts/experiment_clift109_outer_boxes.py),
[exact scan](https://github.com/solresol/scholz-brauer/blob/6fae668/scripts/experiment_clift109_gap_slice.py),
[translated-exception hypotheses and rows](https://github.com/solresol/scholz-brauer/blob/6fae668/lean/ScholzBrauer/Clift109TranslatedExceptions.lean).
The latest linked weekly handoff is still 13 November and is stale. This
increment uses no external theorem or published chain data.

The published startup check passed. The pinned Lean 4.27.0 target build
completed all 1,098 jobs (45 s for the new module). Repository integration,
`python3 scripts/verify_integration.py --output /tmp/sb28-integration.json`,
passed in 241.08 s, including the full build and all 506 axiom audits.

## 2026-11-27 Sydney — six more ordered pairs fail the translated-exception test

The common-box table has six ordered pairs in the next band (24–38 boxes
after both odd-run tests). The exact interval scan covers every positive
dissociated six-dimension set containing the two steps with sum ≤ 108,
every translation from zero through 108 minus that sum, and all remaining
role assignments. Across 872,352 role inputs, the two odd-run bounds retain
4,608. The 9,223,110 disjoint position triples give 485,738 fingerprint
matches. Run parity and independent peeling agree on every singleton.

| Ordered steps | Triples admitting a half | Triples admitting a seven-weight translate |
|---|---:|---:|
| (1,7) | 24 | 0 |
| (7,1) | 0 | 0 |
| (3,17) | 30 | 0 |
| (17,3) | 418 | 0 |
| (6,54) | 40 | 0 |
| (54,6) | 34 | 0 |

For each surviving half H and exception set E with singleton z, test every
a in H for E − z + a ⊆ H. The seven-weight necessity theorem applies with
a = A3. This test is independent of the six remaining role orders. The full
prescribed-half classifier also ran on all 3,276 role expansions and returned
no interval configuration. The computational necessary domain falls from
234 to 228. The Lean domain remains 278. The next proof obligation is outer
coverage for (8,27), where the fourteen listed triples already fail in Lean.
No cap or orientation computation is needed for these six exclusions.

Reproduce with `timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py --min-boxes 24 --max-boxes 38 --count-translates`.
Python 3.12.14, standard library and project modules, deterministic, no seed,
12.59 seconds. [Full counts](results/2026-11-27-sparse-pairs.json).
A separate replay rebuilt each box and half at the role-expanded classifier
entry and obtained zero translating anchors on all 3,276 calls. The previous
two sparse bands reproduced their saved rows with the default counting mode.
As a positive control, `classify_slice(1,51,(2,4,23,8),count_translates=True)`
found 208 of 638 halvable triples passed translation and recovered 64 interval
tuples including the first saved October 18 configuration.

Primary project sources read on 27 November Sydney at revision 812d683a:
[common-box input](https://github.com/solresol/scholz-brauer/blob/812d683a/results/2026-11-13-common-box.json),
[interval scan](https://github.com/solresol/scholz-brauer/blob/812d683a/scripts/experiment_clift109_gap_slice.py),
[translated-exception theorem](https://github.com/solresol/scholz-brauer/blob/812d683a/lean/ScholzBrauer/Clift109TranslatedExceptions.lean).
The latest linked weekly handoff remains 13 November and is stale. This
experiment uses no external theorem or published chain data. The published
theorem-provers startup check passed with the existing pins. Repository
integration (`python3 scripts/verify_integration.py --output /tmp/sb27-integration.json`)
passed in 312.09 seconds, including the Lean 4.27.0 build and all 503 audits.

## 2026-11-26 Sydney — seven compulsory weights exclude the (8,27) half fixtures

If the three exception starts are r, s and z, their common shift is
p = z − A3. Subtract p from each of the seven actual exceptional positions.
All seven results must belong to the prescribed nineteen-weight sink half:
the rectangle comes from the zero term in the A1 block, the pair from
the zero term in the A2 block, and the singleton from the A3 block.
`translatedExceptions_mem_half` proves this directly for signed coordinates.

For each of the fourteen (8,27) position triples found on 25 November,
`sparse827_halves_checked` verifies the multiset partition of 0 through 108
with the displayed unrestricted half and checks every anchor in that half.
None contains the requisite translate. Positive-step injectivity identifies
this witness with any putative prescribed half. Thus `sparse827_no_interval`
excludes all six orders of the remaining roles for each triple, using the
permutation invariance of subset sums. The box dimensions are
{1,5,8,11,27,54} and the translation is 1. No orientation or cap assumption
is needed. The fourteen-row outer coverage remains computational, leaving
278 ordered pairs in the Lean domain and 234 in the computational domain.

Primary project sources inspected at revision `0f1ef326` on 26 November
Sydney: the [previous exact scan](https://github.com/solresol/scholz-brauer/blob/0f1ef326/results/2026-11-25-sparse-pairs.json),
[ordered gap-slice enumeration](https://github.com/solresol/scholz-brauer/blob/0f1ef326/scripts/experiment_clift109_gap_slice.py),
and [signed half and injectivity theorem](https://github.com/solresol/scholz-brauer/blob/0f1ef326/lean/ScholzBrauer/Clift109Halving.lean).
Replayed the (8,27) slice over every sorted positive dissociated dimension
list with sum at most 108 containing both steps, using the existing
`dimensions(6,1,108)` and `classify_slice` with its classifier callback
collecting inputs. This recovered 84 role inputs in 4.30 seconds (wall
time including interpreter startup); the fourteen half witnesses themselves
are explicit Lean inputs. The linked weekly literature handoff is stale
(13 November). This proof uses no external theorem or published chain data.

The published startup gate passed. The pinned Lean 4.27.0 `lake build`
passed all 1191 jobs (5.8 seconds for the new module). The repository check
`python3 scripts/verify_integration.py --output /tmp/clift-nov26-integration.json`
passed in 303.63 seconds with Python 3.12.14, including all 503 axiom audits.
The three new public theorems use only `propext`, `Classical.choice`, and
`Quot.sound`. Reproduction is
deterministic and requires no seed. Next, certify that the (8,27) outer
branch either fails halving or reaches one of these rows.

## 2026-11-25 Sydney — an unrestricted half survives on the (8,27) branch

Exhausted both step orders of {6,14}, {7,11}, and {8,27}, the complete
next band of the common-box table (9 through 23 boxes after both odd-run
tests). Each ordered pair used all positive dissociated six-dimensional
boxes of dimension sum at most 108 and every translation from 0 through
108 minus that sum. Both packing and odd-run projections matched the
13 November counts. There were 758,256 role inputs, 2,880 after the odd-run
tests, and 3,799,692 disjoint rectangle/pair/singleton triples before final
role expansion. The signed fingerprint accepted 3,604. Independent peeling
and run parity agreed for every deletion.

Only (8,27) admitted an unrestricted half: 14 position triples, each with
six remaining role assignments. None realized the prescribed nineteen
weights. Five ordered pairs thus close by singleton pruning, and the sixth
requires a stronger test. This reduces the computational necessary domain
from 240 to 234. The Lean domain remains 278. No cap calculation was needed
for these six pairs. For the Lean outer-branch work, the five empty
singleton branches are candidates for kernel evaluation; (8,27) supplies
a separate test of the prescribed-half stage. A converse to the run filter
would certify existence of unrestricted halves but would leave that stage open.

Reproduce with `timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py
--min-boxes 9 --max-boxes 23` (single shell line). Python 3.12.14, standard
library and project modules, deterministic, no seed, 6.87 seconds.
[Per-pair counts](results/2026-11-25-sparse-pairs.json).
Default arguments reproduced the six earlier rows exactly. A second run
wrapped each call to `classify` in the gap-slice module with an equality
check against `experiment_clift109_sink_classifier.direct(box,r,s,z)`.
All 84 comparisons passed in 32.50 seconds including the outer scan.
This independently tries every anchor from 0 through 108 and every q from
−108 through 108, replaying the full interval for each candidate.

Primary sources checked 25 November 2026 Sydney: the repository's
[fixed-box classifier and direct enumeration](https://github.com/solresol/scholz-brauer/blob/a9d7531462437813f2af8921c14d47083bfc6934/scripts/experiment_clift109_sink_classifier.py)
and [singleton necessity theorem](https://github.com/solresol/scholz-brauer/blob/a9d7531462437813f2af8921c14d47083bfc6934/lean/ScholzBrauer/Clift109Singleton.lean).
The former checks actual disjoint interval positions and all nineteen
weights; the latter assumes a matching box, positive sink step and full
interval equation. The linked weekly literature checkpoint still ends
13 November. No external theorem or published chain data enters this scan.
The published startup check passed with the retained pins.

## 2026-11-24 Sydney — executable singleton pruning in Lean

For a positive step on a finite multiset of nonnegative integers,
`runRoot_eq_iff` proves that walking backwards to the first missing
predecessor labels members equally exactly when they belong to the same
step-connected component. The walk terminates by decreasing the natural
value of its current weight. The executable filter counts each represented
root and the weights below the proposed singleton in its own run.
`singletonRunFilter_of_tiling` proves necessity for every duplicate-free
translated double plus singleton. It assumes no upper bound on the weights.

`sinkRunPositionChoices_complete` applies that test to the actual remainder
after the box, rectangle and pair are removed. For every matching prototype
and every full interval tuple with positive sink step, the actual triple
survives both the existing fingerprint and the new filter. A smoke check at
step 2 retained precisely 0 and 4 on [0,4], and no singleton on {0,4}.
No new pairs were counted. The computational domain remains 240 and the
Lean domain 278. Constructing a half from parity, checking remaining boxes,
and enforcing the prescribed half and signed caps are open.

Reviewed the [primary Lean definitions and prior exact experiment](https://github.com/solresol/scholz-brauer/tree/0c8dd6316f8ae1b58e25e3deee54ee4f7a36ca2c)
on 24 November Sydney. The linked weekly human-literature checkpoint still
ends on 13 November. No external theorem or published chain data was needed.
Used the prepared Lean 4.27.0 and locked mathlib with the published startup
check and full Lake build (1,190 jobs). The repository integration command
`python3 scripts/verify_integration.py --output /tmp/clift1124-integration.json`
passed in 310.50 seconds, including the allowlist audit of 500 theorems.

## 2026-11-23 Sydney — six global ordered-pair eliminations by singleton pruning

Both orders of each of {7,9}, {8,11}, and {8,18} fail the sink singleton
test for every box. These are all ordered pairs with one through eight
surviving translated boxes in the 13 November common-box table. For each
pair the suffix generator enumerated every six-dimensional dissociated box
with positive dimensions, sum at most 108, and all translations from zero
through 108 minus the sum. The two independent November 13 projection
counts (packing and both odd-run tests) were reproduced for every pair.

Across 1,321,296 ordered box-role inputs, 864 pass both odd-run tests.
Enumerating the actual disjoint rectangle, pair and singleton in [0,108]
gave 1,306,266 position triples before expanding the final three roles.
928 match the signed fingerprint. Zero pass deletion and unrestricted
halving; the unique-odd-run test agrees with bit peeling on every deletion.
Thus the obstruction already occurs before the nineteen-weight shape and
caps. The computational necessary domain drops from 246 to 240. This does
not change the 278-pair Lean theorem or establish the budget-108 exclusion.

Reproduce with `timeout 300 python3 scripts/experiment_clift109_sparse_pairs.py`.
Exact integers, Python 3.12.14, standard library and existing project modules,
deterministic with no seed. Per-pair counts and elapsed seconds are in
[the report](results/2026-11-23-sparse-pairs.json). The published startup
gate passed with the existing 4.27.0 pin. No new Lean theorem or dependency.

Primary implementation and hypotheses were checked on 23 November Sydney
against [base 0b39f9c](https://github.com/solresol/scholz-brauer/tree/0b39f9c061bcc04da4c03fe3ad725955f12d154f):
Clift109OuterBoxes requires positive dissociated interval-box dimensions;
Clift109Singleton requires a positive sink step and the full interval;
the gap-slice checker tests the complete prescribed half on every successful
deletion. The November 21 supplied weekly handoff found no change; the
repository's linked human-literature checkpoint still ends November 13.
No external theorem or published chain data was used. Next construct the
initial unrestricted half from run parity alone, then certify singleton
pruning in the complete outer classifier and retain prescribed-half and cap
checks on surviving branches.

## 2026-11-21 UTC / 22 November Sydney — moving a singleton and closing one dimension set

For a duplicate-free translated double plus a singleton at z, with positive
step d, membership of z+d forces it to be a base weight. Its predecessor z
is already occupied by the singleton. Replacing base z+d by z therefore
moves the singleton to z+2d and preserves the entire multiset.
`singleton_slide` constructs this half. By induction, `singleton_slide_many`
realizes z+2nd for any natural n provided each of the n intervening odd-index
weights belongs to the initial multiset. This is a local converse starting
with a known unrestricted tiling. Obtaining a first tiling directly from
the run parity test, recovering the prescribed half, and solving caps are
separate obligations.

Extended the 19 November exact scan of dimensions {2,3,4,8,16,32} to
all 30 ordered step choices, 24 permutations of the remaining roles and
translations 0 through 43. Of 31,680 inputs, 9,216 pass both odd-run bounds.
Before expanding the last three roles, the scan tests 36,997,116 disjoint
rectangle/pair/singleton triples. The signed fingerprint retains 645,162.
Exactly 10,492 admit an unrestricted half, including 5,636 in the exchanged
(3,2) slice. The run test and independent bit peeling agree on every deletion.
The prescribed-half classifier returns zero whole-interval tuples. This
computational result closes one of the 31,048 dimension sets including
its top-pinned cases. It removes no ordered step pair globally. The general
budget-108 Lean exclusion remains open and the exact minimum 109 is computational.

Reproduction from the repository root:
`timeout 1200 python3 scripts/experiment_clift109_gap_slice.py --all-roles`.
Python 3.12.14, standard library, exact integers, deterministic, no seed.
The 30 measured slice runtimes sum to 29.83 seconds. The saved
[per-pair counts](results/2026-11-22-gap-all-roles.json) reproduce the 19 November
(2,3) row. The October fixture file has no tuple with this dimension set.
Neither fixture completeness nor cap feasibility is assumed.

Primary sources accessed 22 November Sydney at
[21cf296](https://github.com/solresol/scholz-brauer/tree/21cf2961fd4291af02d8da4bc3ac688c9ea0130c)
were the project's singleton, odd-run, sink-position and outer-box reductions,
the gap-slice driver and the fixed-input prescribed-half classifier. The
Nov 21 weekly handoff supplied with this run reports no relevant new result.
The [repository handoff](results/2026-11-06-literature-review.md#13-november-2026-checkpoint)
still ends on Nov 13. No external theorem or published chain data is used.
The published startup gate and pinned Lean 4.27.0 build passed (1,190 jobs),
using the existing mathlib a3a10db0e9d66acbebf76c5e6a135066525ac900.
The full audit passed the repository allowlist for all 497 entries. Both
new theorems use only propext, Classical.choice and Quot.sound.

## 2026-11-20 UTC — kernel-checked necessary singleton-position rule

For every exact interval tuple with positive sink step, remove its box,
actual rectangle and actual pair. In the remaining multiset, the run
containing the actual singleton is the unique odd run. The number of
weights in that run strictly below the singleton and the number strictly
above it are both even. This quantifies over all interval tuples and is
independent of the (2,3) slice. It gives a rejection condition for the
outer classifier. Its converse and an executable run filter remain open.

The generic lemmas use the existing step-connected component quotient.
A translated pair contributes twice to its component count. In the
singleton's component its endpoints are congruent to the singleton
modulo the step. A one-step pair therefore cannot strictly straddle the
singleton, and duplicate-freeness rules out equality at either endpoint.
Counting pairs separately on either side gives even cardinalities.
The interval specialization cancels the placed rectangle and pair to
identify the residual multiset with the prescribed sink double plus
the singleton. This uses the interval equality, without assuming an
exclusion or searching candidate labellings. The computational minimum
109 and the open Lean budget-108 exclusion retain their previous status.

Primary inputs read 20 November 2026 at
[checkout c7a9a07](https://github.com/solresol/scholz-brauer/tree/c7a9a0793177a253ebeb8eac47585a8789cbf8b3)
were the 19 November slice report and script, the project's run and
sink-position definitions, and the weekly handoff dated 13 November.
The checkout contains no newer weekly handoff. This proof uses no
external mathematical theorem from that review or published chain data.

The published startup check passed. With pinned Lean 4.27.0 and mathlib
`a3a10db0e9d66acbebf76c5e6a135066525ac900`, the guarded `lake build` in
`lean/` passed all 1,190 jobs in 7.17 seconds using the prepared cache.
The full `lake env lean Audit.lean` passed in 33.18 seconds. All three
new public theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`. No experiment was rerun.

## 2026-11-19 UTC — exact singleton pruning on the relaxed (2,3) dimensions

All 1,056 ordered box inputs obtained by holding (u,d1)=(2,3) and permuting
4,8,16,32 over v,w,d2,d3, with every translation 0..43, pass both odd-run
bounds. None has a prescribed interval output. This extends the single relaxed
compatibility fixture to its whole dimension set for this ordered pair.
It includes the top-pinned translation 43. Other dimensions and the exchanged
step order remain outside this calculation.

After removing the box, rectangle and pair, a singleton deletion permits
exact step-d1 halving iff there is one odd-length run and the singleton has
even zero-based index within it. Indeed, deletion splits its run into two,
and halving requires every remaining run to have even length. On all
4,874,064 disjoint (r,s,z) choices (grouped by t,v), this rule agreed with
direct bitmask peeling. The alternating fingerprint admitted 136,280 choices,
of which exactly 1,444 permitted halving. Each was fed to the existing full
classifier for all six remaining role orders. No cap test was needed on this
slice. The deletion rule also agreed with peeling on every subset of 0..7
and every step 1..8 (2,048 comparisons). These are deterministic Python
checks. Kernel certification of the deletion rule and its use in the complete
outer classifier remains open.

Reproduce from the repository root with
`PYTHONDONTWRITEBYTECODE=1 timeout 240 python3 scripts/experiment_clift109_gap_slice.py`.
Python 3.12.14, standard library and project modules, no seed, 5.784 seconds.
[Saved counts](results/2026-11-19-gap-slice.json).
Primary inputs consulted 19 November 2026 at
[revision 58f1022](https://github.com/solresol/scholz-brauer/tree/58f1022daa5336285a76076252cf23a123693c98):
the 13 November weekly checkpoint and relaxed witness, and 17 November outer
coverage. The checker replays the relaxed witness using both actual placements.
No external theorem or published chain data enters the calculation.
Live main equalled the clean checkout, with no cap-flow draft in the working
tree or stash. The published startup check passed with the installed exact
pins. No Lean source changed. The selected-graph budget-108 exclusion and the
complete outer interval-output obligation remain open in Lean.

## 2026-11-17 UTC — complete outer box-role input coverage

The authorized 17 November 21:00 UTC / Wednesday 18 November Sydney run advances
Lean exclusion of budget 108 for Clift's selected 109 graph. Thirteen new public
theorems prove complete OUTER input coverage and transport it through the existing
actual-position and prescribed-half classifier. `Clift109OuterBoxes.lean` proves
an exact iff for the generic sorted dissociated dimension generator, permutation
invariance of subset sums with multiplicities, all ordered role/translation
coverage and soundness, and agreement with the original natural gap/offset
readout. Every original budget-108 labelling reaches a generated box, the checked
278-pair domain, both odd-run bounds, its actual sink positions and the full
nineteen-weight shape. The twelve critical families transport to that same box,
retaining cap saturation and zero caps away from the critical path. Visiting 8
pins its translated span at 108; missing 8 retains 5,7,15. Existing all-64-oriented
signed gauge/cap constraints remain subsequent tests. Two small kernel dimension
checks and replay of the earlier ordered box preserve roles, including w/d3.

This proves complete input coverage, NOT classification of every outer interval
output or a new cap exclusion. The global minimum 109 remains computational;
pair domains remain 278 kernel-checked / 246 computational. No new pair removal,
Scholz instance, universal lift, novelty or minimum Mersenne-length claim.

A complete new suffix generator agrees with the existing independent prefix
bit-popcount generator on all 31,048 dimension sets; each output's 64 subset
sums is separately replayed. There are 263,256 set/translation pairs. Lean
`#eval` also returns 31,048 in 159.303 guarded seconds; this cardinality remains
computational. The generator definition is unchanged after that evaluation;
subsequent module changes add proof declarations only. All 216 saved fixtures
at 48 ordered role inputs lie in the proved domain; their output completeness
is not assumed. Bounds: six positive dimensions, total at most 108, all allowed
translations, 278 necessary ordered step pairs. Reproduce with
`PYTHONDONTWRITEBYTECODE=1 python3 scripts/experiment_clift109_outer_boxes.py
--output /tmp/outer-boxes.json` at an unused path. Python 3.12.14, standard
library/existing module, no seed, 90-second bound, 9.153 seconds; source hashes,
commands, output digest and timing accompany the result. Existing-output
refusal preserves bytes. The unchanged graph checker rechecks all 3,456 negative
cycles, its 120-addition replay and seven corruptions.

The remaining certification scale is now explicit: 189,544,320 ordered roles
with translations before filters, 60,622,992 after the checked pair domain.
Fresh packing projections agree with the saved independent exact counts. Saved
common-box odd-run counts further project to 7,749,936 ordered role inputs, or
984,480 in the top-pinned branch. Those odd-run counts are NOT rerun and remain
computational. They are not feasible labellings or a kernel 246-pair reduction.
The remaining obstacle is scalable kernel certification of pruned outer branches,
their interval outputs and cap systems, especially small-step compatibility.

Read START.md; no applicable AGENTS.md or checkout `.agents/skills` is present.
Clean work, correct exact solresol origin, fetched/live main and HEAD all equal
587fd0e21d5e23e84849f284b038ede18d2f8726 at entry; equal ancestry and ff-only
update verified. No competing local research process/marker; this run uses an
exclusive checkout-local marker. The full published startup gate passes before
Lean. Reuse installed absolute Lean/Lake 4.27.0, prepare.env_for('scholz'), two
threads, isolated cache, 2 GiB reserve and 12 GiB RSS guard. Build the one missing
exact-pinned Mathlib permutation object in this checkout only: 502 jobs, 6.013
guarded seconds. All Lean/mathlib/Lake/manifest pins and clean dependency sources
are preserved. New modules: 13.020 guarded seconds. Final full build: 1,189 jobs,
5.008 seconds. Fail-closed audit: all 492 entries, 39.055 seconds, only propext,
Quot.sound and Classical.choice, including all thirteen new public theorems and
private dependencies. No placeholder, project axiom, native theorem acceptance
or target assumption. Only the old generated simp warning remains. Initial
elaboration/API errors are corrected; no timeout is interpreted as exclusion.

Read the 13 November human literature handoff, four UTC dates old; retain
HAL/publisher access limitations. No external theorem is relied on and no broad
search is repeated. Fresh 17 November access to Clift's primary page and selected
PNG matches the prior hashes; reuse the existing graph reconstruction without a
fresh visual-inspection claim. All eleven selected sums and all sixteen published
ordered 5,784,689 chains pass fresh witness checks. URLs, versions/hashes, access
date and scope are in data/2026-11-17-outer-boxes-sources.json. Published optimality
is not assumed. No sibling, shared runtime, environment, credential, schedule or
user-machine changes; no whole-integration or remote-CI claim.

See [result and next obligation](results/2026-11-17-outer-boxes.md). Next: certify
pruning/evaluation of the staged complete outer domain, the remaining prescribed
interval outputs and their signed cap systems. Keep both halves, both odd-run
bounds, twelve families, all 64 orientations and the distinct top/missing-8
branches. The 32 common-box removals need certification if used; saturated-residue
pruning is inactive below seven odd residues, and (2,3) remains open.

## 2026-11-16 UTC — complete fixed-box positions and local cap exclusion

The authorized 16 November 21:00 UTC / Tuesday 17 November Sydney run advances
kernel exclusion of a 108-doubling labelling for Clift's selected 109 graph.
`Clift109SinkPositions.lean` proves complete actual sink-position coverage at
arbitrary fixed seven box roles, using staged multiset inclusion, the existing
signed fingerprint and the full prescribed nineteen-weight classifier.
When seven exceptions must supply seven odd residues, a new general cardinality
argument forces every exception into those residues. Exact halving also makes
an interval tuple unique once box roles, actual positions and anchor are fixed.
Both coverage and classification transport to original budget-108 labellings.

For ordered roles (u,v,w,d1,d2,d3,t)=(1,2,4,51,23,8,0), kernel checks reduce
all actual positions to six inputs and then exactly four complete coordinate
tuples. The list has an exact membership iff with the interval equation,
without assuming a saved fixture enumeration. Four separate cap-check modules
exclude all 64 orientations of each tuple, every endpoint-fixed integer gauge,
and every natural cap allocation of budget at most 108. Linear arithmetic uses
all 22 existing oriented edge constraints. `sink_position_box_no_budget`
therefore excludes EVERY original budget-108 labelling at these seven roles.
Twenty public theorems and their private dependencies enter the axiom audit.
This is one fixed-role subclass, not a pair removal; swapping w/d3 is another
input. The global minimum 109 remains computational and the necessary pair
domains remain 278 kernel-checked / 246 computational. No new Scholz instance.

The bounded driver scans every structural position placement at 48 saved
box-role inputs and the relaxed (2,3) example's box: 1,157,247 placements.
Pruned and unpruned scans recover exactly the 216 saved interval configurations
at those 48 choices. The relaxed box has no interval completion at ANY actual
positions computationally, with 1,089 remaining fingerprint inputs. The scans
share the existing full-shape classifier; they are not independent acceptance
algorithms and do not prove outer box completeness. Bounds: interval 0..108,
all disjoint seven-point shapes in the 45-point complement, 49 fixed role inputs;
Python 3.12.14, standard library/existing modules, no seed, 120-second bound,
26.078 seconds. Reproduce using
`PYTHONDONTWRITEBYTECODE=1 python3 scripts/experiment_clift109_sink_positions.py
--output /tmp/sink-positions.json` at an unused path. Exact input hashes,
per-role counts, position digests and accepted tuples accompany the result.
The saved graph regression independently rechecks all 3,456 negative cycles,
120-addition replay and seven corruption controls; no global optimum is promoted.

Read START.md; no applicable AGENTS.md exists. Clean work, fetched origin/main
and live main equal 2ee054076c137817a15bb22f5a0cffac95321179 at entry. Verify exact
solresol origin, ancestry and the ff-only update. No competing local process or
marker is found; this run uses an exclusive checkout-local marker. The full
published startup gate passes before Lean. Reuse installed absolute 4.27.0
Lean/Lake, prepare.env_for('scholz'), two threads, isolated cache, 2 GiB reserve
and 12 GiB process-group RSS guard. All Lean/mathlib/Lake/manifest pins remain
unchanged. Final build, individual cap builds, fail-closed audit and runtime/
source-hash verification are saved with the result. Final incremental build:
1,186 jobs in 4.003 guarded seconds. Cap batches: 108.074, 105.062, 106.074,
104.085 seconds; composition: 4.005 seconds. Fail-closed audit: all 479 entries
in 28.349 seconds, only propext, Quot.sound and Classical.choice, including all
new transitive dependencies. Only the old generated simp warning remains.
No placeholders, project
axioms, native acceptance or target assumption are introduced.

The monolithic position check hits the unchanged memory guard after about
104 seconds; separate rectangle branches and reifying their common remainder
still each time out at 300 seconds. Saturated odd-residue pruning reduces
33 rectangle starts to four, and the revised complete position module compiles
in 16 seconds. The combined cap command also hits 300 seconds; separate
64-orientation proof files keep each check within the same bound. Exact
commands and failure reasons are retained. No timeout establishes exclusion.

Read the 13 November weekly human literature checkpoint, three UTC dates old,
retaining HAL/publisher access limits. No external theorem or broad search is
used. Clift's primary page and selected PNG, accessed 16 November, match the
previous hashes; reuse the already checked graph without claiming a new visual
inspection. All eleven selected sums and all sixteen published ordered
5,784,689 chains pass fresh witness checks. Source URLs, versions, access time
and scope are in data/2026-11-16-sink-positions-sources.json. Published optimality
is not assumed. No sibling, shared runtime, environment, credentials, security,
schedule or user-machine change; no whole-integration or remote-CI claim.

See [result and next obligation](results/2026-11-16-sink-positions.md). Next:
prove complete OUTER box-role coverage, then certify the other position inputs
and cap systems, keeping both prescribed halves, both odd-run restrictions,
twelve critical families and 64 orientations. The 32 common-box removals remain
computational if used. Saturated-residue pruning is inactive for fewer than
seven odd residues; small-step compatibility, including (2,3), remains open.

## 2026-11-15 UTC — complete fixed-box sink interval classifier

The authorized 15 November 21:00 UTC / Monday 16 November Sydney run advances
Lean exclusion of a 108-doubling labelling for Clift's selected 109 graph.
Seventeen new public theorems turn the existing exact half reconstruction
into `sinkIntervalAnchors`: a sound and complete finite classifier for fixed
seven box-role coordinates and actual sink exception positions. It checks
the complete multiset partition and prescribed nineteen-weight shape, retaining
at most two anchors. The exact iff quantifies over all coordinate tuples at
those inputs; it is not a moment-only relaxation. Completeness requires
positive d1, and every original budget-108 labelling is retained. Accepted
anchors satisfy 0<=a and a+d1<109.

Kernel evaluation returns exactly {22} for one saved interval fixture and
the empty set for the earlier relaxed common-box example at positions
(66,69,1). A resulting theorem rules out EVERY interval completion of that
fixed example, even with a different anchor. It does not remove the whole
pair (2,3). Outer box/position coverage and cap exclusion remain open.
The pair domains remain 278 kernel-checked / 246 computational; the exact
minimum 109 remains computational, without a new Scholz instance.

A bounded fixture check recovers all 216 saved interval tuples, one anchor
each, and rejects 648 invalid partitions. Independent direct anchor/q
enumeration on three fixed inputs checks 23,653 coordinate pairs each and
agrees on the entire accepted tuple list. Bounds: anchor 0..108, q -108..108,
interval 0..108; Python 3.12.14, standard library and existing modules,
no seed, 60-second timeout, 1.147 seconds. Reproduce with
`PYTHONDONTWRITEBYTECODE=1 python3 scripts/experiment_clift109_sink_classifier.py
--output /tmp/sink-classifier.json` at an unused path. The saved graph
regression separately verifies 3,456 negative cycles, 120-addition replay,
and seven corruptions. No outer enumeration is repeated or certified here.

Read START.md; no applicable AGENTS.md is present. The full published startup
gate passes before Lean. Clean work, fetched origin/main and live main equal
2e9f5b5693abb125e2c5ace067106b6bcf469690 at entry; exact solresol origin and
ancestry are verified, and the ff-only update is already current. No competing
research process/marker is found; a local exclusive marker protects this run.
Use the installed absolute 4.27.0 tools with prepare.env_for('scholz'), two
threads, isolated cache, 2 GiB reserve and 12 GiB RSS guard. Final recorded
incremental build: 1,179 jobs, 3.003 seconds; the two new modules were compiled
successfully beforehand. Fail-closed audit: 459 entries, 34.048 seconds,
including seventeen new public theorems and transitive dependencies, with
only propext, Quot.sound and Classical.choice. No placeholder, project axiom,
native shortcut or target assumption. Only the old generated simp warning
remains. Lean/mathlib/Lake/manifest pins remain unchanged. An initial
simplifier attempt exhausted its heartbeat limit; ordered rewriting resolves
it without raising the theorem's limit. No timeout is used as an exclusion.

Read the current 13 November human literature checkpoint, two UTC days old,
with existing HAL/publisher full-text limitations. No external theorem or
broad search is used. Clift's undated primary page and selected PNG are
accessed 15 November: hashes match the previous source record; the existing
diagram reconstruction is reused without a fresh visual-inspection claim.
All eleven selected sums check. All sixteen published 5,784,689 chains match
the archive and pass fresh strict 27-addition witness checks; published
optimality/exclusion are not assumed. URLs, versions, hashes and access time
are recorded in data/2026-11-15-sink-classifier-sources.json. No sibling,
published runtime, environment setting, credential or schedule changes;
no whole-integration or remote CI claim.

See [result and next obligation](results/2026-11-15-sink-classifier.md), fixture
JSON, build/audit logs and verification JSON. Next: prove outer box-role and
actual-position coverage, kernel-check surviving classifier inputs, and apply
the twelve critical families, 64 orientations and signed gauge/cap constraints.
The 32 computational common-box removals still need certification if used.

## 2026-11-14 UTC — prescribed sink-half recovery and at most two anchors

The authorized 14 November 21:00 UTC / Sunday 15 November Sydney run advances
Lean exclusion of budget 108 for Clift's selected 109 graph. Thirteen new
public theorems in `Clift109HalfReconstruction.lean` retain the prescribed
nineteen-weight sink shape. Its first moment recovers q from the actual
sink exception positions and A3 and forces an anchor residue modulo five.
Each anchor determines the whole coordinate tuple uniquely. Exact halving
of any original budget-108 labelling recovers nineteen bounded distinct
anchor candidates, including its actual A3.

The half factors into fixed fourteen- and five-weight shapes translated by
A3 and A3+q. Their first two moments force A3 to satisfy a quadratic with
leading coefficient 266. Lean proves that at most TWO anchors pass even
these moment tests for each fixed box-role/exception/half choice. Every
prescribed half passes. Signed weights and multiplicities are allowed in
the general lemma. The full nineteen-weight equality and the outer interval,
critical-family, orientation and cap classification remain obligations.
No pair is removed: 278 remains kernel-checked, 246 computational. The exact
minimum 109 remains computational; the full Lean exclusion is still open.

A bounded check reads the 216 saved interval fixtures, without repeating
any enumeration. Independent direct nineteen-anchor moment scans and exact
integer quadratic roots agree: the actual coordinates are recovered for all
216, with one passing anchor each. That uniqueness and fixture count remain
computational, without an enumeration-completeness theorem. All 432 q and
balanced endpoint corruption controls detect their intended moment changes.
Reproduce with `python3 scripts/experiment_clift109_half_reconstruction.py
--output /tmp/half-reconstruction.json` at an unused path. Python 3.12.14,
standard library/existing modules, no seed, 60-second bound, 0.102 seconds.
Commands, input bounds, source hashes and per-fixture anchors are saved.

The full published Start gate passes for all three projects before Lean.
Read START.md; no applicable AGENTS.md is present. Clean work, fetched and
live main initially equal e49500b296a35658d683b8c950dac3dd328498f8. Verify
origin `https://github.com/solresol/scholz-brauer.git` and equal ancestry;
the fast-forward-only update is already current. No competing research
process or marker is found; this run uses its own local exclusive marker.
The failed 13 November launch supplies no assumed increment. Keep all
Lean/mathlib/Lake pins and use the installed absolute 4.27.0 tools with
`prepare.env_for('scholz')`, two Lean threads, isolated cache, 2 GiB reserve
and 12 GiB RSS guard. The 300-second-bounded full build passes 1,177 jobs
in 16.013 seconds; the fail-closed axiom audit passes 442 entries in 27.027
seconds, including thirteen new entries and private dependencies, with only
propext, Quot.sound and Classical.choice. No placeholders, project axioms,
native acceptance or target assumptions. Only a pre-existing generated simp
warning remains. An unavailable optional tactic object is avoided by using
the installed ring tactic; no dependency preparation or pin change is needed.

Read the current 13 November literature checkpoint, one UTC day old, with
its recorded HAL/publisher access limits. No external theorem or broad search
is used. Clift's undated primary page and selected PNG are accessed 14 November:
content hashes match, the diagram is visually rechecked, all eleven selected
sums check, and all sixteen published 5,784,689 chains match the archive and
pass increasing-chain/27-addition witness checks. Published optimality and
exclusion are not assumed. See the dated source record for URLs, hashes,
versions and timestamp. No sibling, published runtime, configuration,
credential or schedule change; no whole-integration or remote CI claim.

See [result and next obligations](results/2026-11-14-half-reconstruction.md),
fixture JSON, build/audit logs, verification JSON and
[data source record](data/2026-11-14-half-reconstruction-sources.json).
Next: carry the two-anchor reconstruction into a sound finite interval
classifier, retain both prescribed halves and signed cap/critical constraints,
and separately certify the 32 common-box removals if they are used in Lean.

## 2026-11-13 — Friday — common-box refinement and a checked compatibility gap

The authorized 12 November UTC invocation advances the active selected-109
classification. **Independent complete C++ and Python counts retain 246 of
the 278 necessary ordered pairs** after requiring a common dissociated box
and both odd-run bounds. The 32 removals are computational, not yet Lean
theorems; the kernel-checked domain remains 278. Both algorithms agree on
all per-pair counts over 31,048 difference sets and 263,256 set/offset choices.
The top-pinned relaxation retains the same 246 pairs, without establishing
feasibility of the critical branch through 8. The branch missing 8 remains
separate. All 216 saved complete configurations are preserved.

The persistent pair (2,3) has 5,982 common boxes passing both odd-run bounds.
A bounded exploratory placement scan retains 4,633 boxes at a shared singleton,
or 4,235 when v and d2 must take distinct remaining roles. That single-algorithm
count is not independently certified. Its substantive consequence is a stronger
explicit obstruction to the relaxed proof strategy, now kernel checked:
`commonBoxExample=(2,16,8,3,4,32,0,-63,2,129,132,64)` has a common dissociated
64-point box and both ACTUAL exception multisets of one coordinate tuple,
at singleton 1. Both give exact interval partitions with separate nineteen-weight
halves, and both odd-run bounds hold. Neither half is the prescribed
`sourceHalf c` or `sinkHalf c`, and the coordinate interval equation fails.
Thus matching box, roles, exceptions and singleton still cannot replace the
prescribed half shapes. This is not a feasible labelling or Scholz counterexample.

`Clift109CommonBoxExample.lean` supplies six new public audited theorems, using
existing definitions, exact multiset checks and the proved odd-run bound.
Full guarded build: 1,176 jobs, 7.010 seconds. Fail-closed axiom audit:
429 entries, 22.017 seconds, only propext, Quot.sound and Classical.choice,
including transitive private dependencies. No placeholders, project axioms,
native evaluation or assumed target. One pre-existing generated simp warning
remains. Exact pinned Lean/Lake 4.27.0, mathlib and manifest are unchanged.
The absolute tools and `prepare.env_for('scholz')` use the isolated cache,
LEAN_NUM_THREADS=2, 2 GiB reserve and 12 GiB RSS guard. Small build/audit
commands have a stricter 300-second bound.

Reproduce the independent count with
`python3 scripts/experiment_clift109_common_box.py --output /tmp/common-box.json`
using an unused path. Python 3.12.14, C++17, standard library only, no seed;
180-second total, 30-second compilation and 60-second C++ bounds. Final run:
8.920 seconds, including direct witness replay, three corruptions and all saved
configuration checks. The exploratory C++ placement driver has a 120-second
bound and takes 1.149 seconds. Commands, compiler versions, hashes and bounds
are saved with the reports. Initial temporary probes had unused-variable and
misleading-indentation compiler errors; corrected drivers pass with warnings
treated as errors. No timeout or failed probe is an exclusion. The first
successful count is retained; the final report hashes the final Lean source.

The full published Start gate passes for all three projects using the repaired
prepared runtime. Read START.md; no applicable AGENTS.md or executor Start skill
is available, and Personal Context is unavailable. No environment repair,
installation, sibling edit, pin change or schedule change occurs. Clean work,
fetched origin/main and live main initially equal c5fa59e8faaf519785003049824527dcded639ff;
equal ancestry is verified before creating tracking main and preserving work.
Origin is exactly `https://github.com/solresol/scholz-brauer.git`. No competing
local research process or marker is found; this invocation acquires its own
exclusive marker. Only this checkout changes.

Read the latest committed weekly handoff, 6 November, six UTC days old, before
choosing work; retain its HAL and journal full-text limits. No external theorem
or broad literature search is used. Clift's undated primary account and selected
diagram are accessed 12 November UTC; both content hashes match prior access.
All sixteen published 5,784,689 chains match the saved ordered lists and pass
fresh increasing-chain/27-addition checks; all eleven selected-109 parent sums
check. The image viewer fails, so the matching diagram hash supports reuse
of the earlier visual reconstruction, not a new visual inspection. Published
optimality and exclusion are not assumed. URLs, timestamps, versions, hashes
and limitations are recorded in the dated source record.

The old alternating exporter reproduces all generated bytes and the 278-pair
input domain. The saved selected-109 regression passes 3,456 negative cycles,
the 120-addition witness replay and seven corruptions. Its exact minimum 109
remains computational; no completed search, whole integration or remote CI
is repeated or claimed. See [the result](results/2026-11-13-common-box.md),
its count/probe JSON, build/audit logs and verification record.

Next: certify the 32 common-box removals if useful, then retain the prescribed
nineteen-weight halves while combining actual exceptions, twelve critical
families, 64 orientations and signed gauge/cap constraints. The full Lean
108-doubling exclusion and any further Scholz instance remain open.

## 2026-11-12 — Thursday — mandatory startup gate blocked

The 11 November 21:00 UTC / 12 November 08:00 Sydney run makes **no
substantive mathematical progress**. The selected theorem-provers executor
starts, but the unchanged mandatory full gate exits 1:

```text
source /workspace/shared/theorem-provers/env.sh
PYTHONDONTWRITEBYTECODE=1 python3 /workspace/shared/theorem-provers/check.py
RuntimeError: Missing readiness receipt: /workspace/shared/theorem-provers/scholz-ready.json. Preparation did not complete. When repair is authorized, run python3 /workspace/shared/theorem-provers/prepare.py scholz, then rerun check.py. No installation attempted; do not fabricate a receipt.
```

Thesis and Littlewood pass their exact installed-tool, pin, dependency and
representative-import checks before this failure. Scholz's toolchain,
manifest and Lake configuration hashes match the reviewed allowlist; its
receipt, dependency/import readiness and project build are not established
by this run. No Scholz Lean build, axiom audit or exact experiment is run.

Read `START.md`, the referenced setup README, TODO, the latest result and
`Clift109Alternating.lean`. No applicable AGENTS.md is present. The setup
instructions require the full gate before Lean work and report missing
readiness instead of repairing it on ordinary startup. The named repair
command writes shared preparation state, including `scholz-imports.lean`
and, only after successful verification and build, `scholz-ready.json`.
That conflicts with this run's explicit read-only shared-state scope. No
preparation, replacement receipt, dependency installation, sibling edit or
environment/publication change is attempted. This repeats the reported
missing-receipt diagnostic; it does not invalidate or reproduce the passing
build and audit recorded on 10 November, or establish why readiness is absent
from this executor.

The authorized origin is `https://github.com/solresol/scholz-brauer.git`.
The clean `work` checkout and live main both equal
`d88e212bcf6c00a771922f220133af7c2218cb46`. No competing local research
process or research marker is present. After acquiring this run's exclusive
marker, fetch confirms the same main; equal ancestry is verified before
creating tracking `main`, preserving `work`. Only this checkout's research
documentation changes. All three Scholz pin hashes remain unchanged.

Read the 6 November weekly handoff, the latest linked weekly review, and
retain its HAL and publisher full-text access limitations. No external
theorem or published chain data is used, no new source access is claimed,
and no literature-wide conclusion is drawn from this blocked run.

The active mathematical obligation remains Lean exclusion of every
108-doubling labelling of Clift's selected 109 graph. The latest recorded
necessary domain is **278 ordered pairs**, including (2,3), rather than the
older 646-pair checkpoint. Its kernel checks and the separate computational
minimum 109 are prior evidence, not fresh verification today. First restore
genuine readiness through the separately authorized setup procedure and pass
the full gate. Then combine actual exception positions, a common dissociated
box, both odd-run restrictions, twelve critical families and 64 orientations
to finish interval/cap classification, keeping the branch through 8 separate
from the branch missing 8. No target assumption or proof standard changes.

## 2026-11-10 — Tuesday — kernel-checked alternating placement domain

The 9 November 21:00 UTC scheduled run kernel-checks the necessary reduction
from **344 ordered halving-step pairs to 278**, including transport to every
original budget-108 labelling of the selected 109 graph. The domain still
contains (2,3). This does not establish interval/cap feasibility, a sufficient
placement equivalence, the full 108-doubling exclusion or a new Scholz instance.
The exact graph minimum 109 remains a separate computational result.

`Clift109Alternating.lean` proves that translation by a positive regular step
negates a signed radix-four digit. Every regular pair therefore cancels from
the full-interval multiset equation. Three opposite-step pairs plus the actual
singleton must have the interval's exact signed sum. No injectivity or carry
assumption is used. A generic checker verifies the saved target, coverage of
all possible edge values, coverage of every two-edge sum, and all residual
singleton tests. Its Boolean classifier has no assumed sorting or correctness
property; the generator supplies data, not proofs.

Nineteen certificate modules kernel-check 48 directional domains: 34 empty
domains remove 52 ordered pairs, and seven unordered disjoint-singleton cases
remove another 14. `Clift109AlternatingDomain.lean` proves the 278 count and
the original-graph implication. The deterministic exporter reproduces all
generated bytes and compares the signed relaxation on all 344 inputs with
the preceding exact placement computation in 0.427 seconds, under a 60-second
bound, standard-library Python only, no seed. The saved selected-109 checker
passes all 3,456 negative cycles, the 120-addition witness replay and seven
corruptions; the preceding sparse proof exporter also passes. No completed
search, unrestricted solver or broad literature search is repeated.

The full published startup gate passes for all three projects. Clean work
equals freshly fetched origin/main at 64947275a177ca571c21bb1ef9111182d4136004;
verified ancestry before creating tracking main and preserving work. The
authorized origin, exclusive research marker and absence of a competing local
research process are checked. Only this checkout changes. Installed tools,
pins, dependency HEADs, shared caches, siblings, shared runtime and schedules remain
unchanged; no installation, preparation, receipt repair or publication occurs.

Large unsplit reductions were stopped as memory use grew; they are inconclusive.
Kernel-oriented integer comparisons, small named data blocks and composed
closed checks remove the observed reduction bottleneck without raising limits.
A conjunction-association error in proof assembly was fixed. A premature
file-layout change interrupted the batch at module 14 after eight modules
had passed; the grouped layout and successful outputs were restored. These
implementation failures do not change mathematical premises. The largest
successful module takes 84.065 guarded seconds. The final full build passes
1,175 jobs in **30.131 seconds**, and the fail-closed axiom audit passes
**423 entries** in **21.134 seconds**, including 58 new public entries and all
their dependencies. Only propext, Quot.sound and Classical.choice occur; no
placeholder, project-defined axiom, native proof shortcut or assumed target
is used. Reviewed pins, exact clean dependencies, shared deployment integrity
and five vendored hashes pass. Whole integration is not repeated: the unchanged
chain-9 timeout remains inconclusive. No remote CI success is claimed.

Read the 6 November weekly handoff and preserve its HAL/publisher access
limitations. Clift's primary account and selected diagram were accessed
9 November UTC; both hashes match the preceding access. Source versions,
URLs, dates, input bounds, commands, timings and build/audit evidence are in
`results/2026-11-10-alternating-domain.md` and its linked records.

Next combine the 278-pair domain and actual exceptional positions with one
dissociated box, both odd-run restrictions, twelve critical families and 64
orientations. Preserve the top-pinned branch through 8 and the branch missing
8 (which visits 5,7,15). Singleton agreement alone does not supply compatible
halves or feasible caps. This run stops at one coherent audited increment.

## 2026-11-09 — Monday — actual exception positions and shared singleton

The 8 November 21:00 UTC scheduled run advances the selected-109 Lean
exclusion. `Clift109PlacedPairs.lean` proves that every hypothetical
budget-108 labelling partitions [0,108] into 51 pairs at u, three pairs at
d1 and one singleton, and also into the reverse arrangement at the same
singleton A3+p. It proves distinctness and finite bounds on all seven
exceptions. The result retains the existing kernel-checked 344-pair domain;
no finite enumeration or target assumption enters the proof.

One bounded exact experiment evaluates all actual singleton positions in
both directions. C++ arithmetic-run peeling and independent Python integer
division agree on all 344 domains, examining 42,758,315 disjoint triples
each. Requiring a shared singleton leaves **278 ordered pairs**, removing
52 by an empty directional domain and 14 more by disjoint singleton domains.
For example (4,27) passes both individual tests but has no shared singleton;
(2,3) survives at every odd position 1..107. The 278 count is computational,
not kernel checked. The halves and other coordinates need not agree, so
neither box/cap feasibility nor the full selected-109 exclusion follows.

Direct set replay validates all 6,678 singleton witnesses. A third complete
matching recurrence agrees on 344 small cases (interval sizes 7,9,11,13),
four corrupt placements are rejected, and all 216 saved configurations
retain their 432 actual placements. The deterministic standard-library/C++
experiment takes 25.788 seconds within a 180-second bound, with no seed.
The existing 3,456 selected-109 negative-cycle regression and seven corruption
controls pass; the sparse proof exporter reproduces the unchanged 344-domain
sources. No completed graph enumeration or unrestricted solver is rerun.

The complete published startup gate passes, including Scholz; no receipt
repair, preparation, shared-state change or publication is needed. Clean
work at e82b987 equals freshly fetched live main. Verified equal ancestry,
created tracking main while preserving work, and held the repository research
marker; no competing research process was found. Origin is the authorized
HTTPS solresol/scholz-brauer repository. Only this checkout is edited.

Pinned standalone Lean passes in 3.003 guarded seconds. The full build
passes 1,153 jobs in 5.060 seconds, and the fail-closed axiom audit passes
365 entries in 19.054 seconds, including the three new public theorems and
their dependencies. Only propext, Quot.sound and Classical.choice occur.
An initial local proof had a shadowed membership-hypothesis name; renaming
that binder fixed elaboration before these successful checks. No placeholder,
project axiom, native decision shortcut, assumed exclusion or pin upgrade is
used. Exact clean dependency HEADs, reviewed pin hashes and five vendored
source hashes are rechecked. The unchanged chain-9 integration timeout is
not repeated; whole-project integration remains inconclusive. No remote CI
success is claimed.

Reviewed the 6 November weekly handoff, including its access limitations.
No new external theorem is used. Clift's primary account and selected diagram
are accessed 8 November UTC and both content hashes are unchanged. Source
versions, URLs, dates, commands, timings and exact evidence are in
`results/2026-11-09-placed-pairs.md` and its linked JSON records.

Next kernel-check the new finite placement reduction or combine its proved
predicates directly with the actual box, both odd-run restrictions, twelve
critical families and 64 orientations. Preserve the top-pinned branch and
the branch missing 8 as distinct cases. This run stops at the coherent
verified increment; schedules and published environment remain unchanged.

## 2026-11-06 — Friday — kernel-checked sparse halving-step domain

The 5 November 21:00 UTC scheduled run kernel-checks the sparse necessary
refinement from 606 ordered pairs to 344. Lean proves multiplicity-preserving
parity masks, the two possible starts of an edge at a set bit, and complete
recognition of every XOR of two edges. A structural bounded top-bit scan avoids
the sorting reduction blocker and expensive direct triple enumeration. The 131 checked
failing directions remove 262 ordered pairs. The resulting 344 cardinality and
membership for every original selected-109 budget-108 labelling are theorems.
Negative normalized coordinates and repeated residues remain allowed. The
domain still contains (2,3); feasibility, min(u,d1)=1 and the full selected-109
exclusion are not proved. Its exact minimum 109 remains computational.

The generator reproduces all 606 saved directional decisions with a third
top-bit implementation in 0.506 seconds, standard library only, no seed, hard
60-second bound. The emitted checks cover 204,792 residue targets, modulus at most 58.
Every negative Lean statement is checked independently of Python. The saved
109 certificate regression passed all 3,456 negative cycles, a 120-addition
witness replay and seven corruption controls; no completed search was rerun.

Published Start readiness passed without preparation. Clean work at 86d8906
equalled freshly fetched live main; ff-only refresh was current. Verified the
authorized origin and public repository ID 1368051643. No competing run was
found; held the exclusive repository marker. Pins, exact tools and caches,
siblings, shared state and schedules were preserved. Five vendored hashes and
all exact clean dependency HEADs were rechecked.

The first monolithic build timed out at the unchanged 1,800-second bound,
without a completed module or exclusion claim. Splitting by modulus and
composing membership proofs removed that build blocker. Thirteen finite
modules passed, with 1693.263 seconds of recorded guarded times plus
a modulus-52 compile reported by Lake as 504 seconds (outer timing lost during
a connection refresh; matching source and artifact reverified from cache).
The final pinned build passed 1,152 jobs in 37.049 seconds;
the 362-entry axiom audit passed in 24.019 seconds with standard
axioms only. Twenty-eight public entries cover the checker and finite reduction;
the 131 private finite facts are included transitively. No placeholder,
project-defined axiom, native_decide or assumed target occurs. The unchanged
chain-9 integration timeout at 180 seconds was not repeated; whole-project
integration remains inconclusive. No limit was raised or remote CI success
claimed. Full diff and whitespace checks are reviewed before commit.

Reviewed the latest available handoff, dated 30 October; no later handoff was
present and no fresh broad literature search or novelty claim is made. Clift's
live page and diagram were accessed 5 November UTC; both hashes match the
previous access. No new external theorem is used. Details, exact commands,
source versions, hashes and limits are in
`results/2026-11-06-sparse-domain-lean.md` and its verification JSON.

Next combine the 344-pair domain with actual exceptional positions, box
dissociation, both odd-run restrictions, twelve critical families and 64
orientations to finish interval/cap classification. No further complete
enumeration or larger timeout is justified by this increment.

## 2026-11-05 — Thursday — sparse cyclic residue refinement

The 4 November 21:00 UTC scheduled run advanced milestone 3. Each seven-weight
exception is three pairs at the opposite halving step plus one singleton.
Lean proves this exact shape, reduction of all four starting points modulo
the tested step, and both finite necessary predicates for every original
budget-108 labelling. No distinct-residue hypothesis is added; multiplicities
are retained. Six public theorems enter the axiom audit.

One bounded exact experiment evaluates the predicates on the prior 606-pair
domain. Exhaustive odd supports of size one or three and an independent
cyclic recurrence agree on all 606 directional decisions. Requiring both
directions retains 344 pairs, removing 262. All 216 saved interval
configurations pass the actual coordinate fingerprints. The count 344 is
computational, not kernel checked; (2,3) survives. This does not establish
min(u,d1)=1, cap feasibility or the full selected-109 exclusion.

The published Start gate passed without preparation or shared-state changes.
Clean branch work at fee6078 equalled freshly fetched live origin/main;
ff-only refresh was current. Verified origin and repository ID 1368051643.
No concurrent research process or research lock found; held the exclusive
repository run marker. No applicable AGENTS.md or saved Start skill was found
in the catalog or checkout; read the published theorem-provers START.md.
Only this checkout was edited. Pins, installed tools, dependencies, sibling
checkouts, schedules and published configuration were preserved.

Reviewed the latest weekly handoff, 30 October UTC (six days old, no later
handoff in main). No broad literature search or external theorem was needed.
Clift's primary page and selected diagram were accessed 4 November UTC;
their hashes match the previous recheck. Standalone Lean passed in 3.002
guarded seconds; full build passed 1,136 jobs in 4.002 seconds; all 334 axiom
audit entries passed in 16.008 seconds with permitted standard axioms only.
The exact experiment took 0.290 seconds, standard library only, no random
seed, with a 60-second bound. The existing selected-109 certificate checker
also passed, including all 3,456 negative cycles and seven corruption checks.
Pins, clean exact dependency HEADs and five vendor hashes were rechecked.

The unchanged chain-9 full-integration timeout was not repeated: no new
evidence addresses it. Whole-project integration remains inconclusive from
the preceding run; no success or raised timeout is claimed. Details, commands,
hashes and remaining proof obligations are in
`results/2026-11-05-sparse-residues.md`. Next kernel-check the sparse evaluation
or use its proved predicates with odd runs, twelve critical families and 64
orientations to finish interval/cap classification. No completed enumeration
was rerun, no new optimality or Scholz theorem is claimed.

## 2026-11-04 — Wednesday — common-divisor parity obstruction

Milestone 3 advanced: Lean uses the paired shape of the seven source-side
exceptions to prove that modulo any common divisor of u,d1, the full interval
has exactly the odd-residue singleton {(A3+p) mod d}. The existing positivity
and min(u,d1)≤29 reduce the gcd to thirty Fin cases; kernel checking proves
that it divides 54 or 55. The restriction is transported to every original
budget-108 labelling. Lean also checks the necessary ordered-pair domain has
606 entries, removing 40 from the previous 646. This does not prove interval
feasibility, min(u,d1)=1 or the complete selected-109 exclusion.

Used the verified published theorem-provers configuration, whose Start gate
passed without preparation. Clean branch work at 4d351b1 equalled live
origin/main; ff-only refresh was already current. No competing run found;
held the exclusive repository research lock. Only this checkout was edited;
pins, installed tools, shared environment and sibling checkouts were unchanged.
Reviewed the 30 October literature handoff; live primary Clift page/diagram
hashes match 3 November. No new external theorem or literature-frontier claim.

Standalone Lean passed without warnings in 44.071 guarded seconds. Independent
Python 3.12.14 divisibility and residue-multiplicity recounts agree on all 606
pairs in 0.041979 seconds, with explicit bounds and no random seed. No new
solver, exporter, certificate format or dependency. Details and claim limits:
`results/2026-11-04-common-divisor-lean.md`.

The full integration attempt stopped after 405.668 guarded seconds when the
existing chain-9 evidence regression reached its unchanged 180-second timeout,
without output. This is inconclusive; no full success report was created and
no limit was raised. Five preceding checks passed, including the saved 3,456
selected-109 certificates. Direct pinned Lean build then passed 1,135 jobs in
58.772 seconds, and the 328-entry axiom audit passed in 41.220 seconds with
permitted standard axioms only. Rechecked pins, exact clean dependency HEADs
and five vendor hashes. Full integration remains incomplete; the new formal
reduction and domain cardinality are kernel checked.
Full source, evidence and documentation diff reviewed; whitespace check passed.
Remote CI was not checked.

Next combine the 606-pair domain and exact common-divisor residue phase with
both individual residue fingerprints, odd runs, twelve critical families and
64 orientations to close the remaining interval/cap classification. No completed
research enumeration was rerun; existing regressions remain integration checks.

## 2026-11-03 — Tuesday — joint halving-step packing

Milestone 3 advanced: Lean proves the generic dissociated-box span bound,
preservation under deleting dimensions, and its application to every
budget-108 labelling. The six-dimensional box forces offset ≤45; removing
u,d1 leaves sixteen distinct subset sums and forces offset+u+d1 ≤93.
Combining with the residue domain and distinctness proves min(u,d1)≤29.
This excludes simultaneous large steps 51..58 and leaves 646 necessary ordered
pairs, not feasible configurations. Full interval/cap classification remains open.

Standalone Lean passed without warnings in 8.15 seconds. No infrastructure or
dependency change. Primary Clift page/diagram hashes match 2 November; reused
the 30 October literature checkpoint. See `results/2026-11-03-packing-lean.md`
for proof details, validation and next obligation. Integration passed once in
268.953655 seconds: 30 commands, pinned build (1133 jobs), 314-theorem audit
with standard axioms only; all 126 input hashes matched independently.
Full diff reviewed; remote CI not checked.

## 2026-11-02 — Monday — complete the residue step restriction

Milestone 3 advanced by completing the archived residue proof. Both full
interval factorizations have 51 translated pairs and seven exceptions; the
paired contributions cancel modulo two. Lean proves exact residue fingerprints
and restricts each positive halving step to 27 explicitly listed values,
then transports all four conclusions to every budget-108 labelling. No
configuration feasibility, min(u,d1)=1 or full 109 exclusion is asserted.

Profiling identified nested Finset insertion reduction as the earlier stall.
A list-backed Finset and splitting the 109 Fin cases remove the bottleneck;
the finite check uses a local 2000000-heartbeat limit. Standalone Lean passed
without warnings in 116.36 seconds. Independent Counter and quotient/remainder
calculations agree on all positive steps 1..108. No new infrastructure or
large enumeration. Original draft preserved byte-for-byte. See
`results/2026-11-02-residues-lean.md` for failed approaches and validation.

Read the 30 October literature checkpoint; primary page and diagram hashes
remain unchanged. Inspected pinned upstream definitions/licence/open target;
no target import or dependency change. Next combine residue restrictions with
the proved odd-run and critical-path constraints to close interval classification.

Integration passed once in 391.511694 seconds: 30 commands, full pinned build
(1132 jobs), 307 audited theorems with permitted standard axioms only. All 125
input hashes independently matched; five vendor hashes checked. Structured
comparison preserves previous mathematical summaries. Full diff reviewed;
whitespace and proof-token checks clean. Remote CI not checked.

## 2026-11-01 — Sunday — reconcile unfinished local residue work

Explicit user cleanup authorization superseded the dirty-checkout stop for
this reconciliation. Preserved both 28 October untracked artifacts; moved the
Lean draft byte-for-byte to `research-drafts/2026-10-28/Clift109Residues.lean.txt`
and retained its historical JSON source record. The draft is outside the
compiled library and remains unvalidated. A standalone Lean check was stopped
after 117.47 seconds without diagnostics; no proof completion is claimed.
See the draft README for command, hash, timings and recovery instructions.

Fetched origin and fast-forwarded main from 3065d4d to cfe9260, incorporating
the 30 October literature checkpoint. No mathematical source was changed.
Checked archive byte identity, JSON syntax, references and the full diff;
no integration rerun was needed for this archival/documentation change.
Milestones 1/2 remain recorded complete; milestone 3 still needs interval
classification and full kernel-checked exclusion. No substantive research
advance; the operational dirty-checkout blocker is reconciled.

## 2026-10-27 — Tuesday — odd-run pruning and parity in Lean

Milestone 3 advanced; milestones 1/2 remain complete. Clean main 3a3dd7b,
correct origin, fetch/ff-only current, no competing research command found.
Reviewed the 24 October weekly literature handoff; live Clift page/diagram
hashes match 26 October. No dependency or toolchain change.

`Clift109OddRuns.lean` proves that each odd step-connected component of a
translated double plus exceptions contains an exception, so the number of
odd components is at most the exceptional weight count. It also proves parity
of the component count and the all-even result without exceptions. Applying
both proved 19+19+7 factorizations to every budget-108 labelling gives at most
seven odd runs at both positive steps u,d1, before deleting any exceptions.
Both counts are odd, hence 1,3,5 or 7. The interval-minus-box input is proved
duplicate-free, making component multiplicity ordinary run length.

This closes the mathematical pruning obligation, not the bit-mask program's
equivalence or complete enumeration. The full 109 exclusion/minimum remains
computational. Next use the odd-run restrictions, exact halvings, twelve
critical families and oriented caps to obtain a smaller interval classification;
min(u,d1)=1 remains only a proposed restriction. No new search, solver,
exporter or certificate format. Standalone compilation passed without warnings
in 12.56 seconds at default heartbeats. See
`results/2026-10-27-odd-runs-lean.md` for the argument and proof-script repairs.

Required integration passed once in 226.974026 seconds: 30 commands, full
pinned Lean build and 296 audited theorems with permitted standard axioms
only. All 124 input hashes independently matched; five vendor hashes checked.
Structured comparison preserved prior mathematical summaries. Complete
source/docs diff and report reviewed; whitespace and proof-token checks passed.
Remote CI was not checked.

## 2026-10-26 — Monday — exact halving and both remainder factorizations

Milestone 3 advanced; milestones 1/2 remain complete. Clean main dbbc124,
correct origin, fetch/ff-only current, no competing research process found.
Reviewed the 24 October weekly literature handoff; primary Clift page/diagram
hashes are unchanged. No dependency or toolchain change.

`Clift109Halving.lean` closes the exact-halving correctness obligation used by
the existing interval searches. For arbitrary finite integer multisets and
positive shifts, least-weight peeling is sound, complete and uniquely recovers
the half; cardinality proves sufficient fuel, so rejection excludes every half.
Both factorizations of the selected 109 graph's 45-weight remainder now hold
in Lean: nineteen weights plus their translate and seven exceptions. Under
the interval equation the parts are distinct/disjoint; `halving_of_budget`
derives both successful recoveries for every budget-108 labelling.

No new solver, exporter, certificate format or research enumeration was added.
This proves the mathematical reduction, not bit-mask program equivalence,
odd-run pruning, the complete classification or cap infeasibility. The full
109 exclusion/minimum remains computational; no new Scholz/optimality/novelty
claim. Next prove the seven-odd-run pruning condition or a stronger interval
restriction, reusing the twelve critical families and oriented caps. Monday's
work remained Lean because there was no missing computational result to obtain.

Standalone final compilation passed without warnings in 15.65 seconds at
default heartbeats. Proof details, minor failed tactics and verification are in
`results/2026-10-26-halving-lean.md`.

Required integration passed once in 437.335777 seconds: 30 commands, full pinned
Lean build, 287 audited theorems using permitted standard axioms only, 123 input
hashes independently matched and five vendor hashes checked. Complete diff and
structured report reviewed; whitespace and proof-token scans passed. Remote CI
was not checked.

## 2026-10-25 — Sunday — twelve critical families and conditional box maximum

Milestone 3 advanced; milestones 1/2 remain complete. Clean main fast-forwarded
from 4ff74d3 to 8e4ae2a on the intended origin. Read the newly fetched weekly
literature review before choosing work; it supplies no checked replacement for
the current finite classification. Primary Clift page/diagram hashes match
24 October. No competing research process or unrelated changes found.

`critical_twelve_of_budget` closes three related obligations: prune paths
bypassing both 8 and 15, prove the remaining missing-8 paths visit 5 and 7,
and pin the box maximum to 108 when the critical path visits 8. The generic
path-through-vertex recursion supplies the previously missing path-to-box
membership bridge. Its fixed-graph expansion equals the existing box.
Nine public theorems are added to the dependency audit. No new research search,
solver, exporter or dependency was introduced.

The twelve families remain necessary, not feasible. Full 109 exclusion/minimum
remains computational. Next: classify the two branches using the fixed box
offset or mandatory detour vertices, with existing oriented cap constraints.
The symbolic strategy continues to close obligations and needs no reset.
Standalone final compilation passed in 6.14 seconds without warnings; proof
attempt corrections and integration evidence are recorded in
`results/2026-10-25-critical-pruning-lean.md`.
Required integration passed once in 222.73589 seconds (30 commands, 273 audited
theorems, permitted standard axioms only); 122 input hashes independently
matched and five vendor hashes checked. Existing computational regressions ran
as part of integration. Complete diff reviewed; whitespace check passed.
Remote CI was not checked.


## 2026-10-24 — first weekly human-research literature baseline

Reviewed exact unrestricted-chain and active non-Hansen targets at 4ff74d3.
Located the September De Koninck–Doyon–Verreault counting preprint and an
author-uploaded July conditional sigma/tau construction. The latter's printed
predicates hold on the existing optimal 29-source but its dominant track
decreases, exposing the proof's unsupported monotonicity inference. Exact
parent/index/predicate arithmetic was checked; no new Lean theorem. Screened Li's
September general-proof claim: its page-2 path representation assumes a star
chain, an unjustified restriction for the target. Rechecked Clift and the revised
carry preprint. No validated general resolution or new internal proof is claimed.
The [weekly review](results/2026-10-24-literature-review.md) records precise
assumptions, versions/access dates, reading decisions, source-access limits and
the new/revised search checkpoint. Literature/documentation work only.

## 2026-10-24 — Saturday — fifteen critical-path families in Lean

Milestone 3 advanced; milestones 1/2 remain complete. Clean main fast-forwarded
from c82c64d to f9b112c on the intended origin; no competing run found.
`doubling_caps_positive` proves the caps at 1, 2 and 4 are positive from
box dissociation. Every saturated critical path must visit these vertices.
Sound path erasure and a kernel cardinality check reduce the graph to fifteen
necessary tail families. `oriented_critical_constraints` combines these with
the normalized interval, saturation, oriented cap bounds and exact zero edges
out of skipped tails. Five new public theorems enter the audit.

This closes the critical-path/orientation combination, but not the finite
interval classification or full Lean exclusion at 109. Next: prune interval
configurations using these cases and equalities, then kernel-check exclusion.
No new Scholz/optimality/novelty claim, completed search rerun, solver or exporter.
The requested weekly literature handoff was absent from the repository;
primary graph page/diagram hashes are unchanged, broader literature unassessed.

Standalone compilation passed in 7.14 s without warnings. Required integration
passed once in 219.813415 s: 30 commands, 1,128 Lean build jobs, 264 audited
theorems using only standard permitted axioms, 122 input hashes independently
read back and five vendor hashes checked. Complete diff reviewed and whitespace
check passed. Remote CI not checked. See
`results/2026-10-24-critical-families-lean.md` and its integration report.


## 2026-10-23 — Friday — finite orientations and cap transport in Lean

Milestone 3 advanced; milestones 1/2 remain complete. Clean main at 1176782,
correct origin, fetch/fast-forward already current, no competing process found.
`Clift109Normalize.lean` now recovers every signed preimage of normalization
using six Boolean choices, proves both inverse identities and exact fibre
classification, and preserves the full normalized weight multiset. Outgoing
cap inequalities transport to these oriented canonical sections with endpoint
potentials zero. Zero differences may give duplicate representatives.

This closes orientation reconstruction and cap transport. Combining these
constraints with critical-path saturation and proving the finite exclusion
remains. Full selected-109 exclusion/minimum 109 is still computational;
no new Scholz or optimum theorem is claimed. The section is explicit but not
identified with the Python experiment's particular gauge. No new infrastructure
or search was needed, and no completed experiment was repeated.

Initial unavailable vector notation and cardinality lemma were replaced by
explicit Fin-value cases and a 64-choice kernel reduction. Standalone compilation
passed without warnings in 5.36 s; default heartbeat limits unchanged. Primary
source hashes match yesterday; upstream unproved target remains unimported.
Required integration passed once in 216.847775 s: 29 commands, 259 audited
theorems, only permitted standard axioms, all 121 input hashes verified.
See `results/2026-10-23-oriented-caps-lean.md` and the associated integration
report. Complete diff inspected. Remote CI not checked.

## 2026-10-22 — Thursday — normalized 109 box/remainder identity in Lean

Milestone 3 advanced; milestones 1/2 remain complete. Clean main at 85b1d38,
correct origin, fetch/fast-forward already current, no competing process.
`Clift109Normalize.lean` closes the signed-to-absolute/minimum weight reduction:
integer path weights bridge to negative canonical representatives, all 109
weights factor into the box and three remainder components, normalization
preserves multiplicities, and the coordinates equal the experiment's direct
minimum-based formulas. Every budget-108 labelling consequently gives the exact
normalized interval 0..108. Outgoing cap bounds transport to the signed section.

The next obligations are recovering orientations for normalized cap constraints
and proving a smaller finite classification. Full 109 exclusion remains
computational; no new Scholz instance or optimum is proved. No completed search
was repeated. The integer recursion was needed because the existing natural-only
gauge theorem cannot transport to a negative representative; its cast bridge is
proved, not assumed. No exporter, checker, solver, format or dependency was added.

Default-heartbeat simplification limits were resolved by multiset AC reasoning
and explicit offset equalities, without increasing limits. Final standalone
Lean check passed in 14.61 seconds without warnings. Primary source hashes are
unchanged; the open upstream target remains unimported. See
`results/2026-10-22-normalized-remainder-lean.md` for precise statements,
failed approaches, provenance and integration evidence. Required integration
passed once in 232.987320 seconds: all 29 commands, Lean 4.27.0 / 1,128 jobs,
and 253 audited theorems with only permitted standard axioms. All 121 input
hashes and five vendor hashes matched; complete diff reviewed.

## 2026-10-21 — Wednesday — box dissociation and integral gauge classification in Lean

Milestone 3 advanced on the existing 109 reduction; milestones 1/2 were already
complete. The checkout was clean at 7cea133, the previous overlapping Claude
processes were gone, and fetch/fast-forward was already current. No necessary
computational blocker remained, so this computational day continued the proof.

`Clift109Box.lean` proves the exact 64+45 partition and translated six-difference
subset-sum identity. Mersenne termination forces distinct subset sums without a
budget assumption; budget 108 bounds their translated maximum. Positivity and
pairwise distinctness of the six differences follow, rather than being assumed.
`Clift109Gauge.lean` proves a complete signed integer gauge classification:
twelve explicit coordinates, an integral section, reconstruction via ten interior
potentials, and equivalence of equal coordinates with an endpoint-fixed gauge.
A general theorem connects gauge transformations to the existing natural path
weights. No exporter, checker, solver, format or dependency was added.

The signed coordinates avoid absolute-value orientation case splits. Their
connection to the normalized enumeration coordinates and remainder is still
needed, followed by cap-constraint transport and a smaller finite classification.
No full Lean 109 exclusion or new Scholz/optimality theorem is claimed. No
completed large computation was repeated. Development errors were local Lean
elaboration/simplification issues, detailed with checks in
`results/2026-10-21-box-gauge-lean.md`; no mathematical hypothesis failed.
Required integration passed in 210.903700 s (Lean 4.27.0, 1,127 jobs,
236 audited theorems with only permitted standard axioms). All 120 input
hashes and five vendor hashes matched; complete diff reviewed.

## 2026-10-19 — Monday evening (interactive) — all 16 chains of 5,784,689 settled

**Result.** Chains 1-8 and 10-12 are excluded by both programs, which
completes all 16 optimal chains. Evidence:
`results/2026-10-19-clift5784689-chains1-12.json`; the note is
`results/2026-10-19-clift5784689-chains.md`.

**The obstacle.** The loss search for chains 1-8 (s = 10) blew up. On
raksasa, chain 8 reached 71M nodes, 2.09M job records and 9.4M pending jobs
after 5 hours, and it was still growing. The ten V differences had almost no
constraint: halving was applied only to F and G.

**The fix.** Halving holds for every class: the components containing class k
pair up under each of its differences. So [0, n) has at most |E_k| odd runs in
steps of d, where E_k is the set of components without class k. For chains
1-8, |E_V| = 1,137 and |E_U| = 97. With `halve=all`, chain 8 took 635,527
nodes and 39 s. Every remaining loss run then finished in 1-5 minutes per
anchor (chains 10 and 11 A1 also used it). The option is off by default, so
the earlier evidence replays unchanged. Without caps pruning it returns the
same configurations on 22 small cases, and the positive control was rerun
with it.

**Raksasa.** The stalled chain-8 run was stopped with SIGSTOP at 19:31 by
someone other than this session, and it was not resumed. The detour campaign
had already finished there. Its paused processes are obsolete and are left
for the user to remove.

**Checker.** `check_clift5784689.py --chains` now compiles the search
source recorded in each report, taken from the git history when the file has
changed since. It also replays jobs with each run's recorded options
(`options.json`, written by the driver).

## 2026-10-19 — Monday afternoon (interactive) — the other 15 chains of 5,784,689

Continued at the parent session's request after the user released raksasa
("drive it as hard as you like"). Their accepted `tw41` job and another
user's classifier were already using about 13 cores, so raksasa was
oversubscribed throughout.

**Structure.** All 16 optimal chains are run-generalised graphs G(a,s,b,c),
with s doublings from 2 to 4 and three chord variants. Chains 1-8 are
G(4,10,0,4) and chains 9-16 are G(5,1,9,3); every chain was checked.
The 18 October "transposes" description of chains 1-8 was wrong and is
corrected in TODO.

The nine-component loss form is unchanged, which was verified on 2,000 random
saturated labellings across variants and s <= 3. The C++ search therefore
gained only `var=` and `s=` (critical paths and cap constraints), and it
reproduces every earlier node count when both are at their defaults.

**Done so far.** Chains 13-16 are excluded by both programs:
- loss search, 5.24M, 5.23M, 1.92M and 1.91M nodes;
- detour search, 2.33M, 1.16M, 0.83M and 0.42M nodes;
- evidence `results/2026-10-19-clift5784689-chains13-16.json`, validated by
  `experiment_clift5784689_chains.py` (307.5 s).

The detour search has also finished chains 4-8 and 10-12, with no labelling.
The rest are still running.

## 2026-10-19 — Monday (interactive) — chain 9 of 5,784,689 excluded

Started from clean main 820b57f in a session spawned to settle the "next
frontier": can chain 9 of Clift's 16 optimal chains for 5,784,689 be labelled
with cost n-1? Read the 109 box exclusion, its programs, `CliftLabelling.lean`
and the TODO paragraph. No sibling notes existed in the shared folder.

**Result.** Chain 9 is the run-generalised graph G(5,9,3) (checked against the
saved chain, unique parents). It has **no labelling of cost n-1 = 5,784,688**,
so it does not give `l(2^5784689-1) <= 5784715` by a Clift labelling. This is a
computational exclusion for this one chain, not a Lean theorem. It is not a
statement about chains 1-8 or 10-16, other chains for the Mersenne number, or
the conjecture at 5,784,689.

**Method.** In loss coordinates, loss = (n-1) - weight relative to the
critical path P*. The n losses are nine translated subset-sum components:
- 22 doubling-type differences in classes U, v, W, F, G;
- bases t, A1, A2, A3 and offsets p, q;
- the anchor t = 0 (P* through 4-8) or A1 = 0 (P* through 4-5-7-15).

Components are down-closed, so the smallest loss not yet produced is the
minimal element of a new atom. That gives an exact bottom-up enumeration, with
classes assigned lazily by refining blocks when components activate. Pruning:
- exact cover on 5.78M-bit bitsets;
- the box bound;
- halving candidates for the F and G classes (1,137 and 97 exceptional
  losses);
- the critical-path zero constraints, as difference constraints on prefix
  cap sums for all 12 critical paths, with sound lower bounds for unknown
  atoms and lazy classes.

The top-down halving search first planned was not needed.

**Run.** `clift5784689_loss_search.cpp` with the checkpointed driver
`clift5784689_parallel.py` used 10,771,735 + 10,161,180 nodes and 635,246 job
runs. That was about 6,400 core-seconds on the Mac (2-4 workers; raksasa was
busy with another job). No configuration survived.

**Validation** (`experiment_clift5784689.py`, seed 20261019, 1,386 s):
- 4,000 random saturated labellings confirm the nine-component decomposition
  and anchors for all 12 families;
- the caps test accepts 6,594 relaxed queries, plus 4,000 from saturated
  labellings of G(5,9,3) and three other large graphs;
- without caps pruning the C++ search equals an independent Python reference
  enumeration on five small graphs (48 configurations each);
- at 109 these 48 are exactly the anchored, positive configurations of the
  18 October box enumeration;
- every such configuration fails the explicit cost-(n-1) system;
- a positive control (constraint groups dropped) recovers exactly the
  leaf-passing configurations, 419 in 64 cases;
- 14 ladder graphs are all excluded.

`check_clift5784689.py` re-derives the job-tree totals, reproduces the root
job lists and replays 24 jobs; it is added to the integration run.
**Second program.** An independently written program (separate agent,
specification only), `clift5784689_detour_search.cpp`, searched per critical
path over individual detours with automatically derived cap systems:
- it matches brute force on 631 small parent graphs (1.68M labellings,
  0 mismatches);
- for chain 9 it also finds no labelling: 25,009,029 nodes over all 12
  critical paths, 29,397 CPU-seconds on the Mac and 2 raksasa cores.

Its evidence is `results/2026-10-19-clift5784689-chain9-detour.json`, and the
checker covers it. Required integration passed once in 204.4 s: 27 commands,
213-theorem audit with standard axioms only, 115 input hashes
(`results/2026-10-19-integration-checks.json`). An earlier dry run timed out on
the existing 109 neighbourhood check while both searches loaded the Mac; it was
rerun on a quiet machine.

**Failures recorded.**
- The unpruned greedy (tree doubling per doubling step) was not usable for
  chain 9.
- A first caps relaxation was unsound: it ignored unresolved run candidates.
  The random test caught it (31/6,000 rejections) and it was fixed;
  exploratory numbers from that build were discarded.
- Forward checking did not pay.
- The first parallel driver deadlocked on pipe buffers; it was replaced by a
  batched, re-splitting driver.
- Observed but unproved: every small G(a,b,c) has the 48 configurations of
  109, lifted.

Details: `results/2026-10-19-clift5784689-chain9.md`.

**Next.** The other 15 optimal chains via a generic engine; Lean
formalisation of the reduction. (Corrected later the same day: chains 1-8 are
not transposes of chains 9-16. All 16 are run-generalised graphs G(a,s,b,c) with chord
variants; see the evening entry.)

## 2026-10-18 — Sunday automation — critical-path obligation closed in Lean

Started around 08:00 AEDT from clean main f737015, correct origin; fetched and
fast-forward-only merge was already current. No competing run or active lock;
acquired an exclusive run lock. Read current sources and the intervening
interactive records, which superseded the 17 October automation handoff.
Milestones 1/2 are complete; the full selected-109 minimum is computationally
settled, so no fixed-tail search or earlier 12509 work was repeated as research.

**Milestone 3 advance.** Proved the general critical-path condition in
`CliftLabelling.lean`: any weight attaining the entire cap budget has a path
whose selected shifts equal the caps at their tails and whose skipped earlier
vertices have cap zero. Combined it with the existing Mersenne interval theorem
for any valid source at budget n-1. Instantiated at 109 and continued through
the outgoing-edge obligation: every edge from a skipped tail has shift zero.
This completes step 4 of the box reduction. It does not formalise the finite
classification or establish a new Scholz instance or addition-chain optimum.

**Representation and proof.** The weight multiset did not retain visited
vertices; a small selected-parent `Path` witness relation removes that concrete
blocker. Its shift sum is proved to belong to the existing multiset. Saturation
of two existing prefix-budget inequalities forces both the maximum-shift and
zero-cap conditions inductively. No new infrastructure, exporter, format,
solver, search, toolchain or dependency. Initial compilation failures concerned
`if True` simplification and an unavailable Boolean lemma; fixed by explicit
reduction and Boolean extensionality. No failed mathematical hypothesis.
Final direct module check passed without warnings in 10.26s.

**Sources.** Re-fetched Clift's primary page and diagram; both hashes unchanged.
Re-inspected adapted upstream definitions, the uncompiled open Scholz statement
and Apache-2.0 licence. No novelty or frontier claim. Exact record and proof
account: `results/2026-10-18-critical-path-lean.md`.

**Verification.** Required integration passed once in 151.595785s under Python
3.11.6: all 26 commands successful, pinned Lean 4.27.0 build 1,125 jobs
(15.021225s), 213-theorem axiom audit (9.080743s), only the standard axioms.
Five vendor and 105 input hashes matched and were read back. Proof-token scan
clear; full source/docs/evidence diff reviewed. Saved 109 certificates checked,
with no rerun of the large enumeration. No new computational experiment/seed.
Evidence: `results/2026-10-18-integration-checks-critical-path.json`.

**Sunday assessment.** A substantive general proof obligation closed, and the
current representation supports this step. Next isolate the 64 paths through 8
inside the terminal weight multiset, prove their six-difference subset-sum
factorisation and inherit distinctness; then formalise the gauge description.
The finite classification still needs a smaller argument. Do not restart
superseded fixed-tail searches, rerun the completed enumeration or brute-force
5,784,689. No strategy reset is needed for the closed critical-path obligation.

## 2026-10-18 — Sunday (continued) — general path-weight bounds in Lean

Same interactive session, after commit 17585b1. Formalised steps 1-3 of the
new 109 reduction for every source chain, in `CliftLabelling.lean`: path-weight
multisets, `B v = sum 2^w`, exactly `v` paths, each weight at most the earlier
caps, and binary-weight subadditivity from Mathlib's Legendre formula. Hence
`B n = M n` forces distinct path weights, every labelling has cap sum at least
`n-1`, and cap sum `n-1` forces weights `0..n-1`. No carry-free, base or shift
assumption. Instances: `Clift109.cost_ge_108`, `weights_range_of_budget`, and
`NonHansen29.cost_ge_28`, making the 6 October 28-doubling repair optimal for
Clift's 29 parent graph. The 109 classification itself stays computational.

Checks: module compiles without warnings; `lake build` 1,125 jobs; 13 new
theorems, 209-theorem audit with only standard axioms; required integration
passed once in 258.8 s (26 commands, 105 input hashes). Development fixes only:
two `rfl` base cases, a namespace, and simp preempting `if_pos rfl`.
Details: `results/2026-10-18-clift-labelling-lean.md`.

**Next.** Box identity and dissociation, critical-path zero conditions and the
gauge description in Lean; a smaller finite classification for the kernel.

**Scoping 5,784,689.** Re-fetched Clift's page (hash unchanged) and saved its
16 optimal 27-step chains for 5,784,689 with exact sum checks; each has a
unique parent graph. Chain 9 is the selected 109 graph with runs of 4, 9 and 3
extra doublings re-inserted, so the same 12 critical-path families arise and
the obstruction does not transfer automatically. Chain 9's transpose has the
values of chains 1-8. Clift leaves labellability open; no checked source
settles Scholz at 5,784,689. Recorded as the next frontier in TODO.md.

## 2026-10-18 — Sunday — budget 108 excluded for the whole selected 109 graph

Interactive session, starting about 00:00 AEDT, from clean main at 1f70fe6
(correct origin, no active run lock; the 14 October stale lock record is
untouched). Read README, TODO, recent results/log and the Clift109 Lean and
Python sources.

**Substantive milestone-3 result.** For Clift's selected 109 graph with only
seed 1 and terminal M109 fixed, every labelling with arbitrary nonnegative
shifts needs **at least 109 doublings**; 109 is attained. Budget 108 is
therefore impossible with no fixed intermediate base, no carry-free assumption
and no shift bound. This computationally confirms Clift's obstruction for the
selected graph and closes the open question of 17 October. It is not a Lean
theorem, Scholz instance or optimum. Full account:
`results/2026-10-18-clift109-box-exclusion.md`.

**New reduction.** Binary weight forces 109 distinct path weights; cost bounds
every path weight, so cost >= 108 and cost 108 forces weights exactly 0..108
plus a critical path. The 64 paths through vertex 8 form a box: a translate
of the subset sums of six differences, which therefore have distinct subset
sums (31,048 sets). The other 45 weights have a rigid rectangle/pair/point
structure, and odd-run counts plus unique halving by 2^d+1 make the search
complete and finite. Exactly **216** interval configurations exist. Every
labelling of a configuration is one particular labelling plus a gauge on the
ten intermediate vertices, so cost 108 becomes a difference system.

**Evidence.** A C++ enumeration (sink-side halving) and an independent Python
enumeration (source-side halving, different set generation and halving code)
give identical configurations. All 3,456 configuration/role/orientation cases
have a stored negative cycle refuting cost 108, rechecked by a separate
checker that also rejects seven corrupted reports. Exact minima by min-cost
flow with explicit optimal labellings: 109..250, 69 cases at 109, all replayed
as 120-addition chains. 109 is also attained by labellings with no shifted
Mersenne intermediate base (e.g. B2=2^51+1). Every earlier family is recounted
exactly from the enumeration: 256 standard orientations, the two-exception
family (63/2,304), all 36 neighborhood cases with full histograms, the six
early bases (2,763/52,512/88 minimising bases), shifted Mersennes (109) and
all 29 fixed-B58 pairs (4,279,900 base assignments). Run: 1073.0 s under
uv/Python 3.12.7, Apple clang 21.0.0, seed 20261018 for 3,000 random model
self-tests only.

**Integration.** Required suite passed once in 169.4 s (26 commands, Lean
4.27.0 build 5.6 s, 196-theorem audit 18.2 s, standard axioms only, 5 vendor
and 104 input hashes). The new certificate checker (1.1 s) now runs there.
No Lean, toolchain or dependency changes.

**Failed or bounded attempts.** CP-SAT 9.15 on the raw labelling model
returned UNKNOWN at 120 s for budget 109 (no exclusion; not a dependency).
A first Python prototype spent 25 s on one six-set; the final searches add
odd-run pruning or run in C++. With the box pinned at the top, 466,380
E-candidates remain, so a direct Lean kernel replay looks unrealistic given the
263 s needed for 29,865 contexts at 12509.

**Next.** Formalise the reduction in Lean and look for a classification small
enough for the kernel (min(u,d1)=1 is a candidate lemma); then apply the box
method to other non-Hansen parent graphs. Do not repeat the enumeration.

## 2026-10-17 — Saturday — fixed-B51 local domain and budget obstruction

Clean main at 8c15a7a, correct origin, no competing run or active lock. Fetch
and fast-forward-only merge were already current; acquired an exclusive lock.
Read actual sources, roadmap, prior results and automation memory. Rechecked
Clift's primary page/diagram hashes, unchanged, and inspected the vendored
upstream definitions, open reference statement and Apache-2.0 licence.
Prior commit's remote CI is confirmed successful. Milestones 1/2 remain complete.

**Substantive milestone-3 advance.** Lean now proves both directions of the
fixed-B51 local domain: 52 shifted M58 blocks with 44 B7 shifts, separated-7
with B7=M7, and separated-51 with 44 shifts (2,333 pairs). Applied this result
to the actual graph by proving 2*B7<B51 from repeated consumption. Unlike the
prior local computation, no carry-free, bit-count or seed hypothesis is needed.

Continued through the related budget obligation: the separated-51 form forces
b58=102-l>=59 and b109=51, hence cap7+cap51>=110. Lean excludes it at budget
108 and proves the remaining necessary graph domain. This is a new formal
obstruction, not a minimum attained by the full graph or unrestricted exclusion.
Remaining whole-graph work: 51 changed shifted-block forms and separated-7,
using the prior computational fixed-B58 exclusion in its carry-free scope.

**Proof strategy.** Reused the existing complement and odd-factor lemmas and
selected graph. Kernel arithmetic classifies 3,068 shifted and 3,422 guarded
separated residual cases; the unknown base and its shift remain symbolic.
The finite shift ranges follow from the equations. No infrastructure, solver,
exporter, certificate format or dependency change was needed. Over-eager simp
and nested-let parsing were corrected. Broad omega exhausted 200k/1m heartbeats;
the final proof uses direct order facts, small arithmetic contexts and explicit
positivity with nlinarith only, at the default heartbeat limit. Final direct
module check passed in 7.39s. Failed attempts prove nothing.

**Verification.** Required integration passed once in 191.902104s, Python
3.9.6, all 25 commands successful. Lean 4.27.0 built 974 jobs in 19.105721s;
196-theorem axiom audit passed in 7.267471s, only propext/Quot.sound/
Classical.choice. All five vendor and 99 input hashes matched, with final
readback. Complete source/document diff and structured report reviewed;
proof-token scan found no sorry, custom axiom, native_decide or unsafe in
compiled sources. No dependency change; repeated experiments were integration
only and are not counted as new research results.
See results/2026-10-17-clift109-fixed51-lean.md for precise statements,
failed approaches, ranges, source evidence and validation.

**Next.** Analyse whole-graph cost for changed shifted M58 blocks and
separated-7. Tail orientations suggest comparisons with completed fixed-B58
cases, but prove those comparisons before relying on them. Both terminal
parents varying remains outside the reductions. Do not repeat earlier searches
or use larger timeouts as a substitute for a structural argument.

## 2026-10-16 — Friday — fixed-B58 family excluded

Clean main at 83d3dfa, correct origin, fetch and fast-forward-only merge already
current. No competing research run or active lock; acquired an exclusive run
lock. Read current sources, roadmap, prior records and automation memory.
Clift's primary page/PNG hashes remain unchanged; upstream addition-chain API,
uncompiled Scholz statement and Apache-2.0 licence inspected. Milestones 1/2
remain complete. Previous remote CI for 83d3dfa is now verified successful.

**Substantive milestone-3 result.** Fix only B1=1, B58=M58, B109=M109 in the
selected carry-free graph. Completed all 51 Lean-reduced pairs and 4,279,900
compatible base assignments. Minimum cap sum is **109 doublings**, with eight
independently replayed 120-addition witnesses. Thus budget 108 requires a
changed B58, strengthening the prior four-tail disjunction. Exactly 29 pairs
are globally compatible: (0,0..21), (1..7,0). The other 22 have no assignment
at any budget. This minimum and compatibility classification are computational;
no new Lean cost theorem, unrestricted exclusion, Scholz instance or optimum
addition-chain length is claimed.

**Concrete blocker removed.** Reused the complement/production enumerator,
adding necessary domains from two repeated-consumer substitutions and a proved
on-paper population-count invariant. No new certificate format or solver.
Initial 25s/40s probes and a 240s full attempt were incomplete. Profiling found
redundant filtering after an empty domain; immediate rejection fixed it.
The corrected 240s segment completed 48 pairs. Hash-checked continuation of
only the three unfinished pairs, each bounded at 180s, completed the family
in 502.834771s total. All 37 prior completed assignment hashes agree.
Precise failed approaches, finite ranges and completeness argument are in
`results/2026-10-16-clift109-fixed58.md`; full evidence is in the paired JSON.

**Related obligation advanced.** Applied local production/reuse conditions to
all 109 fixed-B51 terminal forms. Only the 52 blocks and separated parameters
7 and 51 survive: 2,333 local (B58,B7) pairs, all shift sets independently
checked. The other 55 separated forms are locally excluded. This took
1.674960s and remains local computational evidence; earlier graph constraints
and cost are not established by this check.

**Verification.** Python 3.9.6, exact integers, no solver or random seed.
2,205 direct domain-oracle checks and 522 comparisons of new budget pruning
against unpruned minimisation passed. Required integration ran once:
243.740516s, 25 successful commands, pinned Lean 4.27.0/974 jobs in 7.002251s,
191-theorem standard-axiom audit in 17.125478s; 5 vendor and 99 input hashes
matched. Earlier early/neighborhood counts, cost histograms and all minima
remain unchanged. No Lean source or dependency changes. The new research
experiment is separate from the standard CI workload. Full source/docs diff
and structured results reviewed before commit.

**Next.** Solve the remaining fixed-B51 forms globally: 51 shifted blocks and
two separated forms after removing B58=M58. Reuse the new repeated-consumer
domains with bounded work; both terminal parents varying remains outside the
reductions. Do not repeat completed families or unrestricted solver timeouts.

## 2026-10-15 — Thursday — changed-tail domains proved in Lean

Clean main at 249a4a0, expected origin, fetch and fast-forward-only merge already
current. No competing research process or active lock found; acquired an
exclusive run lock. Read prior dated work and current proof sources. Rechecked
Clift's primary page and diagram; both hashes unchanged. Inspected the pinned
upstream addition-chain definitions, Scholz reference and Apache-2.0 licence.
Milestones 1 and 2 remain complete; milestone 3 is active.

**Substantive result.** Proved a complete Mersenne-complement iff with exact
shift equations and its finite existential domain. Proved a stronger rigidity
criterion: twice the unknown base smaller than the full Mersenne target forces
a shifted block. Applied these results to the selected graph with only B58=M58
and M109 fixed, freeing all other intermediate bases. Lean proves
B51=M51*2^k (k<8), B7=M7*2^l (l<44), and exact tail orientations forcing
k=0 or l=0: at most 51 candidate pairs. This closes a changed-tail structural
blocker without reusing the earlier four-fixed-tail assumptions. Separately,
proved the complete 109-form local B58 domain when B51=M51 is fixed.

**Evidence and limits.** Five new symbolic Lean theorems, no new checker,
exporter or experiment. Direct checks passed; no failed proof attempts.
The 51 pairs need whole-graph compatibility and cap-sum analysis; the 109 forms
are exactly local terminal solutions, not whole-graph solutions. No new cost
minimum, Scholz instance, optimality, unrestricted exclusion or novelty claim.
Detailed formulas, commands and verification metrics are in
`results/2026-10-15-clift109-tail-domains.md` and the dated integration JSON.

**Next.** Solve the fixed-B58 family using the existing bounded exact enumerator
on the 51 pairs, with 2,4,5,8,15,23,28 free, or tighten repeated-consumer
constraints first. Both terminal parents varying is outside the new reductions.
Updated README, Lean README and the milestone-organised roadmap.

**Integration.** Required suite passed once in 181.819215s (Python 3.9.6), all
25 commands successful. Lean 4.27.0 build 16.025987s; 191-theorem audit
6.914222s, only standard axioms. Five vendor and 98 input hashes match;
compiled proof-token scan clean. Reviewed the full proof/document diff and
structured verification report before commit.

## 2026-10-14 — Wednesday — six-early-base extension excluded

Clean main at 94f7309, expected origin, fetch and fast-forward-only merge already
current. No competing research process. Preserved the 10 October dead-PID lock
as a stale record and used a new exclusive lock. The earlier draft is now
committed, so the dirty-checkout blockers of 11–13 October no longer apply.
Read current source, roadmap, prior evidence, automation memory and upstream
reference/licence. Milestones 1 and 2 are complete; milestone 3 remains active.

**Substantive result.** Completed the exact six-early-base experiment from the
committed draft. With bases at 2,4,5,7,8,15 arbitrary and tail bases 23,28,51,58
Mersenne, minimum cost is **110 doublings**, above budget 108. The proved
complement reduction covers 323 detour-shift pairs; complete enumeration gives
2,763 base assignments and 52,512 labellings. All 468 minima independently
replay in 121 additions. Non-Mersenne odd parts occur at 15 alone or at 8 and
15 together, but never reduce the minimum. Any successful budget-108 labelling
must change at least one of the four tail bases. This extends the earlier
36-case neighborhood exclusion; it does not exclude arbitrary labellings.

**Verification and boundary.** Existing MersenneComplement module passes direct
Lean checking and full integration; no new Lean theorem was added. The reduction
is kernel-checked; the enumeration/minimum is computational. Exact experiment
10.740420s, Python 3.11.6, no seed or solver. One full required integration pass
139.723566s; Lean 4.27.0 974 jobs/4.813277s, 186-theorem audit/12.908692s,
only standard permitted axioms. Five vendor and 98 input hashes match; compiled
proof-token scan clean. No code or dependency changes, new exporter or checker.
Clift page and graph were re-fetched; both equal their 8 October content hashes.
Complete result and method: `results/2026-10-14-clift109-early.md`; commands,
hashes, full histogram and minima: dated integration JSON. Full diff reviewed.

**Next.** Derive complete complement domains allowing a tail change; do not reuse
the 323-pair reduction without its fixed-tail assumptions. No general graph
impossibility, new Scholz instance or novelty is claimed. Commit/push state is
recorded in automation memory; remote CI is separate from local validation.

## 2026-10-09 — Friday — shifted-Mersenne minimum and neighborhood exclusion

Initial checkout checks and exclusive run lock completed by 07:58 AEDT.
Read applicable supplied instructions, automation memory, current roadmap,
recent evidence and actual sources. No applicable on-disk AGENTS.md. Clean
main at 794df58, expected origin, no competing run; fetched and fast-forward-only
merge was already current. Prior commit's remote CI is now verified successful.
Milestones 1 and 2 and the infinite one-gap family were already complete.
Reopened Clift's primary page and re-fetched the selected 109 graph; its SHA-256
still matches the checked source fixture. Upstream definitions/licence/open
statement were inspected; the unproved statement remains uncompiled.

**Milestone 3 advance.** Proved a general two-block orientation theorem for
positive Mersenne blocks and arbitrary natural shifts. Applied it to the
actual sum equations of the selected graph: even if EVERY base is independently
shifted, at least 109 outgoing-cap doublings are necessary. Checked equations
and caps attain 109 by shifting bases 5 and 28 by one. This closes an unbounded
structural proof obligation beyond yesterday's two-exception result. A
budget-108 labelling therefore requires a base with a non-Mersenne odd part.

The exact finite experiment frees bases 5 and 7 plus any one or two of the
other eight intermediate vertices. All 36 cases are exhausted, with arbitrary
positive bases and all nonnegative shifts allowed by the equations. Minimum
109 when 28 is free (eight cases), otherwise 110 (28 cases). Thus a successful
108-budget labelling would have to change at least three vertices outside
5 and 7. The neighborhood exclusion remains computational. Every minimizing
allocation is independently replayed; a minimum witness uses 120 additions.
This does not improve the alternate-parent star witness's 119 additions, prove
source/Mersenne optimality, or establish a new Scholz instance.

**Strategy and failed attempts.** Critical-path splitting plus the first moment
left 12 cases; all integer and hybrid bit-vector probes timed out at 10 seconds
per case, seed 0, Z3 4.15.3.0. These are unknown, not exclusions. Replaced that
approach with complete finite complement/production domains and the unbounded
shifted-Mersenne proof. A 0.043-second integer optimization suggested 109; Lean
proves the result independently. No solver dependency, certificate format or
exporter was added. Arithmetic proof development moved from slow omega splits
to a successful but slower linarith split, then the retained grind proof.
The attained-witness proof needed its last membership case simplified. Two
incorrect relative-path invocations failed and were not counted as builds.
Exact probe sources/outcomes are retained in the dated probes JSON.

**Verification.** Full integration passed in 198.022009 seconds. Exact neighborhood
experiment: 69.229385 seconds, Python 3.9.6, no random seed; all 36 cases and
1,124 minimizing occurrences across overlapping cases independently replayed.
Pinned Lean 4.27.0 build: 973 jobs, 39.260573 seconds (new module 26 seconds).
Audit: 182 named theorems, 8.630805 seconds, only propext/Quot.sound/
Classical.choice. Five vendor hashes and all 96 final source/input hashes match;
compiled proof-token scan clean. Full diff and generated evidence inspected.
Temporary Z3 dependency removed. No toolchain or dependency pin changed.

**Next.** Study bases with several binary intervals, using the necessary
non-Mersenne odd part and at least three additional changed vertices. Do not
repeat the completed 36-case neighborhood, shifted-base optimization or
unrestricted timeout probes. Full arbitrary-labelling impossibility is still
Clift's literature claim, not a local theorem; no novelty claim is made.
See `results/2026-10-09-clift109-neighborhood.md` and the dated integration/probe
JSON. Commit/push state is recorded in automation memory; local validation is
separate from remote CI completion.

## 2026-10-08 — Thursday — repeated-use obstruction on the selected 109 graph

Started approximately 07:58 AEDT. Read automation memory, current source and
roadmap, recent evidence, supplied instructions and upstream definition/statement
attribution. No applicable on-disk AGENTS.md. Clean main at 2c12087, expected
origin and no competing process/lock; fetched and fast-forward-only was current.
Acquired the exclusive run lock. Prior 2c12087 remote CI was verified successful.
Milestones 1 and 2 and the infinite one-gap family were already complete.

**Milestone 3 advance.** Reconstructed Clift's reduced 109 graph from its primary
PNG, checking every sum and every alternative pair. The selected `8=4+4` graph
has no Hansen marking; the same values permit `8=7+1` and form a star/Hansen
source. Kernel-checked this distinction. Independently replayed its alternate
star lift in 119 additions; source optimality and Scholz at 109 are not claimed.

Tested the precise extension hypothesis that freeing bases 5 and 7, while
retaining all other Mersenne bases, can reach the 108-doubling budget. Exhausted
all 1,624 candidate pairs, 63 viable pairs and 2,304 complete labellings modulo
parallel-edge swap. Independent forward/backward domains and local shift lists
agree. The minimum is 110, attained eight times, all at the ordinary bases
31 and 127. Each minimum allocation independently replays in 121 additions.
The restricted hypothesis is refuted; arbitrary graph labellings are not excluded.

**Structural proof.** Lean proves from four graph equations that positive bases
at 5 and 7 must be shifted M5 and M7 when the surrounding bases remain fixed.
Repeated uses at 15, 28 and 58 impose the restriction. Shift bounds are proved
before finite quotient/remainder checks; the theorem covers all natural bases
and shifts. Lean also proves the standard-orientation minimum 110 and that the
prior one-gap base 121 cannot combine with any shifted M23 to make M28. This
closes a directly relevant proof obligation beyond a numerical replay example.

Two bounded unrestricted Z3 probes returned unknown/timeout after 30.044365s
and 60.068868s. No exclusion follows. Retained exact encodings, commands and
version/seed in the probe record. Replaced further unrestricted search with the
successful complement analysis; no solver dependency enters the project or CI.
Python initially needed a portable bit-count expression for 3.9.6. The independent
forward search initially omitted B7's use at 15; adding that equation removed
its extra candidates and matched the complete backward domain.

**Verification.** Final exact experiment: 0.276683s, Python 3.9.6, exact integers,
no random seed, 87,464 independent B7 production checks. Final full integration:
118.810990s; pinned Lean 4.27.0 build 783 jobs in 17.358160s; 175 named theorem
audits in 13.584462s. Five vendor hashes and 94 final input hashes match.
Only propext/Quot.sound/Classical.choice; compiled proof-token scan clean. An
initial integration passed before the additional rigidity theorem; the final
run verifies that substantive addition. Reviewed the complete diff and generated
evidence. No new certificate format/exporter or package pin was introduced.

**Conclusion and next.** The local one-gap repair cannot be extended merely by
freeing these two detour bases. Extend the complement restrictions to additional
changing bases or a complete critical-path split before another unrestricted
solver run. Clift's full impossibility claim remains literature-only here;
there is no source/Mersenne optimum, general Scholz result, or novelty claim.
Do not repeat this completed restricted enumeration or move to 5,784,689.
Records: `results/2026-10-08-clift109-obstruction.md`, experiment/probe JSON and
final integration JSON. Commit/push state is recorded in automation memory;
local verification is distinct from completion of remote CI.

## 2026-10-07 — Wednesday — infinite repair family and Scholz at 29

Initial repository check completed by 08:01 AEDT. Read the automation memory,
current roadmap, recent
results/log, actual Lean/Python sources and upstream definitions/licence/open
statement. Clean main at c883604, expected origin, no competing process or
lock; fetched and fast-forward-only was already current. Acquired the exclusive
run lock. No applicable on-disk AGENTS.md; followed the supplied instructions.
Milestones 1 and 2 were complete. Prior c883604 remote CI was verified successful.

**Milestone 3 advance.** Completed the proposed infinite family
`n=3*2^a+2^b+1`, `1≤b<a`: valid source with `a+4` additions, required stored
summands, strict order, endpoint and successful replay with exactly
`n-1+(a+4)` additions. Explicitly insert two nodes into a doubling run and resume
from the stored earlier value; this avoids a new allocation framework or
exceptional-base injectivity proof. Proved the repaired block for any suitable
prefix and connected it to the existing labelled Hansen allocation interface.

Proved every family source non-Hansen when `a≥3`. The unrestricted hypothesis
fails at `(2,1)`: `[1,2,4,5,7,8,15]` admits `8=7+1`, and a valid marking is kernel
checked. The lift still succeeds there. This distinguishes alternate source
summands from the selected parent graph. The classification concerns these
source chains, not all possible chains for the same integers.

Closed source optimality for the motivating 29 example: the existing exact
exclusion generator produces 22 nodes covering 59 occurrences, well inside a
1000-prefix budget. Independently checked and kernel-evaluated that data through
six additions, proved `ell(29)=7`, then used the new family theorem to prove
`scholz29`. No general family optimum or minimum Mersenne length is asserted.
The general Scholz corollary retains the source-optimality hypothesis.

**Exact experiment.** All 36 pairs `2≤a≤9`, `1≤b<a`, with source endpoints
15..1793 in this sparse family. Direct replay equals independent sorted
allocation, caps sum to n-1, no collisions/carries, and existing index replay
confirms every witness. Exhausted all 57,376 endpoint-fixed markings; only the
boundary member is Hansen. Exact integers, no random seed, Python 3.11.6;
final saved experiment 0.155038s. This is bounded evidence independent of the
infinite Lean proof, not a search over all chains or lift labellings.

Re-read Clift's primary 29 example and displayed lift on 7 October. The infinite
family is our construction, not a claim attributed to that page. No novelty
or priority claim. No large published source or optimality claim was assumed.
The pinned formal-conjectures definition is reused; its unproved target remains
outside the compiled imports.

Initial extra `lean/` path caused a failed file write with no source modification.
Proof elaboration needed explicit endpoint arguments, Boolean simplification
and normalised power products. The mathematical correction was the Hansen
boundary exception; it is retained rather than hidden by an empirical check.

**Integration.** Full integration passed in **169.977119 seconds**. The pinned
Lean 4.27.0 build passed all 782 jobs in 25.424390s; the 162 named theorem audits
passed in 18.058938s. Dependencies are only `propext`, `Quot.sound` and
`Classical.choice`; the source scan found no prohibited proof tokens. All five
vendored hashes and all 90 integration input hashes matched. The final experiment
rerun is recorded alongside every command/output in the integration JSON.
No new dependency, checker format, exporter or approval boundary was introduced.
Reviewed the full source/document diff, generated result rows and certificate,
command outputs and hashes before committing. Remote CI for this commit is
separate from these successful local checks.

**Next.** Reconstruct and validate Clift's small reduced 109 graph and its
claimed obstruction from the primary diagram before formulating an exact
carry-free/critical-path experiment or structural proof. Do not repeat the
completed 29 labelling search or jump to 5,784,689. Records:
`results/2026-10-07-one-gap-family.md`, `2026-10-07-one-gap-checks.json` and the
integration report. Commit/push state is recorded in the automation memory.

## 2026-10-06 — Tuesday — one-base repair of a non-Hansen source

Started at 08:01 AEDT. Read automation memory, README, TODO, recent results,
research log, actual proofs and vendored upstream definitions/licence/statement.
Milestones 1 and 2 were complete at a943969; no repeated research on the
12509 exclusion. Clean main, correct origin, no competing process/lock; fetched
and fast-forward-only was already current. Acquired the exclusive run lock.
No applicable on-disk AGENTS.md; followed the supplied prohibited-phrase rules.

**Milestone 3 advance.** Rechecked Clift's source `[1,2,4,8,9,13,16,29]` and
published lifted prefix/endpoints. Checked unique source parents, excluded all
Hansen markings, and refuted the standard all-Mersenne orientation hypothesis:
eight assignments need at least 32 doublings instead of 28. Two exact exhaustive
enumerations of the specified fixed-spine family find the same unique solution,
with base9=8161 and base13=8191. Only base9 is non-Mersenne. Independent replay
and Lean kernel checking give exactly 35 additions and `ell(2^29-1) ≤ 35`.
Lean also proves the marking obstruction, explicit cap-function minimum and a
general local repair identity. This reproduces a published finite construction;
no general extension, source/Mersenne optimum or novelty is claimed.

**Scope and checks.** Unfixed labels 0..28, total doubling cost at most 28;
67,508 forward terminal candidates, reverse exact division agrees. Python
3.9.6, standard library, exact integers, no seed; saved experiment 0.043285s.
No new format/exporter/checker infrastructure: reused both replay interfaces.
Full integration passed in 110.993205s with pinned Lean 4.27.0, 144 named
axiom audits, five vendor hashes and 88 unchanged input hashes. Only standard
axioms, no prohibited proof tokens or assumed open target. Input hashes,
commands and outputs are retained in the dated integration JSON. Prior a943969
remote CI verified successful; new remote CI remains a separate check.

The local identity first used unavailable `norm_num`; definitional `change`
resolved it without new dependencies. A root `lake --version` mistakenly
started an unrelated default-toolchain download; interrupted it. Successful
proof/build commands all used lean/ and the pinned toolchain. Neither failed
command is counted as research evidence.

**Next.** Test/prove the proposed parametric one-base repair family in TODO:
marking obstruction, allocation, distinct odd parts, sorted replay and exact
budget. The general local identity is done; the whole-family theorem is not.
Do not rerun the 29 enumeration or jump to unchecked large published cases.
See `results/2026-10-06-non-hansen29.md`. Reviewed the full source/document diff
and generated evidence before committing; final commit/push state is recorded
in the automation memory and run response.


## 2026-10-05 — Monday — completed Lean Scholz instance at 12509

Started at 08:02 AEDT. Read automation memory, roadmap, recent failed attempts,
source files and upstream definitions/licence/open statement. Clean main at
89fc727, correct solresol origin, no competing run; acquired the exclusive lock,
fetched and checked fast-forward-only (already current). Milestone 1 was complete.

**Milestone 2 completed.** Lean now proves `length12509_eq_seventeen` and
`scholz12509`: source optimum 17 and the numerical inequality with the existing
12525-addition Hansen bound. All 29,865 abstract contexts are kernel checked.
The source witness, source optimality and Mersenne upper bound remain distinct
results. No minimum Mersenne length, general conjecture or novelty is claimed.

**Concrete blocker removed.** The list-based local evaluator had timed out.
Proved exact list/bit-set membership, sound bitwise inclusion and context-checker
soundness, using each state's independently checked encoding. Reused reachability,
doubling, filtering and context enlargement; retained every state and extra edge
from the existing certificate and preserved yesterday's checkpoint. Validated
7/3 and forged/omitted-data rejection before the full instance. The exporter only
adds a bit representation; generated data is never treated as proof.

**Evidence.** Sequential 32-state comparison: old checker 17.910176 seconds,
initial bit checker 7.702352 seconds. Final full-table cost probe: 11 chunks in
11.247881 seconds. Full twelve-batch kernel build: **262.909207 seconds**, within
1200 seconds and at most three batch workers. The final library integration
passed in **84.955346 seconds**, with regenerated bytes, independent exact checks,
85 unchanged input hashes, five vendor hashes and 135 named theorem audits.
Only standard axioms; no prohibited proof tokens or imported open target.
Python 3.9.6, Lean 4.27.0 and pinned dependencies unchanged; exact arithmetic,
no seed. OEIS/Clift witnesses re-read on 5 October and matched the stored lists.

Initial unrestricted simplification recursed; explicit `simp only` fixed it.
An accidental root Lake invocation was cancelled, and an early data build raced
export and failed before its successful retry. No timeout or failed attempt is
counted as mathematical evidence. Reports: `results/2026-10-05-scholz12509-lean.md`,
`results/2026-10-05-bit-context-checks.json`, and the dated integration JSON.

**Next.** Milestone 3: validate the documented non-Hansen chain ending at 29,
state a specific stronger hypothesis and run an exact bounded refutation test.
No extension experiment was performed today; no more 12509 exclusion work is
needed. Reviewed complete source/document diffs and generated proof declarations
before committing and pushing the verified result.

## 2026-10-04 — Sunday — context-sharing soundness and a checked terminal portion

Started at 08:00 AEDT. Read automation memory, instructions, roadmap, recent
failures and actual sources; clean main at 4e346f9, correct solresol origin,
no competing repository run. Acquired the run lock, fetched origin and checked
fast-forward-only (already current). Reinspected the pinned upstream definition,
open statement and licence. Milestone 1 remained complete; work targeted milestone 2.

**Closed obligations.** Proved `ChainReach.enlarge`, context-superset local-check
soundness and the lower-bound bridge, including filtered coverage and every
child's retained values, new value, endpoint and decreasing budget. Exact
compression of the full saved DAG yields 29,865 contexts. Naive union with
unchanged edges is false at two groups: seven cross-context sums need additional
edges, handled by six extra gap states. No node-ID-only truth cache is used.

The first compiled checkpoint verifies 2,496 local contexts. Its aggregate
proves exclusion for every gap-labelled context in that checked prefix using a
constant lookup, without assuming the remainder accepted. This closes a terminal
portion and the sharing soundness obligation. **No new numerical bound was
obtained:** Lean still has `16 ≤ ell(12509) ≤ 17`; optimum 17 and the full Scholz
instance remain computational. Milestone 2 is not complete.

**Limits and reassessment.** Whole sequential acceptance timed out at 1500 seconds.
A checkpointed, at-most-three-worker attempt timed out at 1800 seconds, retaining
only Part00 (1184-second first compilation). Unverified candidate parts and the
candidate final theorem were moved outside the compiled library. Host load and
memory pressure were substantial. Lookup specialisation and direct Boolean
sublist probes showed no material improvement; a residue-envelope experiment
pruned zero occurrences for moduli 2 through 16384 (powers of two). These variants
were not added to the library. Do not repeat the full builds unchanged: retain
the checkpoint and profile compact local set operations on expensive split
contexts before implementing a replacement, with an explicit soundness bridge.

**Checks.** The retained build, small abstraction checks, full existing exact
integration, generated-file comparisons and 121-theorem dependency audit passed
in 108.402295 seconds. Only standard axioms; no sorry/custom axiom/native acceptance
or assumed target. Python 3.11.6, Lean 4.27.0 and pins unchanged; exact arithmetic,
no seed. Source witnesses re-read from OEIS and Clift on 4 October and matched
the stored lists. No extension experiment, larger-data optimum or novelty claim.
The CI allowance is now 60 minutes for the long cold checkpoint compilation.

Evidence and commands: `results/2026-10-04-context-sharing-lean.md`, companion
probe JSON, `results/2026-10-04-integration-checks.json` and the source-recheck JSON.
Next obligation remains complete kernel acceptance, then optimum 17 and the
Hansen/Scholz combination. Clift's non-Hansen chain ending at 29 remains deferred.

## 2026-10-03 — Saturday — publication packaging

At the user's explicit request, prepared the first public software release,
"Hansen's Addition-Chain Construction in Lean 4", version 0.1.0. The checkout
was clean on main at 4ed8f96; fetched origin and fast-forward check was current.
Added the Apache-2.0 licence, retained upstream attribution, disclosed extensive
Codex assistance, and supplied CFF and Zenodo metadata with no invented DOI,
ORCID, affiliation or peer-review claim. No mathematical sources changed.

**Checks.** The official CFF 1.2.0 JSON schema accepts CITATION.cff; metadata
versions agree and the workflow parses. Existing full integration passed once
in 56.831131 seconds with Python 3.11.6 and pinned Lean 4.27.0: 111 theorem
dependency audits, build, vendor hashes, exact searches and independent
certificate checks. Report: .git/publication-integration.json (local evidence;
the public CI emits its report in its run log). Exact arithmetic, no seed.
CI uses pinned checkout/Lean actions on disposable GitHub-hosted Ubuntu runners;
public fork code will not run on the personal raksasa host. The initial remote
CI result is to be checked before publishing the release tag.

**Publication limits.** This run makes no substantive mathematical research
advance. Milestone 1 remains complete; milestone 2 still needs the kernel-checked
exclusion through 16 additions. The result is a formalisation of a classical
construction, with no established priority claim. Zenodo deposit publication
requires the author's account connection; metadata alone is not a DOI.

Palomar, announced by Tao on 18 August 2026, is a relevant additional registry:
https://terrytao.wordpress.com/2026/08/18/palomar-a-registry-of-lean-verified-mathematics/
Its submission requirements, inspected 3 October 2026 at
https://palomar-registry.org/how-to-submit, require a separate readable Challenge,
Solution, Comparator configuration, formalization.yaml, and module headers in
all regular Lean files. This repository is not yet submission-ready; no registry
submission or acceptance is claimed. That work is separate from this release
and the active mathematical proof obligation. Zenodo guidance checked at
https://help.zenodo.org/docs/github/enable-repository/.

## 2026-10-03 — Saturday — formal exclusion through 15 additions for 12509

Australia/Sydney, starting 08:00 AEST. Read automation memory, repository
instructions, current roadmap/log, previous failed probes and actual sources.
Clean main at 55835d8, correct solresol origin, no competing process; acquired the
exclusive run lock and fetched/fast-forwarded (already current). Reinspected the
pinned upstream definitions, open statement and licence. Milestone 1 was complete.

**Substantive advance.** Proved `sixteen_le_length12509`, strengthening the formal
source interval from [14,17] to **[16,17]**. The exact generator and independent
checker supplied a 475-node certificate covering 7544 actual prefixes. Lean now
excludes every chain through 15 additions, including arbitrary earlier summands.
The existing 17-step witness supplies the upper bound and infimum nonemptiness.

**Evaluation blocker resolved for this case.** Generalised node lookup while
reproving soundness, used balanced constructor data and Boolean list checks,
and proved a context-specific split composition lemma. The emitted 403 proof
fragments each retain their actual prefix. Leaf checks have at most 100 rule
occurrences. Data reification emits only expressions, never proofs. Sequential
elaboration succeeded where monolithic and asynchronously queued checks exceeded
stack, time or 2 GB memory limits. Explicit primitive recursion failed to solve
the monolithic limit and was discarded. No truth is cached by shared node ID.

**Verification.** Final normal Lean build: 759 jobs, 136.47 seconds (new lower-bound
module about 128 seconds). Existing full integration ran once in 50.726068 seconds:
111 audited theorems, 61 input hashes and five vendor hashes; independent exact
checks, regenerated fixture byte comparison, build and audit all passed. Only
standard axioms; no sorry/custom axiom/native evaluator/assumed target in the
accepted proof. Python3.9.6, Lean4.27.0 and dependency pins unchanged, exact
integers, no seed. Failed error-recovery declarations are not counted as proofs.
Final input hashes match the checked source. Reviewed source, generator, emitted
proof structure, evidence and documentation; staged whitespace check passed.

**Limits and next.** Milestone 2 remains active: exclude every chain through
16 additions, establish optimum 17, then combine with the existing Hansen bound
12525. The full DAG has 1,345,873 contextual occurrences and still lacks a Lean
acceptance theorem. Profile a representative bounded slice and reduce repeated
coverage work before attempting its full context-specific composition. No
minimum Mersenne chain, new literature frontier or extension hypothesis is claimed.
Milestone 3 remains deferred. Commands, measured failures and evidence:
`results/2026-10-03-exclusion-lower-bound-lean.md` and companion JSON reports.

## 2026-10-02 — Friday — exclusion soundness and ell(7)=4 in Lean

Australia/Sydney, starting about 08:01 AEST. Read instructions, automation
memory, roadmap, dated reports/log and actual Lean/Python sources. Clean main at
ea07fe5, correct solresol origin, no competing process; acquired the exclusive
run lock and fetched/fast-forwarded (already current). Milestone 1 was complete,
so continued milestone 2's proof obligations despite the computational-day guide.

**Substantive advance.** `Exclusion.lean` proves completeness of increasing
reachability for arbitrary upstream-valid prefix extensions, extension doubling,
and context-sensitive soundness of all bound/gap/split rules. Acceptance now
implies a lower bound on `additionChainLength` when a witness supplies
nonemptiness. Kernel-checked the existing three-node 7/3 certificate and combined
it with a four-step witness to prove `ell(7)=4`. No restriction to star chains or
assumed target enters the proof. The Lean rules permit extra checked edges and
forward references; no Python/Lean checker equivalence is claimed.

**Large-instance obstacle.** Added only the typed-data transport needed to try
the existing 12509 DAG. Raw literals (29437 nodes, 195745 edges, 230 array chunks)
plus kernel decide timed out at 120.021501 seconds. A separate declarations-only
probe timed out at 60.081456 seconds. Both used Lean's 2048 MB allocation limit
and one worker. No completed large theorem or lower bound resulted. Next change
the data representation/compilation strategy, separate preparation from checking,
and if necessary compose context-specific subtree proofs. Do not repeat the same
unprofiled expansion or cache conclusions solely by node id.

**Verification.** Final existing integration ran once in 50.340364 seconds:
757 Lean jobs, 106 audited theorems (12 new), 57 input/five vendor hashes, and
all existing exact searches/checkers passed. Python3.9.6, Lean4.27.0, unchanged
pins, exact integers, no seed. Only standard axioms; no sorry, custom axiom,
unsafe, native_decide or imported open Scholz theorem. Eight kernel examples
cover rule boundaries and shared-node context sensitivity. The small Python
certificate matches the Lean literal. Inspected the complete source/docs diff
and structured evidence. Details and commands:
`results/2026-10-02-exclusion-soundness-lean.md`.

**Limits and next.** Milestone 2's soundness and small-instance obligations are
closed. The 12509 source bounds remain [14,17] in Lean; the Hansen upper bound
12525 is already formal. Optimality17 and Scholz12509 remain computational until
kernel evaluation of the large exclusion completes. No new literature/frontier
or novelty claim, no Mersenne optimum, and no extension experiment. Milestone 3
remains deferred.

## 2026-10-01 — Thursday — general Hansen lift completed in Lean

Australia/Sydney, starting about 08:00 AEST. Read automation memory, repository
instructions, current roadmap/log/results and actual proofs. Clean main at
9496351, correct solresol origin, no competing process; exclusive run lock
acquired. Fetch/fast-forward-only merge was already current. Reinspected the
pinned upstream definitions/statement/licence; rechecked OEIS source and Clift
criterion. No dependency or toolchain changes.

**Milestone 1 completed.** `HansenAllocation.lean` proves base and predecessor
membership, positive exponents, no duplicate labels, exact allocated length,
endpoint envelope and both summands for every non-seed node. The ambient
allocation invariant handles retained anchors across unmarked values.
`HansenLift.lean` proves sorted chain validity, successful summand-value replay,
exactly `n-1+r` additions and the Mersenne upper bound. It reuses existing marking,
shift-accounting, injectivity and local-sum proofs. Applying it to the 17-step
12509 source proves `ell(2^12509-1) ≤ 12525` in Lean. The replay certificate is
existential for the explicit sorted chain; Python-format equivalence is not claimed.

**Checks.** Full build passed 756 jobs. Existing integration ran once, passing
in 43.178642s: 94 standard-axiom audits, 55 input/five vendor hashes, the existing
exhaustive exclusions and certificate/construction checks. Lean4.27.0,
Python3.11.6, exact integers, no seed; all subprocesses exited zero. No sorry,
custom axiom, native_decide or assumed target. The singleton mergeSort reduction
needed proved simp rules instead of decide; no mathematical hypothesis failed.
Full source/docs and structured evidence reviewed before commit. Details:
`results/2026-10-01-hansen-lift-lean.md`.

**Limits and next.** General Hansen lift and 12525 bound are now kernel checked.
Lean source bounds remain [14,17]; ell12509=17 and the full Scholz instance are
still computational results. No Mersenne optimum or novelty claim. Milestone 2
is active: exclusion-rule soundness, then kernel-check7/3, then12509 lower bound17.
Larger non-Hansen work remains deferred. No new infrastructure or experiments
were needed to close this milestone.

## 2026-09-30 — Wednesday — labelled Hansen allocation and dependency checker

Australia/Sydney, starting about 08:01 AEST. Read applicable instructions,
automation memory, current README/roadmap/log, recent results and actual
Python/Lean sources. Clean main at 817a464, correct solresol origin, no
competing research process or lock. Acquired exclusive run lock; fetch/ff-only
was already current. Rechecked primary Clift/OEIS sources; Clift retrieval
needed curl after web-tool errors and matched the earlier page hash.

**Increment.** Added a bounded label-only Hansen allocation generator and an
independent family/closure/count/endpoint checker, compiling to ordinary index
replay. Saved complete graphs for 29 and 12509. The checker reconstructs caps
from marked gaps independently of the generator's demand maxima. Documented
the finite family and exact summand rules as the next Lean interface. Added
the verifier to integration and updated README/roadmap.

**Checks.** All 5248 accepted small underlinings from 1051 source chains and
30582 masks match the existing lift. Singleton, 29 and both published 12509
sources pass; saved graphs regenerate, and node reversal preserves replay.
40 corruptions, 12 generator negatives and 14 budget/statement negatives pass
normally and under Python -O; CLI overwrite/no-file checks pass. Full
integration 54.070592s: 52 input/five vendor hashes, both 1345873-prefix
exclusions, portable replay, 754 Lean build jobs and 69 standard-axiom audits.
Python3.9.6, Lean4.27.0, exact integers/no seed, unchanged pins. Full code/docs
diffs and structured certificates/reports reviewed. Details and commands:
`results/2026-09-30-hansen-allocation.md`.

**Conclusion and next.** Saved 29/12509 allocations have 36/12526 nodes and
35/12525 additions. They reconfirm existing witnesses; no new optimum or
numerical bound. Integration retains computational ell12509=17 and Scholz
at12509, with Lean source[14,17] and Mersenne12526. No new counterexample,
failed mathematical hypothesis or novelty claim. Thursday: define the
allocated label family in Lean and prove base/shift/summand membership, then
sorted replay. Exclusion soundness and larger non-Hansen work remain deferred.

## 2026-09-29 — Tuesday — positive shifted-node injectivity in Lean

Australia/Sydney, starting about 08:02 AEST. Read applicable instructions,
automation memory, roadmap/log, recent evidence and actual sources. Clean
main at 97a558a, correct origin and no competing research process or lock.
Acquired exclusive run lock; fetch/ff-only reported already current.
Reinspected upstream definitions/Scholz statement/licences and rechecked
Clift/OEIS published witnesses, keeping source metadata.

**Increment.** Added `HansenNodes.lean` with seven general theorems: odd
Mersenne remainder, unique power-of-two/odd-part decomposition, injectivity
of `(a,k) ↦ 2^k*(2^a-1)` for positive a, positivity, doubling/base-sum
identities and duplicate-free value conversion. Six examples cover essential
boundaries, the 29 interleaving windows and arbitrary shifts of the 12/13
families in the 12509 source. Reused mathlib and the existing Brauer identity;
no dependency changes or assumed conjecture. Updated integration's audited
imports and explicit claim boundaries, README and roadmap.

**Checks.** Full integration passed in 56.332228s: 754 build jobs, 69
standard-axiom theorem audits, 46 input and five vendor hashes, both
1345873-prefix exclusions, portable exclusion replay and independent Hansen
replay, all small oracles and negative checks. Lean4.27.0/Python3.9.6, exact
arithmetic, no seed. Initial proof elaboration/rewrite errors were repaired;
final source has no proof placeholders. Full diffs and evidence reviewed.
Details and commands: `results/2026-09-29-hansen-nodes-lean.md`.

**Conclusion and next.** Positive shifted values are formally collision-free.
The allocated family, summand membership and sorted replay remain to be
formalised. Computational optimum17 and Scholz at12509 are reconfirmed;
Lean source[14,17], Mersenne12526 and Hansen budget12525 are unchanged.
No novelty or counterexample claim. Wednesday: labelled allocation/dependency
certificate for29/12509; next Lean step is summand availability and sorted
replay. Exclusion soundness and larger non-Hansen work remain deferred.

## 2026-09-28 — Monday — bounded export to Lean replay fixtures

Australia/Sydney, starting about 08:01 AEST. Read applicable instructions,
automation memory, current roadmap/log, recent results and actual sources.
Clean main at 597643f, correct origin, no competing research process or run
lock. Acquired exclusive lock, fetched and fast-forward-only merged (already
current). Rechecked Clift/OEIS sources and vendored upstream definitions/licence.

**Increment.** Added bounded Python-index to Lean-value export, with independent
integer validation before output. Saved singleton and interleaving-29 fixtures;
eight named kernel-checked replay/count/validity/bound theorems give the finite
35-step bound for `2^29-1`. Independent readback checks all 5248 accepted small
underlinings (1051 sources, 30582 masks), plus 28 negative cases, normally and
under Python -O. CLI output compiled; overwriting was refused; corrupting an
emitted summand was independently rejected by Lean. General equivalence and
Hansen generator correctness are not proved by these finite examples.

**Checks.** Full integration 43.108120s: 753 build jobs, 62 standard-axiom audits,
five vendor hashes, 44 input hashes, both 1345873-prefix exhaustive exclusions,
portable proof replay and all small regressions. Exact arithmetic, no seed,
Python3.9.6, Lean4.27.0 and unchanged dependency pins. A mistaken preliminary
root-directory Lake invocation began an unpinned toolchain download/install;
it was terminated with exit143 and supplies no build evidence. Every successful
Lean check used the pinned lean/ directory. Complete diffs and evidence reviewed.
See `results/2026-09-28-hansen-export.md` for commands, timings and limitations.

**Conclusion and next.** Finite Lean Mersenne bound at29 is35; no optimum claim.
Computational ell(12509)=17 and Scholz at12509 are reconfirmed. Lean source
interval[14,17], Mersenne bound12526 and Hansen count budget12525 are unchanged.
No new counterexample, failed mathematical hypothesis or novelty claim.
Tuesday: shifted-node injectivity, then summand availability and sorted replay;
do not repeat completed fixture work. Exclusion soundness and larger cases deferred.

## 2026-09-27 — Sunday — checked composition of weekly evidence

Australia/Sydney, starting 08:02 AEST. Clean main at ea78286, correct
solresol/scholz-brauer origin, no competing research process or lock. Read
prior run memory, current instructions, source, roadmap and dated results;
fetch/ff-only was already current. Acquired the exclusive run lock.

**Increment.** Reconciled the week's computational and Lean claims in
`results/2026-09-27-weekly-integration.md`. Integration now explicitly matches
the witness, both exhaustive search statements, full search root/frontier,
portable exclusion and standalone Hansen replay before composing its numerical
conclusion. Hashes bind the Hansen replays to the saved input. Added 26 altered
and eight missing-field report cases, checked normally and under Python -O.
No previous numerical claim needed withdrawing; this closes an integration
consistency gap, not a mathematical or checker-soundness gap.

**Checks.** Full integration passed in 55.145647s: both 1345873-visit exhaustive
12509 exclusions, portable proof replay, small lift/search oracles, 752-job Lean
build, 54 standard-axiom audits and five vendor hashes. Python3.9.6,
Lean4.27.0, pinned dependencies unchanged, exact integers and no seed. All 39
input hashes match. Rechecked published chain lists on Clift/OEIS with dated
source metadata. Reviewed complete source/docs diff and structured evidence.

**Conclusion and next.** Computational ell(12509)=17 and the 12525-step
Mersenne witness still establish Scholz at 12509. Lean source bounds remain
[14,17], actual Mersenne bound 12526, Hansen allocation budget 12525. No new
bound or theorem. Retired parent-choice/value-star and shared-node-context
shortcuts explicitly; no failed mathematical hypothesis. Monday: bounded
Python-index to Lean-value replay fixtures. Tuesday: shifted-node injectivity;
then sorted replay. Exclusion soundness remains separate, larger cases deferred.

## 2026-09-26 — Saturday — Hansen shift accounting in Lean

Australia/Sydney, starting 08:02 AEST. Read automation memory, repository
instructions, current roadmap/log, source and recent evidence. Clean main at
742db0e, correct origin, no competing research process. Fetched and ff-only
merged (already current), then acquired the exclusive run lock. Rechecked
Clift's construction and published chain fixtures, retaining retrieval metadata.

**Increment.** Added executable shift demands/maxima and per-mark caps, with
eight general Lean theorems: prefix bound by next mark, maximum equal to the
marked gap, demand bounds, cap/mark alignment and telescoping to n-1. Three
12509 specialisations prove the cap list, shift sum 12508 and allocation budget
12525. Eight kernel examples cover the empty source extension, retained anchors,
Clift's 29 example and an invalid decreasing request. Updated the Hansen verifier
to compare interval maxima with all 5248 accepted small underlinings and match
the concrete Lean source/marks/caps to the saved JSON.

**Checks.** Full integration passed in 47.006420s: all 752 Lean build jobs,
54 standard-axiom theorem audits, five vendor hashes, all lift regressions,
both exhaustive <=16-step 12509 exclusions and the portable exclusion checker.
Python3.9.6; Lean4.27.0 and dependency pins unchanged; exact integers, no seed.
No forbidden proof placeholders or custom axioms in compiled sources. Final
input hashes match; full code/docs diffs and evidence inspected before commit.
See `results/2026-09-26-hansen-shift-lean.md` and the dated integration JSON.

**Limits and next.** The formal budget does not yet supply distinct lifted nodes
or sorted replay. Lean bounds remain source [14,17] and Mersenne <=12526;
computational optimum17 and Scholz at12509 are reconfirmed. No new numerical
bound, novelty or counterexample claim. Next prove shifted-node distinctness
using odd parts, then summand availability and replay. Exclusion soundness and
7/3 remain a separate next formal task; larger non-Hansen cases stay deferred.

## 2026-09-25 — Friday — portable exclusion proof object

Australia/Sydney, approximately 08:02–08:16 AEST. Read automation memory,
repository instructions, README, TODO, recent evidence/log and actual search
and Lean certificate sources. Clean main at c003e36, correct solresol origin,
no competing process or run lock. Acquired the exclusive run lock, fetched and
ff-only merged (already current). Rechecked Clift, OEIS chain lists and Knuth's
primary search source; no published minimum-length table was imported.

**Increment.** Added an exhaustive exclusion-certificate generator, independent
checker and regression suite. Saved the 12509/16 proof object: 29,437 shared
nodes, 2,464,503 bytes, covering 1,345,873 contextual occurrences. Rules are
an exact doubling bound, missing last-step summands and complete next-value
splits. Sharing syntax never bypasses checking each chain context. Documented
rule soundness and the remaining Lean interface in
`results/2026-09-25-exclusion-certificate.md`; integrated saved-proof checking.

**Checks.** All 576 small decisions match 78,758 unpruned prefixes: 374
exclusions, 202 witnesses. All 32 rejection cases, seven invalid generator
inputs, exact/insufficient budgets, no-file-on-witness/budget and overwrite
protection passed. An adversarial shared-node proof for 15 is correctly
rejected. Standalone checker checks survive Python -O. Final deterministic
regeneration matched the saved object in 12.572508s; checking took 13.591166s;
the dedicated verifier took 26.833186s. Full integration passed in 51.246500s,
including both prior 12509 exclusions, all lift regressions, five vendor hashes,
pinned Lean build and 43 standard-axiom audits. Python 3.9.6; exact integers,
no seed, unchanged Lean pins. All final input hashes matched. Reviewed full
source/document diffs and structured proof/report data before commit.

**Conclusion and limits.** The existing computational optimum 17 and Scholz
instance at 12509 now have portable exclusion evidence. No new numerical bound
or Lean theorem. Lean source bounds remain [14,17], Mersenne bound 12526.
No conjecture counterexample or novelty claim. The regression retires the
possible implementation shortcut of caching proof truth solely by shared node
id; it is not a failed mathematical hypothesis about addition chains.

**Next.** Prove the three exclusion rules and context-sensitive checker soundness
against upstream IsAdditionChain, then kernel-check 7/3 before scaling to 12509.
Saturday's Hansen shift maximum and telescoping count remain scheduled; the
underlining invariant is complete and larger non-Hansen work stays deferred.

## 2026-09-24 — Thursday — Hansen marking and anchor invariant in Lean

Australia/Sydney, approximately 08:00–08:12 AEST. Read automation memory,
supplied AGENTS instructions, README, TODO, recent logs/results and actual
source, including upstream definitions, Scholz statement and licence. No
applicable on-disk AGENTS.md. Clean main at f598388, correct solresol origin,
no competing process or lock. Acquired the exclusive run lock, fetched and
ff-only merged (already current). Rechecked Clift's criterion and both
published 17-step source lists; no original Hansen scan or larger data used.

**Increment.** Added a decidable Hansen marking checker, source replay and
length proofs, latest-marked-anchor identity, stored-mark maximum, continuation
at arbitrary source cuts and explicit final-mark theorem. Checked the 12509
marking, source replay and 17-step count in Lean. The marking and all oriented
parent indices match the saved Python certificate. Ten general and five
concrete theorems are new. See `results/2026-09-24-hansen-underlining-lean.md`.

**Checks.** Final build completed 751 jobs. Combined integration passed in
29.925100s, including 43 theorem axiom audits (standard axioms only), five
vendor hashes, all prior lift tests and both independent <=16-step exclusions.
Nine new kernel-evaluated examples cover valid and invalid markings. The
fixture match took 0.003964s. Python3.11.6; Lean4.27.0/mathlib pins unchanged;
exact arithmetic, no seed. All final source hashes and commands are retained.
Development corrected syntax/normalisation and HTML-whitespace checks; no
mathematical hypothesis failed. Reviewed the complete code/document diff and
structured evidence before commit.

**Limits and next.** Underlining is formalised; the Hansen Mersenne lift,
its shift count and source optimality are not. Lean bounds remain [14,17]
and Mersenne <=12526; computational ell(12509)=17 and Scholz at 12509 were
rechecked. Next prove each marked interval's maximum shift, then telescope
the count to n-1 and construct sorted shifted nodes. For computational work,
prepare Lean-checkable exclusion evidence. Larger non-Hansen cases stay deferred.

## 2026-09-23 — Wednesday — exact exclusion closes the 12509 gap

Australia/Sydney, starting 08:00 AEST. Read automation memory, supplied AGENTS
instructions, README, TODO, dated evidence/log and actual source. No applicable
on-disk AGENTS.md; clean main at 50a8f57, correct solresol origin, no competing
research process. Acquired the exclusive `.git` run lock; fetched and ff-only
merged (already current). Rechecked Clift's primary account and chain, Knuth's
search source, Flammenkamp's methodology/data page and OEIS's witness lists.
Direct OEIS HTTP requests failed; no inaccessible optimality table was trusted.

**Increment.** Added a bounded C++17 exhaustive value-chain search, independently
written Python decision procedure, unpruned small oracle and checkpoint tests.
Both traversals exclude **every chain of at most 16 additions for 12509**,
completing after **1,345,873 prefixes**. Combining this with the checked
17-step source and saved Hansen certificate establishes ell(12509)=17 and
`ell(2^12509-1)<=12525=12508+ell(12509)` computationally. The optimal marked
source now also establishes the Hansen-number classification locally.
See `results/2026-09-23-optimality.md` for the completeness argument and limits.

**Checks.** Standalone verification passed in 16.561875s (C++ exclusion
0.152061s; Python exclusion 12.714011s). Python 3.11.6, Apple clang 21.0.0,
standard libraries, exact integers, no seed or imported optimum. Both engines
match all 576 target/limit decisions against 78,758 unpruned prefixes. All
132 optimal chains for 29 are partitioned by checkpoint frontiers at five
caps; every pending subtree is restarted and checked. Ten invalid requests,
zero/exact-budget boundaries, a non-star searched suffix, and full Mersenne
certificate replay pass. Development corrected a test that wrongly expected
a budget stop when the eighth visited node already held an eight-entry witness.
Source hashes and exact commands/outputs are retained in the dated reports.
Full integration passed in 30.853803s, including repeated exclusions, prior
lift checks, the pinned Lean build, 28 axiom audits and five vendor hashes.
Existing-report refusal preserved bytes; all recorded source hashes match.
Final review added an explicit C++ header and a tested Python -O rejection guard;
verification was rerun on the final source bytes. Full source/document diff and
all generated command records were reviewed before commit.

**Limits and next.** This is computational exhaustion, not a new Lean theorem
or novelty claim. Lean source bounds remain [14,17]; its Mersenne bound remains
12526. The star optimum 18 is still a literature claim. No universal Scholz
proof, minimum Mersenne length or counterexample is claimed. Thursday's Hansen
underlining invariant remains next, followed by formalising exclusion evidence.
Larger non-Hansen cases remain deferred. Prior dated evidence is preserved.

## 2026-09-22 — Tuesday — whole-star constructive Lean proof

Australia/Sydney, approximately 08:00–08:09 AEST. Read automation memory,
README, TODO, recent reports/log and the actual sources, including upstream
definitions, Scholz statement and Apache-2.0 licence. No on-disk AGENTS.md;
followed supplied instructions. Clean main at c9c2c49, correct origin, no
competing process; acquired exclusive `.git` run lock, fetched and ff-only
merged (already up to date).

**Increment.** Added checked star-source increments and explicit whole-lift
certificates in `StarLift.lean`. Proved source validity, endpoint and length,
successful lift replay, stored Mersenne membership and exactly `n-1+r`
additions, including `[1]`. Proved the conditional Scholz corollary when the
source is optimal. Rechecked OEIS's 18-step 12509 list and instantiated the
general proof to obtain the formal bound `ell(2^12509-1) <= 12526`.
Expanded the axiom audit and corrected stale formalisation metadata in the
Python-only verifier. Full account: `results/2026-09-22-star-lift-lean.md`.

**Checks.** New Lean module and instance compiled (750 jobs). Final integration
passed in 12.915720 seconds: cached build 2.416202s, all 28 theorem axiom
audits 7.024810s, previous Python star/Hansen enumerations, both saved large
certificates and five vendor hashes. No `sorry`, custom axiom or `native_decide`
in compiled local sources; only standard axioms in the audit. Seven new small
examples cover the singleton, complete replay and invalid increments. Source
and increment lists match the existing JSON fixture exactly. Dependency pins
unchanged; complete command outputs and input hashes retained. Development
normalisation errors were fixed without weakening the claims. Full diff reviewed.

**Conclusion and limits.** Complete star construction is now formalised, with
a numerical Lean bound at 12509. Monday's 12525 Python Hansen bound is stronger
and still not formalised. Neither optimality nor Scholz at 12509 is established;
local source bounds remain [14,17]. No novelty, new best numerical bound,
counterexample or failed mathematical hypothesis is claimed.

**Next.** Wednesday: primary optimality data and methodology. Thursday: checked
Hansen underlining and its anchor invariant. The whole-star invariant is done;
larger non-Hansen cases remain deferred.

## 2026-09-21 — Monday — Hansen certificate improves 12509 bound

Australia/Sydney, approximately 08:01–08:09 AEST. Read automation memory,
README, TODO, recent evidence/log and actual Python/Lean sources. No applicable
on-disk AGENTS.md; followed supplied instructions. Clean main, correct origin,
no competing process or run lock; acquired the exclusive `.git` lock, fetched
and fast-forward-only merged (already up to date at 13cd889).

**Increment.** Retrieved Clift's primary exposition of Hansen underlining and
edge labelling. Implemented a complete detector over source values and a lift
that explicitly stores all required shifted Mersenne values, then sorts them
into an ordinary summand-index certificate. Re-fetched and matched both the
OEIS and Clift 17-step lists for 12509. Both yield **12,525 additions**; saved
the full OEIS-based certificate. Extended the integrated verifier and updated
the roadmap. Hansen's original article scan remained inaccessible; no claim
to have inspected its proof. Full construction, source details and limits:
`results/2026-09-21-hansen-lift.md`.

**Checks.** Exhaustive small family: 1,051 sources (<=6 steps, endpoint<=32),
30,582 masks, all 5,248 accepted markings lifted and independently checked.
DP matched the brute-force oracle; 842 all-marked star lifts matched the old
generator. Seven sources had no underlining, which says nothing about their
endpoint's optimal-chain classification. Two known structural examples at 29,
21 negative checks, both 12509 witnesses and exact stored-certificate replay
passed. Standalone verifier: 1.864757s. Integration: 16.384824s, including the
previous checks, pinned Lean build (749 jobs), 15-theorem axiom audit and five
vendor hashes. No Lean changes or new formal theorem. Both new CLIs refused
existing output without changing bytes. Complete input hashes and command
outputs are saved in the dated JSON reports.

**Conclusion and limits.** Improved checked numerical bound:
`ell(2^12509-1) <= 12525`. Still no local proof of `ell(12509)=17` or of the
Scholz bound at 12509: the locally bounded RHS is [12522,12525]. No novelty,
minimum Mersenne length, non-Hansen number or conjecture counterexample claim.
No failed new hypothesis; structural regressions confirm documented examples.

**Next.** Tuesday: whole-star Lean induction and length telescoping. Next
computational day: auditable optimality evidence for 12509, with bounded
exclusion searches only if needed. Hansen formalisation follows the star
proof; larger cases remain deferred. Complete diff reviewed before commit.

## 2026-09-20 — Sunday — integrate evidence and tighten claim limits

Australia/Sydney, approximately 08:00–08:06 AEST. Read prior automation memory,
README, TODO, dated results/log and actual Python/Lean sources, upstream
definition/statement snapshots and licence. No applicable on-disk AGENTS.md;
followed the supplied instructions. Clean main, correct solresol origin, no
competing process or lock. Fetch and ff-only merge were already up to date at
1678d95; acquired `.git/scholz-brauer-research.lock` before editing.

**Increment.** Added one reproducible integration command with input hashes,
five vendored hash checks, three Python checks, pinned Lean build/version and
15-theorem axiom audit. It rejects missing/unapproved axiom entries and refuses
existing report paths. Fixed the small verifier's hard-coded 18 September date.
Reconciled the README and roadmap against current evidence; dated historical
reports and the complete Mersenne certificate were preserved.

**Checks.** Integration passed in 14.365812 seconds: 842 bounded star prefixes,
binary exponents 1..256, seven witness negatives and 23 lift negatives, exact
12526-pair replay and value-only star check; Lean build passed 749 jobs in
5.411261 seconds and the axiom audit in 7.704705 seconds. Python 3.9.6 and
Lean 4.27.0; dependency pins unchanged. Four bad audit fixtures rejected, two
valid audit fixtures accepted; existing-output refusal preserved report bytes.
No source inputs changed during integration. Reopened OEIS A349044 and matched
both published lists, noting its erroneous non-star-step index gloss. See
`results/2026-09-20-integration.md` and the accompanying full JSON evidence.

**Conclusion and limits.** No new chain bound or Lean theorem. Locally,
12508+ell(12509) is in [12522,12525]. Even the planned 12525 witness needs
ell(12509)>=17 or another sufficient argument before it proves Scholz at 12509.
The current 12526 witness does not decide that inequality. Explicitly retained
Friday's rejected test-design assumption about chosen parents versus alternative
star decompositions; no failed research conjecture or counterexample occurred.
Hansen classification, optimality and the whole-star Lean lift remain open
tasks here, with no claim about the current literature frontier.

**Next.** Monday: primary Hansen construction and checked stored-value
requirements. Tuesday: compose blocks and prove the whole-star invariant and
telescoping length. Reviewed the full source, report and documentation diff
before committing; no larger non-Hansen work scheduled yet.

## 2026-09-19 — Saturday — Lean certificate for one Brauer block

Australia/Sydney, approximately 08:01–08:07 AEST. Read the automation memory,
README, TODO, prior logs/results, Lean/Python sources and vendored upstream
implementation, statement and licence. No on-disk AGENTS.md was found; followed
the supplied instructions. Verified clean `main`, correct solresol origin and
no competing research process, acquired the exclusive `.git` run lock, fetched
origin and fast-forward-only merged (already up to date at `df17939`).

**Increment.** Added `BrauerBlock.lean`: executable doubling certificates,
replay composition, and a conditional constructive block theorem. From a valid
chain ending at `2^a-1` and containing `2^b-1`, it proves successful replay to
`2^(a+b)-1`, exactly `b+1` new additions, and retention of all old values.
The corresponding numerical upper-bound corollary is also proved. Reused the
upstream addition-chain API and local certificate proofs. Toolchain and
dependency pins are unchanged; extended `Audit.lean` to cover the new theorems.

**Verification.** Final `lake build`: 749 jobs, 11.97 seconds. Axiom audit:
11.44 seconds; only standard Lean axioms, with no `sorry`, custom axiom,
`native_decide`, or assumed Scholz statement. Five kernel-evaluated examples
cover successful, empty-doubling and rejected blocks. Reran the two independent
Python checks for the 17-step 12509 witness and the stored 12526-step Mersenne
certificate; both passed, including seven invalid fixtures and value-only star
validation. Rechecked all upstream snapshot hashes and reopened the pinned
primary source definitions and statement. Development path/elaboration errors
and final evidence are recorded in `results/2026-09-19-brauer-block.md`.

**Conclusion and limits.** One general Brauer block is now formalised. Whole
star-chain induction, its telescoping length, and the formal 12509 Mersenne
instance remain unproved. No equivalence between Python index certificates and
Lean summand-value certificates, new 12509 bound, optimality, Hansen result,
counterexample or novelty is claimed. No failed mathematical hypothesis arose.

**Next.** Sunday integration; then compose blocks over checked star-source
steps and prove the `n-1+r` total. Hansen primary-source retrieval and the
12525 certificate remain the next computational target. Reviewed the complete
staged source, evidence and documentation diff before committing.

## 2026-09-18 — Friday — explicit star/Brauer lift certificate

Australia/Sydney, approximately 11:05–11:15 AEST. Read the prior run memory,
README, TODO, research log, dated evidence and actual Python/Lean sources.
No applicable on-disk AGENTS.md was found; followed the supplied instructions.
Verified origin `git@github.com:solresol/scholz-brauer.git` and clean `main` at
`9208036`. Fetch and fast-forward-only merge reported already up to date.
No competing research process or run lock was found; acquired a temporary
exclusive lock in `.git` before editing.

**Increment.** Added a star-chain Mersenne lift generator and a separate generic
summand-index replay checker, plus a value-only star checker and deterministic
bounded verifier. Rechecked the OEIS 18-step star witness for 12509 and Brauer's
original 1939 construction. Saved the complete 12,526-pair certificate and
source fixture. The generator accepts `[1]` and rejects non-star input before
emitting pairs. See `results/2026-09-18-star-lift.md` for the construction,
source URLs/access dates, certificate format, commands and SHA-256.

**Checks.** Python 3.9.6, standard library only, exact integers, no random seed.
`python3 scripts/verify_star_lift.py --output results/2026-09-18-star-lift-checks.json`
passed in 0.318886 seconds: all 842 star prefixes with at most six steps and
endpoint at most 32; binary lifts for 1..256; the saved 12509 certificate;
23 negative checks. Standalone certificate replay and value-only checking
verified exactly 12,526 additions and endpoint `2^12509-1`. Reran the existing
`python3 scripts/check_12509.py`; the 17-step witness and seven negative checks
passed. No Lean files changed and no Lean build was run today.

The first verifier run caught an incorrect negative fixture: a chosen non-star
summand pair can have a star alternative (`6=3+3=5+1`). Corrected the fixture
and retained the alternative-decomposition case as a positive regression.
No failed mathematical hypothesis or conjecture counterexample was found.

**Conclusion and limits.** Checked witness: `ell(2^12509-1) <= 12526`.
This is neither an optimum nor the Scholz bound for 12509. The length-12525
target and Hansen construction remain work to do. Enumeration was exhaustive
only within the stated star-prefix test family, not an optimality search.
No novelty or current-frontier claim is made. Direct retrieval of Clift's
page failed again; search-index text was not used to certify larger cases.

**Next.** Saturday: prove the doubling-block endpoint and length in Lean,
using `append_sum`. Next computational step: retrieve Hansen's primary
construction and attempt the 12525 certificate. Reviewed the full code/document
diff and replayed every pair of the generated certificate before committing.

## 2026-09-17 — Thursday — Lean certificate foundation

Started about 08:01 AEST (Australia/Sydney). This is the first daily run.
Origin was verified as `git@github.com:solresol/scholz-brauer.git`; the checkout
was clean on `main` at `e062e09`. `git fetch origin` followed by
`git merge --ff-only origin/main` reported already up to date. No competing
research/Lean process or run lock was present. A temporary lock in `.git`
protected this run.

**Reconciliation.** Only README.md existed. No advertised `src/`, experiments,
results, tests or Lean code existed. Corrected the README's claim that a checked
Brauer lift already existed, and separated literature leads from local results.

**Increment.** Adapted the inspected Apache-2.0 formal-conjectures addition-chain
API at a pinned commit. Added executable summand-pair replay and proved append
correctness, replay correctness, exact step count and the induced upper bound
on minimum chain length. Added the published 12509 witness, direct kernel
validation independent of replay, and a Python check which reconstructs all
possible parent pairs from the list. Pinned Lean, mathlib and the dependency
manifest. Source provenance and licence files are retained.

**Checks and evidence.**

- `cd lean && lake update`, then `lake update mathlib` after replacing the tag
  with its resolved commit, installed the locked dependencies using the cache.
  An initial `lake update` in the repository root lacked a Lake configuration
  and failed; elan selected/downloaded 4.34.0 there. All project builds use the
  explicit `lean/lean-toolchain` pin to **4.27.0**, not that default toolchain.
- The first actual build exposed the upstream Nat lattice module rename;
  adapting its import to the 4.27.0 path fixed it. The first successful build
  took 40.99 seconds. The final build after the attribution comment change,
  `/usr/bin/time -p lake build`, passed all 748 jobs in **16.07 seconds**;
  output is in `results/2026-09-17-lean-build.txt`.
- `lake env lean Audit.lean` passed. Key theorems use only standard Lean
  axioms (`propext`, `Quot.sound`, and for infimum-based bounds,
  `Classical.choice`). The direct 12509 predicate check has no axioms.
  See `results/2026-09-17-lean-axioms.txt`. No compiled local proof contains
  `sorry`, a custom axiom, `native_decide`, or an assumed target conjecture.
  The upstream open statement is stored outside the compiled library.
- `python3 scripts/check_12509.py` (Python **3.9.6**) passed for the one
  18-entry chain and seven invalid fixtures. It reports 17 additions and the
  sole non-star step at index 6, `24=12+12`, immediately after 13. Exact output,
  parent indices and measured sub-millisecond runtime are in
  `results/2026-09-17-python-check.json`. This is deterministic checking, not
  exhaustive chain search; no random seed was used.
- Rechecked all five upstream snapshot hashes and compared the complete
  adapted source against the original after the documented compatibility
  transformations. Reviewed the complete staged diff and ran
  `git diff --cached --check` before committing.

**Conclusion and limits.** Formally proved `14 ≤ ℓ(12509) ≤ 17`. The replay
method works for general strictly increasing certificates, including non-star
steps. This does not prove the optimum 17, any Hansen classification, or the
Scholz bound for 12509. No chain for `2^12509-1` was generated. No new
counterexample or novel mathematical theorem is claimed.

**Next.** Build an explicit star/Brauer Mersenne lift with independent checks,
then formalise its endpoint and step count. Retrieve the primary Hansen
construction before attempting the missing step for 12509. See TODO.md.
