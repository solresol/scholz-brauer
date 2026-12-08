# Research roadmap

## Review weekly human literature findings before choosing research

Before choosing research on each run, review the latest findings from the
separately scheduled weekly human-authored literature check for this exact
problem and its key sublemmas. Reuse those findings; a fresh search on every run
is not required. The weekly check should prioritize new and revised arXiv papers
and relevant mathematics, theoretical computer science and computational journals,
and broaden beyond familiar authors and sources.

Keep a dated source record in the research notes: source URLs, paper versions
and access dates, changes since the previous check, whether each finding is a
proved result, computational evidence or an unverified claim, and its effect on
the next research choice. Read the actual theorem hypotheses and match them to
this project's formulation; similar titles do not establish equivalence. Other
bots' claimed results are not established progress. Reuse and cite applicable
results with license and attribution respected, and retire superseded searches
while preserving the record of retired hypotheses and existing proof standards.
If the weekly findings are missing, stale or sources are unavailable, record that
limitation rather than claiming no progress elsewhere. This requirement alone
is not evidence that a literature check occurred. Do not contact authors, change
dependencies or broaden the research target without authorization. This section
does not enable or modify any schedule.

Updated 2026-12-08 UTC / 9 December (Wednesday, Australia/Sydney).

The full published startup gate passes on 17 November UTC / 18 November Sydney,
reusing the prepared runtime after its separate repair. This research invocation
does not repair shared state. The earlier missing-receipt failure remains in
the research log as historical evidence.

Latest weekly handoff: [13 November literature checkpoint](results/2026-11-06-literature-review.md#13-november-2026-checkpoint).
The linked handoff is stale as of 9 December. Its two August
multi-step-optimization copies have different hypotheses and do not supply an
unrestricted proof; the earlier counting and sigma/tau/star-chain limitations
remain. Continue the twelve-family non-Hansen reductions without inferring a
universal lift.

## Verified foundation

- [x] Reconcile the initial README with the README-only checkout.
- [x] Pin Lean/mathlib; inspect and adapt the formal-conjectures addition-chain API.
- [x] Prove summand-pair replay correctness and its exact step count.
- [x] Check the published 12509 witness in Lean and independently in Python.
- [x] Generate and independently check the 12526-step star lift for 12509.
- [x] Check all star prefixes with at most six steps and endpoint at most 32,
  binary lifts for 1..256, and malformed/corrupted certificates.
- [x] Prove doubling certificates and a Brauer block in Lean: replay success,
  endpoint, exact added length, and preservation of stored values.
- [x] Integrate small Python checks, Lean build and axiom audit in one command;
  retain input hashes and correct the stale regression-report date.
- [x] Reconcile the week's witnesses, formal proofs and remaining optimality gap.
- [x] Retrieve Clift's primary account of Hansen underlining and edge labelling.
- [x] Implement a complete underlining detector and exact stored-shift lift;
  independently replay a saved 12525-step certificate for 12509.
- [x] Compare against all marking masks for 1,051 small source chains; check
  all 5,248 accepted lifts and both published 17-step 12509 sources.
- [x] Prove complete star-source replay, stored Mersenne membership and exact
  `n-1+r` count in Lean, including `[1]`; instantiate the 18-step 12509 source.
- [x] Prove the conditional Scholz corollary for an optimal checked star source;
  audit all new theorems and distinguish the formal 12526 bound from Python's 12525.

- [x] Exclude all <=16-step chains for 12509 with two independent exact traversals;
  cross-check 576 small decisions against unpruned enumeration and test restart
  frontier coverage. Combine with the saved lift to establish Scholz at 12509
  computationally, without treating the search as a Lean proof.

- [x] Formalise a decidable Hansen marking checker, source replay and exact
  source length; prove the latest-marked-anchor invariant at every source cut,
  stored-mark maximum and mandatory final mark. Check the 17-step 12509 marking
  in Lean and match it to the saved Python certificate.

- [x] Generate a portable exclusion DAG for 12509 and independently check every
  rule, complete split and context of shared nodes. Compare all 576 small
  decisions against unpruned enumeration and test malformed, omitted-branch,
  shared-context and budget cases. Save reproducible evidence and integrate it.

- [x] Prove in Lean that each marked interval has maximum shift equal to its
  endpoint gap, and telescope the shift caps to n-1. Specialise the count to
  12509: 12508 shifted copies plus 17 source steps gives budget 12525. Match
  marked caps to the saved JSON and check all 5248 accepted small underlinings.

- [x] Integrate the 21–26 September evidence with explicit matching of source,
  exclusions and Mersenne witness; rerun full integration and adversarial report
  checks. Keep computational optimality, formal shift budget and formal Mersenne
  bound separate in the weekly evidence map.

- [x] Export checked index certificates to bounded Lean value fixtures; kernel-check
  singleton and Clift interleaving-29 replays, independently read back all 5248
  small accepted underlinings, and reject corrupted emitted replay in Lean.

- [x] Prove positive shifted-Mersenne injectivity and duplicate-free value
  conversion in Lean; prove positivity and local doubling/base-sum identities.
  Audit all seven new theorems; keep allocation and sorted replay separate.

- [x] Expose bounded labelled Hansen allocations and their summand dependencies.
  Independently check complete families, closure, count, endpoint and sorted
  replay for 29 and both 12509 sources; compare all 5248 small underlinings,
  reject corrupted objects and save reproducible 29/12509 allocations.

## Milestone 1 — general Hansen lift: COMPLETE

- [x] Define the finite allocated label family and prove base/shift membership.
- [x] Prove positive exponents, no duplicate labels or values, and exact size.
- [x] Prove availability of both summands for every non-seed node, including
  retained anchors across unmarked values.
- [x] Prove the endpoint envelope and both endpoint memberships.
- [x] Prove sorted chain validity, successful replay and exactly `n-1+r` additions.
- [x] Apply the general theorem to the 17-step source for 12509, proving
  `ell(2^12509-1) ≤ 12525` in Lean. Audit all dependencies.

`HansenAllocation.lean` and `HansenLift.lean` complete the proof obligations.
The replay theorem exhibits a summand-value certificate for the explicit sorted
chain; it does not claim equality with the saved Python index certificate.
No further exporters, allocation checkers or small Hansen enumeration are needed.

## Milestone 2 — end-to-end Lean Scholz at 12509: COMPLETE

- [x] Formalise the portable exclusion rules (`bound`, `gap`, `split`) and prove
  soundness for arbitrary valid prefixes against upstream `IsAdditionChain`.
  Prove the extension doubling bound, complete reachability representation and
  transport from accepted exclusion to the infimum defining `ell`.
- [x] Kernel-check target 7 with limit 3 and conclude `ell(7)=4` using a witness.
- [x] Kernel-check the 12509 lower bound with measured resource limits, obtaining
  `ell(12509)=17`; combine with `mersenne12509_length_le_12525`.

`Exclusion.lean` covers the first two obligations. Its split rule checks all
necessary next values and all supplied children; extra edges add obligations.
Recursion decreases the step budget, and all shared nodes are checked in context.
The 16-addition JSON is the source for the now-completed exclusion.

- [x] Kernel-check exclusion through 15 additions, strengthening the formal
  interval to `[16,17]`. The smaller certificate has 475 nodes and 7544 contextual
  occurrences; 403 proof fragments compose via `checkExclusionWith_split`.

Balanced tree lookup, direct data reification, Boolean list checks and sequential
context-specific proof composition remove the observed data/stack/memory blockers
for this smaller case. Monolithic checks still fail at the 2 GB limit. Explicit
primitive recursion did not solve that failure and was not retained.

- [x] Prove reachability under context enlargement and soundness of local checks
  on shared supersets, including child inclusion, endpoint, budget and coverage.
- [x] Complete exact context-union compression of the full saved DAG. Refute the
  naive unchanged-edge union hypothesis: two groups need seven additional edges,
  discharged by six additional gap contexts.
- [x] Kernel-check the first 2,496 contexts and prove exclusion for every
  gap-labelled context in the checked prefix, without assuming the remainder.

- [x] Prove exact list/bit-set membership and sound bit-set context checking,
  including independently checked parent and child encodings.
- [x] Kernel-check all 29,865 contexts, excluding every chain through 16 additions.
- [x] Prove `length12509_eq_seventeen` and combine with the general Hansen bound
  in `scholz12509`. Audit the entire transitive proof dependency set.

The 4 October list-based attempts timed out at 1500/1800 seconds. The 5 October
bit-set representation removes repeated list inclusion and edge-membership work;
its full accepted certificate closes this milestone. The original checked prefix
is retained. See `results/2026-10-05-scholz12509-lean.md` for resource evidence.

Do not repeat the 12509 search, add another exclusion format, or rebuild the
completed checkpoint without a concrete reason. The formal source optimum is 17;
the formal Mersenne upper bound is 12525. A minimum Mersenne length is not proved.
Star optimum 18 remains a literature claim and is unnecessary for this result.

## Milestone 3 — extension beyond Hansen: SPECIFIC FAMILY PROVED

The original 28 October residue draft remains in
[the archive](research-drafts/2026-10-28/README.md). Its completed replacement
is `Clift109Residues.lean`: both halving steps belong to an explicit 27-value
domain, with exact exceptional-residue fingerprints for every budget-108
labelling. The finite kernel check now uses a duplicate-free list and separate
Fin cases to remove the previous reduction bottleneck.

- [x] Prove full-interval residue parity, both 51-pair plus seven-exception
  factorizations, and the finite step restriction; apply to budget-108 labels.
- [x] Prove box packing and joint halving-step pruning: offset ≤45,
  u+d1 ≤93, u≠d1 and min(u,d1)≤29 for every budget-108 labelling.
  This leaves 646 necessary ordered pairs before common-divisor pruning;
  this is not a feasibility count. See [3 November result](results/2026-11-03-packing-lean.md).
- [x] Use the paired shape of the seven exceptions to prove that gcd(u,d1)
  divides 54 or 55. Apply it to every budget-108 labelling and kernel-check
  the resulting 606-pair necessary domain (40 fewer pairs).
  See [4 November result](results/2026-11-04-common-divisor-lean.md).
- [x] Prove that each seven-weight exception has the shape of three pairs at
  the opposite halving step plus one singleton; transport both resulting
  finite residue tests to every budget-108 labelling. Two independent exact
  evaluations retain 344 of the 606 pairs. See
  [5 November result](results/2026-11-05-sparse-residues.md).
- [x] Kernel-check the sparse refinement: prove the parity-mask translation
  and complete top-bit recognition of one and two edges, then kernel-check
  131 failing directions covering 262 ordered pairs. Prove the remaining
  domain has 344 pairs and transport membership to every original budget-108
  labelling. This is a necessary domain, not a feasibility count or a full
  positive-predicate equivalence theorem. See
  [6 November result](results/2026-11-06-sparse-domain-lean.md).
- [x] Prove exact full-interval placement of three opposite-step pairs and
  one singleton, including finite position bounds and the same singleton in
  both directions. Two independent complete evaluations of this necessary
  test retain 278 of the 344 pairs: 52 fail a direction, and 14 more have
  disjoint singleton domains. At this checkpoint the 278 count was
  computational; (2,3) still survives. See
  [9 November result](results/2026-11-09-placed-pairs.md).
- [x] Kernel-check the placed-pair finite reduction through an alternating
  signed residue invariant. All 34 empty directional domains and seven
  unordered shared-singleton incompatibilities are checked, removing 66
  ordered pairs. The 278 cardinality and transport to every original
  budget-108 labelling are Lean theorems; (2,3) still survives. No sufficient
  placement equivalence or feasibility follows. See
  [10 November result](results/2026-11-10-alternating-domain.md).
- [x] Independently count common dissociated boxes passing both odd-run
  bounds: 246 of the 278 ordered pairs remain computationally, with the same
  pair domain when the box is pinned at 108. The 32 removals are not yet Lean
  theorems. Kernel-check an explicit (2,3) tuple whose SAME common box and
  actual source/sink exceptions admit both relaxed partitions and both odd-run
  bounds, but whose prescribed nineteen-weight halves fail. Thus matching the
  box and even the actual exceptions still does not settle compatibility. See
  [13 November result](results/2026-11-13-common-box.md).
- [x] Compute all interval outputs for the relaxed (2,3) dimension set across
  all 24 remaining role orders and 44 translations (none).
  See [19 November counts](results/2026-11-19-gap-slice.json).
- [x] Prove in Lean that on the actual interval after box, rectangle and pair
  removal, the singleton lies in the unique odd run with even counts on
  either side. See `interval_sink_singleton_runs`.
- [x] Extend the relaxed witness dimension-set scan to all 720 role orders and
  44 translations. No interval tuple survives for this set. The run test
  agrees with independent peeling on every tested singleton deletion.
  See [all role counts](results/2026-11-22-gap-all-roles.json).
- [x] Prove a local converse for the singleton rule. From a known tiling,
  move the singleton forward by any even number of steps with all intervening
  odd-index weights present (`singleton_slide_many`).
- [x] Exhaust all boxes and placements for the six ordered step pairs having
  one to eight common boxes after the odd-run tests. None admits a singleton
  deletion with a tiled remainder. This reduces the computational necessary
  domain from 246 to 240; the Lean domain remains 278.
  See [pair counts](results/2026-11-23-sparse-pairs.json).
- [x] Certify an executable singleton-position filter for nonnegative interval
  weights. Equality of backward roots decides equality of run classes.
  `sinkRunPositionChoices_complete` preserves every actual triple of every
  matching box prototype after the fingerprint and parity filters.
- [x] Exhaust the next six ordered pairs (9 through 23 common boxes).
  Five fail singleton deletion. For (8,27), 14 deletions admit unrestricted
  halves, but none realizes the prescribed half under any remaining role
  order. The computational interval domain is now 234 ordered pairs.
  See [pair counts](results/2026-11-25-sparse-pairs.json).
- [x] For the fourteen unrestricted halves on (8,27), kernel-check the
  partitions and exclude the prescribed half for all six remaining role
  orders per row. Subtracting the common p from the seven actual exception
  positions gives seven compulsory half members; none of these halves
  admits such a translate (`sparse827_no_interval`).
- [x] Exhaust both orders of {1,7}, {3,17} and {6,54}. Of 546 position
  triples admitting an unrestricted half, zero admit a common translation
  of the seven exceptions into that half. This leaves 228 computational
  pairs and 278 in Lean. See [pair counts](results/2026-11-27-sparse-pairs.json).
- [x] Certify a point without a ±27 neighbor in each of the other 64
  fingerprint matches on (8,27). `isolated827_no_half` excludes even an
  unrestricted half, and `isolated827_no_interval` transports the obstruction
  across dimension roles. Exact replay matches both Lean tables entry by entry.
- [x] Exhaust the two 47-box pairs. On (3,19) no half admits the seven
  translated exceptions. On (19,3), 92 triples pass that test, but no role
  assignment gives the prescribed half. This leaves 226 computational pairs.
  See [pair counts](results/2026-11-29-sparse-pairs.json).
- [x] Exclude both 49-box pairs computationally. None of the 92 exact halves
  on (6,27) or two on (27,6) admits a translate of all seven exceptions.
  This leaves 224 computational pairs. See [counts](results/2026-11-30-sparse-pairs.json).
- [x] Exclude the four 50- and 59-box ordered pairs computationally. Four
  placements on (11,4) pass translation but fail the prescribed half for all
  roles. This leaves 220 computational pairs and 278 formal candidates.
  See [counts](results/2026-12-01-sparse-pairs.json).
- [x] Exclude the four 73- and 94-box ordered pairs computationally. Only
  (11,5) admits a common translate of the seven exceptions, and all 80
  placements fail the prescribed half. This leaves 216 computational pairs
  and 278 formal candidates. See [counts](results/2026-12-02-sparse-pairs.json).
- [x] Exclude all six 100- and 115-box ordered pairs computationally. Only
  (55,5) passes the seven-weight translation test, and its 56 placements fail
  the prescribed half. This leaves 210 computational pairs and 278 formal
  candidates. See [counts](results/2026-12-03-sparse-pairs.json).
- [x] Exclude the four 134- and 146-box ordered pairs computationally. None
  of their 194 exactly halvable placements admits the seven compulsory weights
  under one translation. This leaves 206 computational and 278 formal pairs.
  See [counts](results/2026-12-04-sparse-pairs.json).
- [x] Close the ordered (8,27) interval branch in Lean. Every actual tuple
  reaches one of 23 projected boxes with its four free roles preserved by a
  permutation. The signed fingerprint covers the 64 isolated rows and the
  14 translated-exception rows. Applying their exclusions gives a necessary
  domain of 277 ordered pairs for every budget-108 labelling
  (`projected_pairs_of_budget`). The computational domain is 206.
- [x] Exclude both 160-box orders computationally. Exact halving fails for
  (5,18). For (18,5), none of the 38 exact halves contains a common translate
  of the seven compulsory weights. This leaves 204 computational candidates.
  See [counts](results/2026-12-06-sparse-pairs.json).
- [x] Exclude (4,29) and (29,4) computationally, with 179 boxes per order.
  On (4,29), 64 placements admit a seven-weight translate but all fail the
  prescribed half. On (29,4), exact halving fails. This leaves 202 computational
  candidates. See [counts](results/2026-12-07-sparse-pairs.json).
- [x] Exclude both two-box orders (8,18) and (18,8) in Lean. The box
  projection preserves the four free roles and is symmetric in the fixed
  steps. For each order separately, all rectangle placements leave a set of
  at least 23 points with no two differing by the sink step. The nineteen pairs
  and three remaining exceptions can cover at most 22 of them.
  `rectangle_pairs_of_budget` gives a necessary domain of 275 ordered pairs.
- [x] Kernel-check the eight smallest empty common-box projections, beginning
  with (6,18). Projection symmetry and interval coverage exclude both orders
  of each pair. This first batch left 259 formal candidates.
- [x] Exclude (9,55) and (55,9) computationally. They have 180 common boxes
  each. None of their 1,526 exact halves contains a common translate of the
  seven exceptions. This leaves 200 computational candidates.
  See [counts](results/2026-12-08-sparse-pairs.json).
- [x] Certify all eight remaining empty projections, including (9,14) and the
  longer step-one runs at (1,5). Both orders of each pair are excluded.
  The full common-box reduction leaves 243 formal candidates.
- [x] Prove an involution preserving all 109 normalized interval weights.
  It exchanges the two halving steps and rectangle roles. Use it to transfer
  the (8,27) proof to (27,8) and the eight-box rectangle exclusions for
  (7,9) and (8,11) to their reverses. `interval_pairs_of_budget` leaves
  238 ordered pairs. `interval_representative` reduces interval classification
  to 119 increasing representatives. Apply caps in the original roles.
- [x] Exclude both (29,56) orders by exact interval classification. Exclude
  both (6,8) orders because all 36 boxes admitting both rectangles require
  the same free dimension for the two roles. The combined
  computational necessary domain has 196 ordered pairs.
  See the [interval counts](results/2026-12-09-sparse-pairs.json) and
  [joint rectangle counts](results/2026-12-09-joint-rectangles.json).
- [ ] Certify the next 16-box case {7,11}. At (11,7), enforce actual rectangle
  containment in the box complement along with residual capacity, then use
  transposition. The 21-box case {6,14} is also open. For {6,8}, certify both
  rectangle roles on the same box and use their distinct dimensions. The next
  exact interval slice has 185 common boxes per order at (3,27) and (27,3).
- [ ] Construct the first unrestricted tiling from run parity alone. Use the
  filtered position list to kernel-check the remaining outer branches, then
  test the prescribed half and signed caps on survivors.
- [x] Kernel-check reconstruction of the prescribed sink half: its first
  moment recovers q from the actual exception positions and A3, with a
  necessary anchor residue modulo 5. Prove that first and second moments
  leave at most TWO anchors for each fixed box-role/exception/half choice,
  and each anchor determines at most one coordinate tuple. Transport exact
  recovery and nineteen bounded distinct anchor candidates to every original
  budget-108 labelling. Independent moment scans and quadratic roots recover
  the actual anchor uniquely in all 216 saved fixtures; this last uniqueness
  count is computational and does not certify fixture completeness. See
  [14 November result](results/2026-11-14-half-reconstruction.md).
- [x] Prove a sound and complete finite interval classifier for fixed box
  roles and actual sink exception positions. Exact halving plus the full
  prescribed nineteen-weight shape retains at most two anchors; every
  original budget-108 labelling is retained. Kernel-check a positive fixture
  and exclude EVERY interval completion of the earlier relaxed common-box
  example at its fixed positions, including different anchors. All 216 saved
  fixtures pass; three independent bounded anchor/q enumerations agree.
  These are local classifications, without outer enumeration completeness,
  cap feasibility or a pair removal. See
  [15 November result](results/2026-11-15-sink-classifier.md).
- [x] Prove complete actual sink-position coverage for arbitrary fixed box
  roles, using staged multiset inclusion and the existing signed fingerprint.
  Prove saturated odd-residue position pruning. Kernel-classify ALL positions
  and anchors for roles (1,2,4,51,23,8,0): exactly four interval tuples.
  Exclude every budget-108 labelling at those roles, including all 64
  orientations, every endpoint-fixed gauge and every natural cap allocation.
  This is a fixed-role exclusion, not a pair removal. Bounded scans of the
  48 saved role inputs recover exactly 216 configurations; their outer
  coverage is not assumed. See
  [16 November result](results/2026-11-16-sink-positions.md).
- [x] Prove complete OUTER box-role coverage: an exact sorted dissociated
  dimension generator, all role permutations and all permitted translations.
  Every original budget-108 labelling reaches this domain, the checked
  278-pair filter, both odd-run bounds, its actual sink positions and the
  prescribed-half classifier. Transport all twelve critical families to the
  covered box, keeping the through-8/top-pinned and missing-8/5,7,15 branches
  separate. Thirteen public theorems are kernel checked and audited.
  Independent prefix/suffix generators and Lean `#eval` count 31,048 dimension
  sets; the count and 263,256 translations remain computational. This proves
  input coverage, without classifying the outer interval/cap outputs. See
  [17 November result](results/2026-11-17-outer-boxes.md).
- [ ] Combine the kernel-checked 277-pair necessary domain, computational
  204-pair interval refinement and actual
  exceptional positions with box dissociation, both odd-run restrictions,
  twelve critical families and 64 orientations to finish interval/cap
  classification. Neither feasibility nor min(u,d1)=1 follows from these
  necessary restrictions. Keep the top-pinned box branch separate from the
  branch missing 8, which visits 5,7,15. See
  [2 November result](results/2026-11-02-residues-lean.md) and the current
  [alternating reduction](results/2026-11-10-alternating-domain.md). The two
  directional halves in the alternating test need not be compatible with a common
  box or the other coordinates. Even a common box and the actual exceptions
  of one coordinate tuple permit unrelated halves: retain the prescribed
  `sourceHalf c` and `sinkHalf c`, alongside critical-path/cap constraints.
  The proved `sinkIntervalAnchors` classifier now checks the full prescribed
  shape and has an exact fixed-input iff with at most two anchors.
  `sinkPositionChoices` now covers ALL actual positions at each fixed box;
  one complete ordered box-role subclass is also cap-excluded. The exact
  `dissociatedDimensions`/`outerPairRolesAt` domain now has proved OUTER input
  coverage. Kernel-check its remaining pruned branches and interval-classifier
  outputs, then apply oriented critical/cap constraints. The 48 saved box-role
  inputs do not certify the outputs on this full domain. Saved exact odd-run
  counts imply 7,749,936 ordered role inputs before interval classification,
  or 984,480 in the top-pinned branch; these counts remain computational.
  Saturated-residue pruning is inactive
  when fewer than seven odd residues occur. The 32 common-box removals remain
  computational if used.

- [x] Recheck and validate Clift's `[1,2,4,8,9,13,16,29]`, including unique
  parent pairs and exclusion of every Hansen marking (also kernel checked).
- [x] Refute the standard all-Mersenne orientation hypothesis for this graph:
  eight possibilities have minimum 32 doublings, exceeding the budget 28.
- [x] Test the stronger one-base repair hypothesis. With Mersenne bases at
  source values 1,2,4,8,16, enumerate every nonnegative label assignment with
  at most 28 doublings. Forward/reverse exact enumeration agrees on one
  solution: base9=8161, base13=8191, labels (5,0,0,1,13,0).
- [x] Independently replay its 35 additions and kernel-check the bound,
  non-Hansen status, restricted orientation minimum and local repair identity.

- [x] Prove the parametric one-gap family for `n=3*2^a+2^b+1`, `1 ≤ b < a`:
  valid source of `a+4` additions, available summands, strict replay order,
  endpoint and exactly `n-1+(a+4)` lifted additions.
- [x] Prove the general repaired-block theorem for a prefix ending at `2^A-1`
  containing `2*(2^B-1)`, with `B≥1` and `B+2≤A`; connect it to the existing
  Hansen allocation under the explicit hypothesis `(B,1) ∈ hansenLabels 1 steps`.
- [x] Prove exclusion of every source marking for `a≥3`; refute the unrestricted
  non-Hansen claim at `(a,b)=(2,1)` by a kernel-checked marking using `8=7+1`.
- [x] Check all 36 parameter pairs `2≤a≤9`, `1≤b<a`: direct replay equals
  separately sorted allocation, no collisions/carries, exact count, all 57,376
  endpoint-fixed markings, independent index replay.
- [x] Kernel-check source-29 exclusion through six additions, prove `ell(29)=7`
  and combine it with the new family theorem to prove the Scholz instance at 29.

`OneGapLift.lean` closes the whole-family construction and classification
obligations proposed on 6 October. Explicit insertion inside a doubling run
establishes strict order and distinctness directly; no new allocation framework
or general odd-part injectivity theorem was needed. The original 29 labelling
uniqueness remains a restricted computational assertion, not a Lean completeness
result. Neither all family sources nor their Mersenne lifts are proved optimal.
The Scholz corollary for other members retains an explicit source-optimality
hypothesis. No novelty claim is made.

- [x] Reconstruct Clift's reduced 109 diagram from the primary PNG and check
  every selected sum and alternative parent. Distinguish its selected `8=4+4`
  graph from the star/Hansen value sequence with `8=7+1`.
- [x] Kernel-check the selected-prefix marking obstruction and minimum 110
  doublings among all 256 standard Mersenne orientations.
- [x] Refute the hypothesis that arbitrary bases at 5 and 7 alone recover the
  108-doubling budget: all 1,624 candidate pairs, 63 viable pairs and 2,304
  labellings have minimum 110. Independent forward/backward and local-pair
  enumerations agree; all eight minimum allocations independently replay.
- [x] Prove in Lean that the repeated uses at 15, 28 and 58 force B5 and B7 to
  be shifted M5 and M7. Prove the prior one-gap base 121 cannot feed M28
  alongside unchanged M23 for any nonnegative shifts.

The complete two-exception minimum is an exact computational result; the
structural rigidity, standard-orientation minimum and specific reuse obstruction
are Lean theorems. The graph's full arbitrary-labelling impossibility remains
Clift's literature claim, not an assumed or locally completed theorem. Two
bounded unrestricted Z3 probes timed out (30s/60s); those are not exclusions.
See `results/2026-10-08-clift109-obstruction.md`.

- [x] Prove the general shifted-Mersenne two-block orientation theorem for
  arbitrary natural shifts, without a carry-free or finite-shift assumption.
- [x] Prove the selected 109 graph requires at least 109 doublings even when
  every base may be shifted independently; check an allocation attaining 109.
- [x] Exhaust all 36 cases freeing 5 and 7 plus any one or two other bases.
  Minimum 109 when 28 is free, otherwise 110; independently replay all minima.
  This neighborhood exclusion remains computational, not kernel-certified.

- [x] Kernel-check the general small-complement and separated-binary-interval
  theorems; use repeated consumers to reduce arbitrary early bases at 5 and 7
  to 323 shifted-Mersenne pairs when the four tail bases remain Mersenne.
- [x] Exhaust the six-early-base family (2,4,5,7,8,15 free): minimum 110
  doublings. Independently replay all minimizing allocations. The finite
  reduction is Lean; enumeration completeness and minimum remain computational.

- [x] Prove the complete Mersenne-complement iff with exact shifts and its
  finite existential domain; prove rigidity when twice the unknown base is
  smaller than the terminal Mersenne block.
- [x] Allow arbitrary intermediate bases while fixing only B58=M58 and M109:
  prove B51=M51*2^k (k<8), B7=M7*2^l (l<44), and exact tail orientations.
  The orientations force k=0 or l=0, leaving at most 51 candidate pairs.
- [x] Prove the complete local domain for B58 when B51=M51: 52 block forms
  plus 57 separated-interval forms, each satisfying the terminal equation.

- [x] Exhaust all 51 fixed-B58 pairs with the other nine bases free. Complete
  compatibility and cost search gives minimum 109 doublings; independently
  replay the attaining allocation. This is a computational minimum, not a
  Lean cost theorem. Repeated-consumer substitution removes the concrete
  forward-domain blocker without a new certificate format or solver.

- [x] With B51=M51, impose the local B58 production equation and 2*B7<M51
  on all 109 terminal forms. Exactly 52 blocks and separated parameters 7,51
  survive (2,333 pairs with B7); independently check all local shift options.
  This is local computational compatibility, not whole-graph feasibility.

- [x] Kernel-check the exact fixed-B51 local iff and apply it to the selected
  graph: 52*44 shifted-block pairs, one separated-7 pair, 44 separated-51
  pairs. Prove this without carry-free or population-count assumptions.
- [x] Exclude the separated-51 form in Lean: forced shifts give cap7+cap51>=110.
  Prove the resulting graph-level necessary domain at total budget 108.

- [x] Remove every remaining restriction: only seed 1 and terminal M109 fixed.
  Binary weight forces distinct path weights; cost 108 forces weights 0..108
  and a critical path. The 64 paths through 8 give a box of subset sums of six
  differences with distinct subset sums. Two independent complete enumerations
  find exactly 216 interval configurations.
- [x] Prove cost 108 infeasible for all 3,456 configuration/role/orientation
  cases with stored negative cycles, independently rechecked; compute exact
  minima by min-cost flow. Minimum 109, attained and replayed (120 additions).
- [x] Recount every earlier 109 family from the enumeration: standard
  orientations, two-exception, 36 neighborhood cases, six early bases,
  shifted Mersennes, all 29 fixed-B58 pairs (4,279,900 base assignments).

- [x] Lean: for every source chain and labelling with seed 1 and `B n = M n`,
  path weights are distinct, cap sum >= n-1, and cap sum n-1 forces weights
  0..n-1 (`CliftLabelling.lean`). Instances at 109 (>= 108) and 29 (>= 28,
  so the 28-doubling repair is optimal for that graph).

**Status.** The selected 109 graph is resolved computationally: no labelling
meets the 108-doubling budget, and 109 is the exact minimum. This supersedes
the fixed-B51/fixed-B58 case analysis; those Lean theorems remain valid and
are consistent with the enumeration. See
`results/2026-10-18-clift109-box-exclusion.md`.

- [x] Lean: a budget-attaining weight has a selected-parent path whose edges
  attain their tail caps and whose skipped earlier vertices have cap zero.
  Apply the general theorem at 109, including zero outgoing shifts from every
  skipped tail (`critical_path_of_budget`); this closes reduction step 4.

- [x] Lean: partition all 109 weights into a 64-weight box and 45-weight
  remainder, normalize the box to six differences and prove distinct subset
  sums, positive pairwise-distinct differences, and translated maximum <=108.
- [x] Lean: twelve signed coordinates classify integer labellings exactly up
  to endpoint-fixed gauges; give an integral section, reconstruct every
  labelling with ten interior potentials, and prove path-weight invariance
  generally and for the selected graph. No matrix saturation is assumed.

- [x] Prove integer path-weight recursion agrees with the natural recursion
  and telescopes arbitrary signed gauges, including negative canonical edges.
- [x] Prove the signed 64+45 coordinate factorisation, absolute/minimum
  normalization of all three remainder components, and equality with the
  experiment's minimum-based coordinate formulas. Derive the exact normalized
  interval equation for every budget-108 labelling.
- [x] Transport outgoing cap bounds to the signed canonical section as integer
  difference constraints, with both endpoint potentials zero.

- [x] Recover all signed preimages of normalization by six Boolean orientation
  choices (64 choices, potentially repeated representatives at zero differences).
  Prove both inverse identities, exact fibre classification and equality of
  oriented path weights. Transport every cap inequality and endpoint potential
  to these explicitly oriented canonical sections.

- [x] Prune the fifteen critical families to twelve: a path cannot bypass both
  8 and 15. If it misses 8 it visits 5, 7 and 15. Prove the path-to-box bridge
  and that a critical path through 8 pins the box maximum at 108.

- [x] Prove soundness, completeness, sufficient fuel and uniqueness for exact
  halving of arbitrary finite integer-weight multisets by a positive shift.
  Factor the normalized 45-weight remainder on both sides into seven exceptions
  plus a translated double of nineteen weights; prove distinctness/disjointness
  under the interval equation and apply both recoveries to budget-108 labellings.
  See `results/2026-10-26-halving-lean.md`. This proves the halving operation,
  not the complete enumeration, its odd-run pruning or the machine bit-mask code.

- [x] Prove the odd-run pruning mathematically: each odd connected component
  of a translated double plus exceptions contains an exception. Apply both
  seven-weight decompositions to the interval minus the box and to every
  budget-108 labelling. Prove the parity restriction as well: the two counts
  are each 1, 3, 5 or 7. See `results/2026-10-27-odd-runs-lean.md`.
  The count uses step-connected components, not the C++ bit-mask routine;
  program equivalence and complete enumeration remain separate obligations.

**Next.** (1) Use the twelve critical families and oriented constraints to
classify intervals. Split on visiting 8: in that branch the box offset is
108 minus the sum of differences; the other branch visits 5, 7 and 15.
This remains a necessary classification, not twelve feasible cases.
See `results/2026-10-25-critical-pruning-lean.md`.
The earlier fifteen-family and oriented theorems remain valid.
The inverse section is proved;
identification with the Python experiment's particular gauge is not asserted.
The normalized weight equation alone does not establish cap feasibility.
Do not repeat orientation reconstruction or remainder normalization.
See `results/2026-10-24-critical-families-lean.md`.
(2) Find a classification of the interval configurations small
enough for the kernel. The common-box and rectangle exclusions now
leave 238 necessary ordered pairs in Lean, covering 119 increasing interval
representatives. The separate exact computations leave 196 ordered pairs.
The prescribed sink half now has at most two
moment-compatible anchors per fixed box-role/exception/half choice; q and
all three offsets are reconstructed exactly. Carry this into a sound finite
interval classifier, retaining the full nineteen-weight shape and cap checks.
Formal coverage of the 196-pair domain and completeness of the 216 saved
fixtures remain open.
With the box pinned at the top, the earlier search
still has 466,380 E-candidates; the 12509 exclusion needed 263 s for 29,865
contexts, so a direct replay is unrealistic. A short argument that
min(u,d1)=1 would be a natural next lemma, but remains unproved. Both exact
halving reductions and the at-most-seven-odd-runs pruning now have Lean proofs,
including parity of the odd-run counts. Use these together with the critical
families to obtain a stronger interval restriction before attempting the
remaining enumeration. Do not rerun halving correctness, odd-run counting or
simply replay the large candidate space.
(3) Apply the box/halving method
to other non-Hansen parent graphs. Do not repeat the completed enumeration
or raise unrestricted solver timeouts.

- [x] Chain 9 of Clift's 16 optimal chains for 5,784,689 is the
  run-generalised graph G(5,9,3) (runs re-inserted into the 109 graph; every
  run vertex lies on the critical path, 12 critical-path families). In loss
  coordinates the n losses are nine translated subset-sum components; a
  complete bottom-up enumeration (smallest uncovered loss = minimal element of
  a new atom, lazy classes, halving candidates, cap difference constraints for
  all 12 families) finds **no labelling of cost n-1**: 20,932,915 nodes, no
  survivor. Validated against random saturated labellings (including chain 9
  itself), an independent Python reference enumeration, the 109 box
  enumeration, generic cost-(n-1) leaf checks and a positive control; see
  `results/2026-10-19-clift5784689-chain9.md` for the independent program.

**Done (19 October): the other 15 optimal chains.** All 16 optimal
chains are run-generalised graphs G(a,s,b,c) with s doublings from 2 to 4 and
three chord variants (vX: 16=2*8, vY: 2*Fb, vZ: 2*Gc). Chains 1-8 are
G(4,10,0,4) and chains 9-16 are G(5,1,9,3), with variant = binary(k-1) and
binary(k-9). The 18 October description of chains 1-8 as "transposes" was
wrong: the reversed path counts of chain 9 have only 25 distinct values.

- [x] Chains 13, 14, 15, 16: no cost-(n-1) labelling, by both the loss search
  and the independent detour search
  (`results/2026-10-19-clift5784689-chains.md`).
- [x] Chains 1-8 and 10-12: no cost-(n-1) labelling, by both searches. Chains
  1-8 needed the halving test for every class (`halve=all`; |E_V| = 1,137);
  without it the chain-8 loss search passed 71M nodes and was still growing.
  Evidence `results/2026-10-19-clift5784689-chains1-12.json`.
- [ ] Next: formalise the nine-component loss decomposition and the halving
  test in Lean, so that the per-chain exclusions rest on proved reductions
  rather than on validated code.

### 24 October: critical-path reduction in Lean

- [x] Prove that the doubling-parent caps at 1, 2 and 4 are positive from box
  dissociation, hence every budget-attaining critical path visits all three.
- [x] Prove sound erasure of paths to finite tail sequences; kernel-check the
  fifteen surviving families. Combine their saturation with oriented cap
  inequalities and exact zero equalities on every skipped tail.
- [ ] Reduce the remaining normalized interval configurations using these
  fifteen necessary families and the 64 orientations, then kernel-check exclusion.
  The families are a necessary superset, not fifteen feasible cases. The full
  109 exclusion/minimum remains computational. No completed search needs rerunning.

The requested weekly human-authored literature handoff was not found in the
repository on 24 October. The primary graph source was rechecked unchanged;
this does not establish the state of broader current literature or novelty.

## Retained constraints and failed shortcuts

- Sequential whole-anchor blocks fail when shifted values interleave with
  later source bases. The completed lift allocates first, then sorts by value.
- Non-star chosen parent indices do not imply non-star values: in
  `[1,2,3,5,6]`, both `6=3+3` and `6=5+1` are possible.
- Exclusion truth cannot be cached by DAG node alone across different prefixes.
  The new theorem permits reuse only on explicitly checked supersets. Naive union
  with unchanged edges fails: `5120 + 6144 = 11264` is one missing cross-context sum.
- A proved scratch residue envelope pruned none of the 1,345,873 occurrences for
  moduli `2,4,...,16384`; that unsuccessful approach was not added to the library.
- Finite construction tests are not optimality searches. A witness bound and
  source optimality are separate obligations. Neither unsuccessful search nor
  timeout proves exclusion.
- For the source ending at 29, retaining standard Mersenne bases/orientations
  cannot meet the 28-doubling budget. One exceptional base at 9 repairs it;
  uniqueness is only within the explicitly searched fixed-spine family.
- A non-Hansen selected parent graph need not give a non-Hansen value sequence:
  Clift's 109 diagram selects `8=4+4`, while `8=7+1` makes its sequence star.
- The local one-gap repair can fail at a later reuse: base 121 at vertex 5
  cannot combine with shifted M23 to form M28. Keeping both detour bases free
  still requires at least 110 doublings in the checked 109 family.
- The proposed parametric sources are not all non-Hansen: `(2,1)` has the
  alternative `8=7+1`. The classification theorem requires `a≥3`.

## Publication follow-up — 3 October 2026

- [x] Package v0.1.0 with licence, source/AI attribution, citation metadata,
  Zenodo metadata, release notes and CI using the existing verification command.
- [ ] Connect the public GitHub repository in the author's Zenodo account,
  publish the archive, verify its DOI and add it to the citation metadata.
- [ ] If proceeding with Palomar, prepare the independent statement and
  Comparator/metadata interface and resolve module-header compatibility;
  rebuild and compare before submitting an immutable commit. Not yet submitted.
- [ ] Develop a preprint with a collaborator contributing mathematical or
  formalisation work. A software release is not journal peer review.

Publication work is separate from the completed mathematical milestones and
does not establish novelty priority.
