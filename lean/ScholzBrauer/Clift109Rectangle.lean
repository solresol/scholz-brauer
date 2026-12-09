import ScholzBrauer.Clift109Exclude827

namespace ScholzBrauer.Clift109

/-- Support of the translated six-dimensional box together with the four
weights at the actual rectangle start. -/
def boxRectangleMask (u d : ℕ) (row : List ℕ × ℕ) (v r : ℕ) : ℕ :=
  (subsetMask (row.1 ++ [u,d]) <<< row.2) ||| (subsetMask [v,u] <<< r)

/-- A rectangle fits precisely when its largest point is in the interval and
its four positions avoid the translated box. -/
def rectangleFits (u d : ℕ) (row : List ℕ × ℕ) (v r : ℕ) : Bool :=
  r + u + v < 109 &&
    (subsetMask (row.1 ++ [u,d]) <<< row.2) &&& (subsetMask [v,u] <<< r) == 0

/-- The actual rectangle lies in the interval and avoids the box by nodup.
Removing both leaves nineteen pairs and three exceptions. -/
theorem interval_rectangle_fit_capacity (c : GaugeCoordinates) {u d : ℕ}
    (hu : c.u = u) (hd : c.d1 = d) (row : List ℕ × ℕ)
    (hp : [c.d3,c.d2,c.w,c.v].Perm (row.1.map Int.ofNat)) (ht : c.t = (row.2 : ℤ))
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ v ∈ row.1, ∃ r ∈ List.range 109, c.v = (v : ℤ) ∧ c.A1+c.p = (r : ℤ) ∧
      rectangleFits u d row v r = true ∧ obstructs (boxRectangleMask u d row v r) d 22 = false := by
  obtain ⟨v, hv, hvc⟩ := List.mem_map.mp (hp.mem_iff.mp (show c.v ∈ [c.d3,c.d2,c.w,c.v] by simp))
  let rect := sinkRectangle c (c.A1+c.p)
  let e := sinkPair c (c.A2+c.p) + {c.A3+c.p}
  have hpart : (coordinateBox c + rect) + (zbranch (sinkHalf c) d + e) =
      (Multiset.range 109).map Int.ofNat := by
    rw [← hi, coordinateWeights, remainder_sink_factor, sinkExceptions_eq_placed, hd]
    unfold rect e sinkRectangle sinkPair placedSinkExceptions
    ac_rfl
  have hr : c.A1+c.p ∈ (Multiset.range 109).map Int.ofNat := by
    rw [← hpart]
    apply Multiset.mem_add.mpr ∘ Or.inl ∘ Multiset.mem_add.mpr ∘ Or.inr
    simp [rect, sinkRectangle, zbranch, zshift]
  obtain ⟨r, hr, hrc⟩ := Multiset.mem_map.mp hr
  refine ⟨v, hv, r, List.mem_range.mpr (Multiset.mem_range.mp hr), hvc.symm, hrc.symm, ?_⟩
  have hbox : coordinateBox c = zshift (zSS ((row.1 ++ [u,d]).map Int.ofNat)) row.2 := by
    rw [coordinateBox, zSS_perm (projected_full_roles c row.1 hp hu hd), ht, List.map_append]
    rfl
  have hrect : rect = zshift (zSS ([v,u].map Int.ofNat)) r := by
    simp only [rect, sinkRectangle, ← hrc, hu, ← hvc, List.map_cons, List.map_nil, zSS]
    rw [← zbranch_shift, ← zbranch_shift]
    simp [zshift]
  constructor
  · have hnd := (Multiset.nodup_range 109).map Int.ofNat_injective
    rw [← hpart] at hnd
    have hdis := (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).1).2.2
    have hmax : ((r + u + v : ℕ) : ℤ) ∈ rect := by
      simp [rect, sinkRectangle, zbranch, zshift, hu, ← hvc, ← hrc]
    have hin : ((r + u + v : ℕ) : ℤ) ∈ (Multiset.range 109).map Int.ofNat := by
      rw [← hpart]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr hmax)))
    obtain ⟨j,hj,he⟩ := Multiset.mem_map.mp hin
    have hlt : r + u + v < 109 := Int.ofNat_inj.mp he ▸ Multiset.mem_range.mp hj
    simp only [rectangleFits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨hlt, Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨hb,hr'⟩ := h
    apply Multiset.disjoint_left.mp hdis (hbox ▸ (translatedMask_bit _ _ _).mp hb)
    exact hrect ▸ (translatedMask_bit _ _ _).mp hr'
  · apply obstruction_impossible _ _ _ (coordinateBox c + rect) (sinkHalf c) e _ _ hpart
    · intro i hi'
      rw [boxRectangleMask, Nat.testBit_or, Bool.or_eq_true]
      rcases Multiset.mem_add.mp hi' with h | h
      · exact .inl ((translatedMask_bit _ _ _).mpr (hbox ▸ h))
      · exact .inr ((translatedMask_bit _ _ _).mpr (hrect ▸ h))
    · simp [e, card_sinkHalf, sinkPair, zbranch, zshift]

/-- After the four rectangle weights are accounted for, the remaining
weights consist of nineteen translated pairs, one exceptional pair and a
singleton. Hence at most 22 can be independent at the sink step. -/
theorem interval_rectangle_capacity (c : GaugeCoordinates) {u d : ℕ}
    (hu : c.u = u) (hd : c.d1 = d) (row : List ℕ × ℕ)
    (hp : [c.d3,c.d2,c.w,c.v].Perm (row.1.map Int.ofNat)) (ht : c.t = (row.2 : ℤ))
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ v ∈ row.1, ∃ r ∈ List.range 109, c.v = (v : ℤ) ∧ c.A1+c.p = (r : ℤ) ∧
      obstructs (boxRectangleMask u d row v r) d 22 = false := by
  obtain ⟨v,hv,r,hr,hv',hr',_,hc⟩ := interval_rectangle_fit_capacity c hu hd row hp ht hi
  exact ⟨v,hv,r,hr,hv',hr',hc⟩

/-- Swapping the two fixed steps preserves the sorted boxes and both
independent-set tests. Rectangle tests still depend on the ordered steps. -/
theorem projectedBoxes_swap (u d : ℕ) : projectedBoxes u d = projectedBoxes d u := by
  have swap : [u,d].Perm [d,u] := List.Perm.swap ..
  have masks {xs ys : List ℕ} (h : xs.Perm ys) : subsetMask xs = subsetMask ys := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [subsetMask_bit, subsetMask_bit, CliftLabelling.subsetSums_perm h]
  unfold projectedBoxes packingBoxes projectedDimensions
  rw [Nat.add_comm u d, masks swap]
  apply List.filter_congr
  rintro ⟨ds,t⟩ _
  dsimp only
  rw [masks (swap.append_left ds), Bool.or_comm]

def rows818 : List (List ℕ × ℕ) := [([2,5,32,41],0), ([2,5,32,41],2)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem projected818_checked : projectedBoxes 8 18 = rows818 ∧ projectedBoxes 18 8 = rows818 := by
  rw [projectedBoxes_swap 18 8, and_self]
  decide +kernel

def allRectanglesObstruct (u d : ℕ) (rows : List (List ℕ × ℕ)) : Bool :=
  rows.all fun row => row.1.all fun v => (List.range 109).all fun r =>
    obstructs (boxRectangleMask u d row v r) d 22

private theorem rectangles818_checked :
    allRectanglesObstruct 8 18 rows818 = true ∧ allRectanglesObstruct 18 8 rows818 = true := by decide +kernel

theorem interval_rectangles_survive (c : GaugeCoordinates) {u d : ℕ}
    (hu : c.u = u) (hd : c.d1 = d) (hv : 0 ≤ c.v) (hw : 0 ≤ c.w)
    (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    allRectanglesObstruct u d (projectedBoxes u d) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨row, hrow, hp, ht'⟩ := projectedBoxes_coverage c hu hd hv hw hd2 hd3 ht hi
  obtain ⟨v,hv',r,hr,_,_,hok⟩ := interval_rectangle_capacity c hu hd row hp ht' hi
  simp only [allRectanglesObstruct, List.all_eq_true] at h
  exact Bool.noConfusion ((h row hrow v hv' r hr).symm.trans hok)

/-- Both orders project onto the same two boxes, but each has its own
rectangle and sink steps. Each of the four possible rectangle dimensions
and all starts in the interval fail the residual capacity bound. -/
theorem sparse818_interval_excluded (c : GaugeCoordinates) {u d : ℕ}
    (hsteps : (u,d) = (8,18) ∨ (u,d) = (18,8)) (hu : c.u = u) (hd : c.d1 = d)
    (hv : 0 ≤ c.v) (hw : 0 ≤ c.w) (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t) :
    coordinateWeights c ≠ (Multiset.range 109).map Int.ofNat := by
  intro hi
  have h := interval_rectangles_survive c hu hd hv hw hd2 hd3 ht hi
  rcases hsteps with hsteps|hsteps <;> cases hsteps
  · rw [projected818_checked.1, rectangles818_checked.1] at h
    contradiction
  · rw [projected818_checked.2, rectangles818_checked.2] at h
    contradiction

def rectangleStepPairs := (projectedStepPairs.erase (8,18)).erase (18,8)

theorem card_rectangleStepPairs : rectangleStepPairs.card = 275 := by
  rw [rectangleStepPairs, Finset.card_erase_of_mem (by decide +kernel),
    Finset.card_erase_of_mem (by decide +kernel), card_projectedStepPairs]

theorem rectangle_pairs_of_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1 + s.2) + B s.2 * 2 ^ b (s.1 + s.2) = B (s.1 + s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1 + s.2) ≤ cap s.1 ∧ b (s.1 + s.2) ≤ cap s.2)
    (h109 : B 109 = 2 ^ 109 - 1)
    (hbudget : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    let c := minimumCoordinates (fun i => a i) (fun i => b i)
    (c.u,c.d1) ∈ rectangleStepPairs := by
  intro c
  have he (u d : ℕ) (hs : (u,d) = (8,18) ∨ (u,d) = (18,8)) :
      (c.u,c.d1) ≠ ((u : ℤ),(d : ℤ)) := by
    intro h
    obtain ⟨hu,hd⟩ := Prod.mk.inj h
    apply sparse818_interval_excluded c hs hu hd (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) _ (normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hbudget)
    dsimp [c, minimumCoordinates]
    positivity
  exact Finset.mem_erase.mpr ⟨he 18 8 (.inr rfl), Finset.mem_erase.mpr ⟨he 8 18 (.inl rfl),
    projected_pairs_of_budget B a b cap h1 hsteps hcap h109 hbudget⟩⟩

end ScholzBrauer.Clift109
