import ScholzBrauer.Clift109RectangleCases
import ScholzBrauer.Clift109RectangleContainment
import ScholzBrauer.Clift109ProjectionBlocks

namespace ScholzBrauer.Clift109

/-- One representative of each checked pair of steps, in increasing order
of the number of packing boxes. The same projection applies to either order. -/
def emptyProjectionDirections : List (ℕ × ℕ) :=
  [(6,18), (18,27), (18,28), (18,54), (9,27), (3,9), (11,55), (11,27)] ++
    largeEmptyProjectionDirections

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem empty_projections_checked (p : ℕ × ℕ) (hp : p ∈ emptyProjectionDirections) :
    projectedBoxes p.1 p.2 = [] := by
  rcases List.mem_append.mp hp with hp|hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> as_aux_lemma => decide +kernel
  · exact large_empty_projections_checked p hp

/-- The projection of an actual interval contains its sorted free dimensions
and translation, for both orders of the fixed steps. -/
theorem interval_nonempty_projections (c : GaugeCoordinates) {u d : ℕ}
    (hu : c.u = u) (hd : c.d1 = d) (hv : 0 ≤ c.v) (hw : 0 ≤ c.w)
    (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    (u,d) ∉ emptyProjectionDirections ∧ (d,u) ∉ emptyProjectionDirections := by
  obtain ⟨row, hrow, _, _⟩ := projectedBoxes_coverage c hu hd hv hw hd2 hd3 ht hi
  have ne : projectedBoxes u d ≠ [] := List.ne_nil_of_mem hrow
  refine ⟨fun h => ne (empty_projections_checked (u,d) h), fun h => ne ?_⟩
  exact (projectedBoxes_swap u d).trans (empty_projections_checked (d,u) h)

/-- The remaining ordered pairs after excluding the certified empty
projections from the rectangle domain. -/
def commonBoxStepPairs : Finset (ℤ × ℤ) :=
  rectangleStepPairs.filter fun p =>
    (p.1.toNat,p.2.toNat) ∉ emptyProjectionDirections ∧
    (p.2.toNat,p.1.toNat) ∉ emptyProjectionDirections

theorem card_commonBoxStepPairs : commonBoxStepPairs.card = 243 := by decide +kernel

theorem common_box_pairs_of_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1 + s.2) + B s.2 * 2 ^ b (s.1 + s.2) = B (s.1 + s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1 + s.2) ≤ cap s.1 ∧ b (s.1 + s.2) ≤ cap s.2)
    (h109 : B 109 = 2 ^ 109 - 1)
    (hbudget : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    let c := minimumCoordinates (fun i => a i) (fun i => b i)
    (c.u,c.d1) ∈ commonBoxStepPairs := by
  intro c
  refine Finset.mem_filter.mpr ⟨rectangle_pairs_of_budget B a b cap h1 hsteps hcap h109 hbudget, ?_⟩
  apply interval_nonempty_projections c
    (Int.toNat_of_nonneg (abs_nonneg _)).symm (Int.toNat_of_nonneg (abs_nonneg _)).symm
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) _
    (normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hbudget)
  dsimp [c, minimumCoordinates]
  positivity

/-- The interval exclusions after transferring the (8,27) result and the two
eight-box rectangle checks under transposition. -/
def intervalStepPairs : Finset (ℤ × ℤ) :=
  (commonBoxStepPairs.erase (27,8)).filter fun p =>
    (p.1.toNat,p.2.toNat) ∉ eightBoxDirections ∧ (p.2.toNat,p.1.toNat) ∉ eightBoxDirections

theorem card_intervalStepPairs : intervalStepPairs.card = 238 := by decide +kernel

theorem interval_pairs_of_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1 + s.2) + B s.2 * 2 ^ b (s.1 + s.2) = B (s.1 + s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1 + s.2) ≤ cap s.1 ∧ b (s.1 + s.2) ≤ cap s.2)
    (h109 : B 109 = 2 ^ 109 - 1)
    (hbudget : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    let c := minimumCoordinates (fun i => a i) (fun i => b i)
    (c.u,c.d1) ∈ intervalStepPairs := by
  intro c
  have ht : 0 ≤ c.t := by dsimp [c, minimumCoordinates]; positivity
  have hi := normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hbudget
  refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,
    common_box_pairs_of_budget B a b cap h1 hsteps hcap h109 hbudget⟩, ?_⟩
  · intro he
    obtain ⟨hu, hd⟩ := Prod.mk.inj he
    exact sparse278_interval_excluded c hu hd (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) ht hi
  · exact interval_avoids_eight_box_directions c
      (Int.toNat_of_nonneg (abs_nonneg _)).symm (Int.toNat_of_nonneg (abs_nonneg _)).symm
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) ht hi

/-- Increasing representatives for interval classification. The original
cap constraints still have to be imposed in their graph roles. -/
def intervalStepRepresentatives :=
  intervalStepPairs.image (fun p => (min p.1 p.2, max p.1 p.2))

theorem card_intervalStepRepresentatives : intervalStepRepresentatives.card = 119 := by
  decide +kernel

theorem interval_representatives_increasing :
    ∀ p ∈ intervalStepRepresentatives, p.1 < p.2 := by decide +kernel

private theorem representative_in_image (c : GaugeCoordinates) {pairs : Finset (ℤ × ℤ)}
    (hp : (c.u,c.d1) ∈ pairs) :
    ∃ b ∈ [c, transposeInterval c], (b.u,b.d1) ∈ pairs.image (fun p => (min p.1 p.2, max p.1 p.2)) ∧
      coordinateWeights b = coordinateWeights c := by
  have hm := Finset.mem_image_of_mem (fun p : ℤ × ℤ => (min p.1 p.2, max p.1 p.2)) hp
  rcases le_total c.u c.d1 with h|h
  · exact ⟨c, by simp, by simpa only [min_eq_left h, max_eq_right h] using hm, rfl⟩
  · exact ⟨transposeInterval c, by simp, by simpa only [min_eq_right h, max_eq_left h] using hm,
      coordinateWeights_transpose c⟩

theorem interval_representative (c : GaugeCoordinates) (hp : (c.u,c.d1) ∈ intervalStepPairs) :
    ∃ b ∈ [c, transposeInterval c], (b.u,b.d1) ∈ intervalStepRepresentatives ∧
      coordinateWeights b = coordinateWeights c := representative_in_image c hp

/-- Necessary ordered steps after testing that a contained rectangle leaves
room for the prescribed nineteen pairs. -/
def containedRectangleStepPairs : Finset (ℤ × ℤ) :=
  intervalStepPairs.filter fun p =>
    (p.1.toNat,p.2.toNat) ∉ containedRectangleDirections ∧
    (p.2.toNat,p.1.toNat) ∉ containedRectangleDirections

theorem card_containedRectangleStepPairs : containedRectangleStepPairs.card = 230 := by decide +kernel

theorem contained_rectangle_pairs_of_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1 + s.2) + B s.2 * 2 ^ b (s.1 + s.2) = B (s.1 + s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1 + s.2) ≤ cap s.1 ∧ b (s.1 + s.2) ≤ cap s.2)
    (h109 : B 109 = 2 ^ 109 - 1)
    (hbudget : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    let c := minimumCoordinates (fun i => a i) (fun i => b i)
    (c.u,c.d1) ∈ containedRectangleStepPairs := by
  intro c
  refine Finset.mem_filter.mpr ⟨interval_pairs_of_budget B a b cap h1 hsteps hcap h109 hbudget, ?_⟩
  apply interval_avoids_contained_rectangle_directions c
    (Int.toNat_of_nonneg (abs_nonneg _)).symm (Int.toNat_of_nonneg (abs_nonneg _)).symm
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) _
    (normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hbudget)
  dsimp [c, minimumCoordinates]
  positivity

def containedRectangleRepresentatives :=
  containedRectangleStepPairs.image (fun p => (min p.1 p.2, max p.1 p.2))

theorem card_containedRectangleRepresentatives : containedRectangleRepresentatives.card = 115 := by
  decide +kernel

theorem contained_rectangle_representative (c : GaugeCoordinates) (hp : (c.u,c.d1) ∈ containedRectangleStepPairs) :
    ∃ b ∈ [c, transposeInterval c], (b.u,b.d1) ∈ containedRectangleRepresentatives ∧
      coordinateWeights b = coordinateWeights c := representative_in_image c hp

end ScholzBrauer.Clift109
