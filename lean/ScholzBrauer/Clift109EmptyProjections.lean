import ScholzBrauer.Clift109Rectangle

namespace ScholzBrauer.Clift109

/-- One representative of each checked pair of steps, in increasing order
of the number of packing boxes. The same projection applies to either order. -/
def emptyProjectionDirections : List (ℕ × ℕ) :=
  [(6,18), (18,27), (18,28), (18,54), (9,27), (3,9), (11,55), (11,27)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem empty_projections_checked (p : ℕ × ℕ) (hp : p ∈ emptyProjectionDirections) :
    projectedBoxes p.1 p.2 = [] := by
  simp only [emptyProjectionDirections, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> as_aux_lemma => decide +kernel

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

theorem card_commonBoxStepPairs : commonBoxStepPairs.card = 259 := by decide +kernel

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

end ScholzBrauer.Clift109
