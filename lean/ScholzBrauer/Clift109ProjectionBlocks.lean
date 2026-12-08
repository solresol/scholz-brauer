import ScholzBrauer.Clift109Projected827
/-! Check empty projections in blocks of sorted dimension lists. A block includes
every translation of each list. The final check covers the entire remaining suffix. -/

set_option Elab.async false
namespace ScholzBrauer.Clift109

private def allOffsetsObstruct (u d : ℕ) (ds : List ℕ) : Bool :=
  let m := subsetMask (ds ++ [u,d])
  (List.range (109 - (u+d) - ds.sum)).all fun t =>
    let box := m <<< t
    obstructs box d 26 || obstructs box u 26

private theorem projectedBoxes_empty_of_all {u d : ℕ}
    (h : (projectedDimensions u d).all (allOffsetsObstruct u d) = true) :
    projectedBoxes u d = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro row hr
  obtain ⟨hpack, hok⟩ := List.mem_filter.mp hr
  obtain ⟨ds, hds, hrow⟩ := List.mem_flatMap.mp hpack
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hrow
  have ha := List.all_eq_true.mp h ds hds
  have hb := List.all_eq_true.mp ha t ht
  change (!(obstructs _ d 26 || obstructs _ u 26)) = true at hok
  exact Bool.noConfusion (hb ▸ hok)

private theorem all_next_block {α : Type} {xs : List α} {p : α → Bool} {i : ℕ} (k : ℕ)
    (ha : ((xs.drop i).take k).all p = true) (hb : (xs.drop (i + k)).all p = true) :
    (xs.drop i).all p = true := by
  have h := List.take_append_drop k (xs.drop i)
  rw [← h, List.all_append, ha, List.drop_drop]
  simpa [Nat.add_comm] using hb

private theorem projectedBoxes_empty_from_blocks {u d : ℕ}
    (h : ((projectedDimensions u d).drop 0).all (allOffsetsObstruct u d) = true) :
    projectedBoxes u d = [] := projectedBoxes_empty_of_all h


local macro "check_projection" blocks:num : tactic => `(tactic|
  (apply projectedBoxes_empty_from_blocks
   iterate $blocks
     apply all_next_block 96
     · as_aux_lemma => decide +kernel
   as_aux_lemma => decide +kernel))

/-- The eight remaining representatives with no common box in the odd-run
enumeration, ordered by increasing packing-box count. -/
def largeEmptyProjectionDirections : List (ℕ × ℕ) :=
  [(9,14), (14,18), (9,11), (8,14), (2,14), (1,3), (2,6), (1,5)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem large_empty_projections_checked (p : ℕ × ℕ) (hp : p ∈ largeEmptyProjectionDirections) :
    projectedBoxes p.1 p.2 = [] := by
  simp only [largeEmptyProjectionDirections, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · check_projection 5
  · check_projection 5
  · check_projection 6
  · check_projection 8
  · check_projection 13
  · check_projection 13
  · check_projection 17
  · check_projection 34

end ScholzBrauer.Clift109
