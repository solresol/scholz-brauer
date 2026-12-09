import ScholzBrauer.Clift109IntervalTranspose
import ScholzBrauer.Clift109Rectangle

namespace ScholzBrauer.Clift109

/-- Check all starts of a rectangle with this assignment of its free dimension. -/
def admitsRectangleWidth (u d : ℕ) (row : List ℕ × ℕ) (v : ℕ) : Bool :=
  (List.range 109).any fun r =>
    rectangleFits u d row v r && !obstructs (boxRectangleMask u d row v r) d 22

private def admitsRectangle (u d : ℕ) (rows : List (List ℕ × ℕ)) : Bool :=
  rows.any fun row => row.1.any (admitsRectangleWidth u d row)

/-- Projection preserves the actual rectangle role and translation. -/
theorem interval_admits_rectangle_width (c : GaugeCoordinates) {u d : ℕ}
    (hu : c.u = u) (hd : c.d1 = d) (row : List ℕ × ℕ)
    (hp : [c.d3,c.d2,c.w,c.v].Perm (row.1.map Int.ofNat)) (ht : c.t = (row.2 : ℤ))
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ v ∈ row.1, c.v = (v : ℤ) ∧ admitsRectangleWidth u d row v = true := by
  obtain ⟨v,hv,r,hr,hv',_,hf,hc⟩ := interval_rectangle_fit_capacity c hu hd row hp ht hi
  exact ⟨v, hv, hv', List.any_eq_true.mpr ⟨r,hr,by simp [hf,hc]⟩⟩

private theorem interval_admits_rectangle (c : GaugeCoordinates) {u d : ℕ}
    (hu : c.u = u) (hd : c.d1 = d) (hv : 0 ≤ c.v) (hw : 0 ≤ c.w)
    (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    admitsRectangle u d (projectedBoxes u d) = true := by
  obtain ⟨row,hrow,hp,ht'⟩ := projectedBoxes_coverage c hu hd hv hw hd2 hd3 ht hi
  obtain ⟨v,hv',_,h⟩ := interval_admits_rectangle_width c hu hd row hp ht' hi
  exact List.any_eq_true.mpr ⟨row,hrow,List.any_eq_true.mpr ⟨v,hv',h⟩⟩

private def translations (ds : List ℕ) (offsets : List ℕ) : List (List ℕ × ℕ) :=
  offsets.map (ds, ·)

private def rows11_7 : List (List ℕ × ℕ) :=
  translations [1,13,29,44] [1,2] ++
  translations [1,14,28,44] [1,2] ++
  translations [1,14,29,45] [0,1] ++
  translations [1,15,30,43] [0,1] ++
  translations [2,14,29,44] [0,1] ++
  translations [13,15,29,30] [1,2] ++
  translations [14,15,16,44] [0,1] ++
  translations [14,15,28,30] [1,2]

private def rows6_14 : List (List ℕ × ℕ) :=
  translations [1,2,24,57] [0,1,2,3,4] ++
  translations [1,2,24,58] [0,1,2,3] ++
  translations [1,2,25,58] [0,1,2] ++
  translations [1,2,25,59] [0,1] ++
  translations [1,2,26,59] [0] ++
  translations [1,3,25,59] [0] ++
  translations [2,3,24,57] [0,1,2] ++
  translations [2,3,24,58] [0,1]

private def rows7_1 : List (List ℕ × ℕ) :=
  translations [11,13,15,37] [4,6,18,20] ++
  translations [11,13,15,41] [0,2,4,6,14,16,18,20] ++
  translations [11,13,15,43] [0,2,4,14,16,18] ++
  translations [13,15,17,41] [0,2,12,14] ++
  translations [13,15,17,43] [0,2,10,12]

private def rows7_18 : List (List ℕ × ℕ) :=
  translations [2,4,8,34] [0,1,2,3,32,33,34,35] ++
  translations [2,4,8,36] [0,1,2,3,30,31,32,33] ++
  translations [2,4,8,38] [0,1,30,31] ++
  translations [2,4,10,36] [0,1,30,31] ++
  translations [2,4,26,36] [4,5,6,7,8,9,10,11] ++
  translations [2,4,28,36] [2,3,4,5,6,7,8,9,10,11] ++
  translations [2,4,28,38] [2,3,4,5,6,7,8,9] ++
  translations [2,4,30,38] [0,1,2,3,4,5,6,7,8,9] ++
  translations [2,4,30,40] [0,1,2,3,4,5,6,7] ++
  translations [2,4,32,40] [0,1,2,3,4,5] ++
  translations [2,4,32,42] [0,1,2,3] ++
  translations [2,4,34,42] [0,1] ++
  translations [2,8,32,36] [0,1,2,3,4,5] ++
  translations [2,8,34,38] [0,1] ++
  translations [2,10,32,36] [0,1,2,3] ++
  translations [4,8,34,36] [0,1]

/-- In the indicated orientation, no common box supports a contained sink
rectangle with enough residual capacity. Transposition covers the reverse. -/
def containedRectangleDirections : List (ℕ × ℕ) := [(11,7), (6,14), (7,1), (7,18)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem contained_rectangles_checked (p : ℕ × ℕ) (hp : p ∈ containedRectangleDirections) :
    admitsRectangle p.1 p.2 (projectedBoxes p.1 p.2) = false := by
  simp only [containedRectangleDirections, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · change admitsRectangle 11 7 (projectedBoxes 11 7) = false
    rw [show projectedBoxes 11 7 = rows11_7 by as_aux_lemma => decide +kernel]
    as_aux_lemma => decide +kernel
  · change admitsRectangle 6 14 (projectedBoxes 6 14) = false
    rw [show projectedBoxes 6 14 = rows6_14 by as_aux_lemma => decide +kernel]
    as_aux_lemma => decide +kernel
  · change admitsRectangle 7 1 (projectedBoxes 7 1) = false
    rw [show projectedBoxes 7 1 = rows7_1 by as_aux_lemma => decide +kernel]
    as_aux_lemma => decide +kernel
  · change admitsRectangle 7 18 (projectedBoxes 7 18) = false
    rw [show projectedBoxes 7 18 = rows7_18 by as_aux_lemma => decide +kernel]
    as_aux_lemma => decide +kernel

theorem interval_avoids_contained_rectangle_directions (c : GaugeCoordinates) {u d : ℕ}
    (hu : c.u = u) (hd : c.d1 = d) (hv : 0 ≤ c.v) (hw : 0 ≤ c.w)
    (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    (u,d) ∉ containedRectangleDirections ∧ (d,u) ∉ containedRectangleDirections := by
  have hf := interval_admits_rectangle c hu hd hv hw hd2 hd3 ht hi
  have hr := interval_admits_rectangle (transposeInterval c) hd hu hd2 hw hv hd3 ht
    ((coordinateWeights_transpose c).trans hi)
  exact ⟨fun h => Bool.noConfusion ((contained_rectangles_checked _ h).symm.trans hf),
    fun h => Bool.noConfusion ((contained_rectangles_checked _ h).symm.trans hr)⟩

end ScholzBrauer.Clift109
