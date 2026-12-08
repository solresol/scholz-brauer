import ScholzBrauer.Clift109IntervalTranspose
import ScholzBrauer.Clift109Rectangle

namespace ScholzBrauer.Clift109

/-- The two projected directions with eight common boxes apiece. -/
def eightBoxDirections : List (ℕ × ℕ) := [(7,9), (8,11)]

private def rows79 : List (List ℕ × ℕ) :=
  [([1,14,18,37],4), ([1,14,18,37],18), ([8,11,14,36],0), ([8,11,14,36],23),
   ([10,14,18,43],1), ([10,14,18,43],2), ([10,14,18,43],5), ([10,14,18,43],6)]

private def rows811 : List (List ℕ × ℕ) :=
  [([1,5,22,43],0), ([1,5,22,43],1), ([1,5,22,43],17), ([1,5,22,43],18),
   ([1,16,22,43],0), ([1,16,22,43],1), ([1,16,22,43],6), ([1,16,22,43],7)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem eight_box_rectangles_checked (p : ℕ × ℕ) (hp : p ∈ eightBoxDirections) :
    allRectanglesObstruct p.1 p.2 (projectedBoxes p.1 p.2) = true := by
  simp only [eightBoxDirections, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl
  · change allRectanglesObstruct 7 9 (projectedBoxes 7 9) = true
    rw [show projectedBoxes 7 9 = rows79 by as_aux_lemma => decide +kernel]
    as_aux_lemma => decide +kernel
  · change allRectanglesObstruct 8 11 (projectedBoxes 8 11) = true
    rw [show projectedBoxes 8 11 = rows811 by as_aux_lemma => decide +kernel]
    as_aux_lemma => decide +kernel

/-- An actual interval survives the rectangle test on its sink side and on
the sink side of its transpose, which uses the original source step. -/
theorem interval_avoids_eight_box_directions (c : GaugeCoordinates) {u d : ℕ}
    (hu : c.u = u) (hd : c.d1 = d) (hv : 0 ≤ c.v) (hw : 0 ≤ c.w)
    (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    (u,d) ∉ eightBoxDirections ∧ (d,u) ∉ eightBoxDirections := by
  have hf := interval_rectangles_survive c hu hd hv hw hd2 hd3 ht hi
  have hr := interval_rectangles_survive (transposeInterval c) hd hu hd2 hw hv hd3 ht
    ((coordinateWeights_transpose c).trans hi)
  exact ⟨fun h => Bool.noConfusion ((eight_box_rectangles_checked _ h).symm.trans hf),
    fun h => Bool.noConfusion ((eight_box_rectangles_checked _ h).symm.trans hr)⟩

theorem sparse278_interval_excluded (c : GaugeCoordinates) (hu : c.u = 27) (hd : c.d1 = 8)
    (hv : 0 ≤ c.v) (hw : 0 ≤ c.w) (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t) :
    coordinateWeights c ≠ (Multiset.range 109).map Int.ofNat := fun hi =>
  sparse827_interval_excluded (transposeInterval c) hd hu hd2 hw hv hd3 ht
    ((coordinateWeights_transpose c).trans hi)

end ScholzBrauer.Clift109
