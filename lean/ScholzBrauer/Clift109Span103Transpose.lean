import ScholzBrauer.Clift109Span103
import ScholzBrauer.Clift109Span103Crossed
import ScholzBrauer.Clift109IntervalTranspose

namespace ScholzBrauer.Clift109

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem transposeInterval_fixture {c : GaugeCoordinates} (hc : c ∈ intervalFixtureRows) :
    transposeInterval c ∈ intervalFixtureRows := by
  have h : intervalFixtureRows.all (fun r => intervalFixtureRows.contains (transposeInterval r)) =
      true := by decide
  simpa using (List.all_eq_true.mp h c hc)

/-- All translations of the transposed fixture roles, including the box-only exchange. -/
theorem span103_transposed_fixture_coverage (c : GaugeCoordinates)
    (hb : let b : GaugeCoordinates := ⟨58,23,4,1,2,15,c.t,0,0,0,0,0⟩
      SameSinkBox c b ∨ SameSinkBox (swapBoxOnly c) b)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ r ∈ intervalFixtureRows, c = r ∨ c = swapBoxOnly r := by
  have hb' : let b : GaugeCoordinates := ⟨1,2,4,58,23,15,c.t,0,0,0,0,0⟩
      SameSinkBox (transposeInterval c) b ∨ SameSinkBox (swapBoxOnly (transposeInterval c)) b := by
    simpa only [SameSinkBox, transposeInterval, swapBoxOnly, and_comm, and_left_comm, and_assoc]
      using hb
  obtain ⟨r,hr,h | h⟩ := span103_fixture_coverage _ hb' ((coordinateWeights_transpose c).trans hi)
  · exact ⟨transposeInterval r, transposeInterval_fixture hr,
      Or.inl (by simpa only [transposeInterval_involutive] using congrArg transposeInterval h)⟩
  · exact ⟨transposeInterval r, transposeInterval_fixture hr,
      Or.inr (by simpa only [transposeInterval_involutive] using congrArg transposeInterval h)⟩

private theorem crossed_endpoints (p q a x z t : ℤ) (ht : t = 0 ∨ t = 5) :
    coordinateWeights ⟨1,23,4,58,2,15,t,p,q,a,x,z⟩ ≠
      (Multiset.range 109).map Int.ofNat := by
  rcases ht with rfl | rfl
  · exact span103_crossed_zero_no_interval p q a x z
  · intro hi
    exact span103_crossed_zero_no_interval _ _ _ _ _
      (reflectInterval_interval ⟨1,23,4,58,2,15,5,p,q,a,x,z⟩ hi)

/-- Both crossed assignments and their parallel-input exchanges are impossible
at either endpoint of the translation range. -/
theorem span103_crossed_endpoints_no_interval (c : GaugeCoordinates)
    (hroles : (c.u = 1 ∧ c.v = 23 ∧ c.d1 = 58 ∧ c.d2 = 2) ∨
              (c.u = 58 ∧ c.v = 2 ∧ c.d1 = 1 ∧ c.d2 = 23))
    (hbox : (c.w = 4 ∧ c.d3 = 15) ∨ (c.w = 15 ∧ c.d3 = 4))
    (ht : c.t = 0 ∨ c.t = 5) :
    coordinateWeights c ≠ (Multiset.range 109).map Int.ofNat := by
  obtain ⟨u,v,w,d,e,f,t,p,q,a,x,z⟩ := c
  rcases hroles with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ <;>
    rcases hbox with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> intro hi
  · exact crossed_endpoints p q a x z t ht hi
  · exact crossed_endpoints p q a x z t ht
      ((coordinateWeights_swapBoxOnly ⟨1,23,15,58,2,4,t,p,q,a,x,z⟩).trans hi)
  · exact crossed_endpoints (z-a) (x-a) a (a+q) (a+p) t ht
      ((coordinateWeights_transpose ⟨58,2,4,1,23,15,t,p,q,a,x,z⟩).trans hi)
  · let b : GaugeCoordinates := ⟨58,2,15,1,23,4,t,p,q,a,x,z⟩
    exact crossed_endpoints (z-a) (x-a) a (a+q) (a+p) t ht
      ((coordinateWeights_swapBoxOnly (transposeInterval b)).trans ((coordinateWeights_transpose b).trans hi))

end ScholzBrauer.Clift109
