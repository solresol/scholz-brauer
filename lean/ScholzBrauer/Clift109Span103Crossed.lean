import ScholzBrauer.Clift109MomentPlacements

set_option Elab.async false

namespace ScholzBrauer.Clift109

private def crossedBox : GaugeCoordinates := ⟨1,23,4,58,2,15,0,0,0,0,0,0⟩

set_option maxRecDepth 8192 in
private theorem crossed_origins : boxCoreOrigins crossedBox = [8,9,10,11] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem crossed_empty (a : ℤ) (ha : a ∈ boxCoreOrigins crossedBox) :
    coreIntervalPlacements {crossedBox with A1 := a} = [] := by
  rw [crossed_origins] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Crossing the 2 and 23 roles at translation zero preserves the core but
prevents interval completion, for arbitrary signed anchors. -/
theorem span103_crossed_zero_no_interval (p q a x z : ℤ) :
    coordinateWeights ⟨1,23,4,58,2,15,0,p,q,a,x,z⟩ ≠
      (Multiset.range 109).map Int.ofNat := by
  intro hi
  let c : GaugeCoordinates := ⟨1,23,4,58,2,15,0,p,q,a,x,z⟩
  have hm := boxIntervalPlacements_complete c (by norm_num [c]) (by norm_num [c]) (by norm_num [c]) (by norm_num [c]) hi
  rw [← boxIntervalPlacements_at_box c 0 0 0 0 0] at hm
  change c ∈ boxIntervalPlacements crossedBox at hm
  obtain ⟨b,hb,hc⟩ := List.mem_flatMap.mp hm
  rw [crossed_empty b hb] at hc
  exact List.not_mem_nil hc

end ScholzBrauer.Clift109
