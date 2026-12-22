import ScholzBrauer.Clift109IntervalReflection
import ScholzBrauer.Clift109MomentPlacements

set_option Elab.async false

namespace ScholzBrauer.Clift109

private def box103 (t : ℤ) : GaugeCoordinates := ⟨1,2,4,58,23,15,t,0,0,0,0,0⟩

set_option maxRecDepth 8192 in
private theorem origins103 (t : ℤ) (ht : t ∈ ([0,1,2] : List ℤ)) :
    boxCoreOrigins (box103 t) = [8+t,9+t,10+t,11+t] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem placements103 (t a : ℤ) (ht : t ∈ ([0,1,2] : List ℤ))
    (ha : a ∈ boxCoreOrigins (box103 t)) :
    (coreIntervalPlacements {(box103 t) with A1 := a}).all
      (fun c => decide (c ∈ intervalFixtureRows)) = true := by
  rw [origins103 t ht] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ha
  rcases ht with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl | rfl <;> decide +kernel

/-- The moment classifier covers all anchors at each lower translation of these six roles. -/
private theorem lower103 (c : GaugeCoordinates) (hb : SameSinkBox c (box103 c.t))
    (hl : c.t ≤ (reflectInterval c).t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    c ∈ intervalFixtureRows := by
  obtain ⟨hu,hv,hw,hd,hd₂,hd₃,_⟩ := hb
  simp only [box103] at hu hv hw hd hd₂ hd₃
  have hm : c.t ∈ coordinateWeights c := by
    apply Multiset.mem_add.mpr ∘ Or.inl
    unfold coordinateBox zshift
    apply Multiset.mem_map.mpr
    exact ⟨0, by simp [zSS,zbranch], zero_add _⟩
  rw [hi] at hm
  obtain ⟨n,_,he⟩ := Multiset.mem_map.mp hm
  have ht0 : 0 ≤ c.t := he ▸ Int.natCast_nonneg n
  simp only [reflectInterval,hu,hv,hw,hd,hd₂,hd₃] at hl
  have ht : c.t ∈ ([0,1,2] : List ℤ) := by simp; omega
  have heq : {c with p := 0, q := 0, A1 := 0, A2 := 0, A3 := 0} = box103 c.t := by
    ext <;> simp only [box103,hu,hv,hw,hd,hd₂,hd₃]
  have hp := boxIntervalPlacements_complete c (by omega) (by omega) (by omega) (by omega) hi
  rw [← boxIntervalPlacements_at_box c 0 0 0 0 0, heq] at hp
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hp
  exact of_decide_eq_true (List.all_eq_true.mp (placements103 _ _ ht ha) c hc)

/-- All translations of the span-103 box with ordered axes (1,2,4,58,23,15)
and its parallel-input exchange reach a listed fixture up to that exchange. -/
theorem span103_fixture_coverage (c : GaugeCoordinates)
    (hb : let b : GaugeCoordinates := ⟨1,2,4,58,23,15,c.t,0,0,0,0,0⟩
      SameSinkBox c b ∨ SameSinkBox (swapBoxOnly c) b)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ r ∈ intervalFixtureRows, c = r ∨ c = swapBoxOnly r := by
  change SameSinkBox c (box103 c.t) ∨ SameSinkBox (swapBoxOnly c) (box103 c.t) at hb
  obtain ⟨e,he,hl,hei,back⟩ := interval_lower_translation c hi
  apply Exists.elim (show ∃ r ∈ intervalFixtureRows, e = r ∨ e = swapBoxOnly r from ?_)
    (fun r ⟨hr,h⟩ => back r hr h)
  have hb' : SameSinkBox e (box103 e.t) ∨ SameSinkBox (swapBoxOnly e) (box103 e.t) := by
    rcases he with rfl | rfl <;> simpa [SameSinkBox, reflectInterval, swapBoxOnly, box103] using hb
  rcases hb' with h | h
  · exact ⟨e, lower103 e h hl hei, Or.inl rfl⟩
  · have hs : (swapBoxOnly e).t ≤ (reflectInterval (swapBoxOnly e)).t := by
      rw [reflectInterval_swapBoxOnly]
      exact hl
    exact ⟨swapBoxOnly e, lower103 (swapBoxOnly e) h hs ((coordinateWeights_swapBoxOnly e).trans hei),
      Or.inr rfl⟩

end ScholzBrauer.Clift109
