import ScholzBrauer.Clift109FixtureCaps
import ScholzBrauer.Clift109MomentPlacements

set_option Elab.async false

namespace ScholzBrauer.Clift109

private theorem allChunk {α : Type} (xs : List α) (p : α → Bool) (n : ℕ)
    (hh : (xs.take n).all p = true) (ht : (xs.drop n).all p = true) : xs.all p = true := by
  calc xs.all p = (xs.take n ++ xs.drop n).all p := by rw [List.take_append_drop]
       _ = true := by rw [List.all_append, hh, ht]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem fixtureIntervals : intervalFixtureRows.all (fun c => decide (0 ≤ c.u ∧ 0 ≤ c.v ∧
    0 ≤ c.d1 ∧ 0 ≤ c.d2 ∧ coordinateWeights c = (Multiset.range 109).map Int.ofNat)) = true := by
  iterate 17
    apply allChunk _ _ 12
    · decide +kernel
  decide +kernel

/-- Every listed witness and its box-only swap is generated when only its
seven box inputs are supplied. This is the witness direction of coverage. -/
theorem fixture_placements_recovered (c : GaugeCoordinates) (hc : c ∈ intervalFixtureRows) :
    c ∈ boxIntervalPlacements c ∧ swapBoxOnly c ∈ boxIntervalPlacements (swapBoxOnly c) := by
  obtain ⟨hu,hv,hd₁,hd₂,hi⟩ := of_decide_eq_true (List.all_eq_true.mp fixtureIntervals c hc)
  exact ⟨boxIntervalPlacements_complete c hu hv hd₁ hd₂ hi,
    boxIntervalPlacements_complete (swapBoxOnly c) hu hv hd₁ hd₂
      ((coordinateWeights_swapBoxOnly c).trans hi)⟩

private def box5 : GaugeCoordinates := ⟨1,2,4,51,23,8,5,0,0,0,0,0⟩

set_option maxRecDepth 8192 in
private theorem box5_origins : boxCoreOrigins box5 = [0,1,21,22,23,24] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem box5_core_covered (a : ℤ) (ha : a ∈ boxCoreOrigins box5) :
    (coreIntervalPlacements {box5 with A1 := a}).all
      (fun c => decide (c ∈ intervalFixtureRows)) = true := by
  rw [box5_origins] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Every interval at these seven box inputs and arbitrary signed anchors
is one of the listed cap-excluded fixtures. -/
theorem translated5_interval_covered (c : GaugeCoordinates)
    (hb : SameSinkBox c ⟨1,2,4,51,23,8,5,0,0,0,0,0⟩)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    c ∈ intervalFixtureRows := by
  change SameSinkBox c box5 at hb
  obtain ⟨hu,hv,hw,hd₁,hd₂,hd₃,ht⟩ := hb
  have he : {c with p := 0, q := 0, A1 := 0, A2 := 0, A3 := 0} = box5 := by
    ext <;> simp_all [box5]
  have hm := boxIntervalPlacements_complete c (by rw [hu]; decide)
    (by rw [hv]; decide) (by rw [hd₁]; decide) (by rw [hd₂]; decide) hi
  rw [← boxIntervalPlacements_at_box c 0 0 0 0 0, he] at hm
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hm
  exact of_decide_eq_true (List.all_eq_true.mp (box5_core_covered a ha) c hc)

/-- At translation five these box roles and their w/d3 exchange admit no
original budget-108 labelling. The cap theorem is applied in the original roles. -/
theorem translated5_box_no_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1 + s.2) + B s.2 * 2 ^ b (s.1 + s.2) = B (s.1 + s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1 + s.2) ≤ cap s.1 ∧ b (s.1 + s.2) ≤ cap s.2)
    (h109 : B 109 = 2 ^ 109 - 1)
    (hbudget : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108)
    (hbox : let c := minimumCoordinates (fun i => a i) (fun i => b i)
      let box : GaugeCoordinates := ⟨1,2,4,51,23,8,5,0,0,0,0,0⟩
      SameSinkBox c box ∨ SameSinkBox (swapBoxOnly c) box) : False := by
  have hi := normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hbudget
  rcases hbox with hb | hb
  · exact interval_fixture_caps_excluded a b cap hcap hbudget _
      (translated5_interval_covered _ hb hi) (.inl rfl)
  · exact interval_fixture_caps_excluded a b cap hcap hbudget _
      (translated5_interval_covered _ hb ((coordinateWeights_swapBoxOnly _).trans hi)) (.inr rfl)

end ScholzBrauer.Clift109
