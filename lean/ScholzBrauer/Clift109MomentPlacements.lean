import ScholzBrauer.Clift109RemainderBlocks

namespace ScholzBrauer.Clift109

private def intervalBlockOrigins (rest : Multiset ℤ) (ds : List ℤ) : List ℤ :=
  ((List.range 109).map Int.ofNat).filter fun x => decide (zshift (zSS ds) x ≤ rest)

/-- Reconstruct all four unfixed anchors at fixed box roles and core origin.
Only the first octet start is scanned. The moment forces the other one.
The final equality also rejects overlap lost by truncated multiset subtraction. -/
def coreIntervalPlacements (c : GaugeCoordinates) : List GaugeCoordinates :=
  let full := (Multiset.range 109).map Int.ofNat
  let points := full - coordinateBox c
  let m := octetMoment c points.sum
  let rest := points - zshift (zSS [c.v,c.u,c.d1,c.d2]) c.A1
  let xs := intervalBlockOrigins rest [c.u,c.d1,c.d2]
  let ys := intervalBlockOrigins rest [c.v,c.u,c.d1]
  (List.range 11).flatMap fun (k : ℕ) =>
    let s := (3*m) % 10 + 10*(k : ℤ)
    xs.flatMap fun x =>
      let y := (m - 7*s) / 10 - x
      let d := {c with A2 := x, q := y - c.A1}
      if y ∈ ys then
        let r := points - largeRemainderBlocks d
        ((residualAnchorPairs d r).map fun a => {d with p := a.1, A3 := a.2}).filter
          fun e => decide (coordinateWeights e = full)
      else []

theorem coreIntervalPlacements_sound {c e : GaugeCoordinates}
    (he : e ∈ coreIntervalPlacements c) :
    coordinateWeights e = (Multiset.range 109).map Int.ofNat := by
  obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp he
  obtain ⟨_, _, ha⟩ := List.mem_flatMap.mp hx
  dsimp only at ha
  split at ha
  · exact of_decide_eq_true (List.mem_filter.mp ha).2
  · simp at ha

theorem coreIntervalPlacements_complete (c : GaugeCoordinates)
    (hu : 0 ≤ c.u) (hv : 0 ≤ c.v) (hd₁ : 0 ≤ c.d1) (hd₂ : 0 ≤ c.d2)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    c ∈ coreIntervalPlacements c := by
  obtain ⟨k, hk, hs, hy⟩ := interval_octet_start_choices c hi
  have hr := (interval_remainder_blocks c hi).1
  have ht : ((Multiset.range 109).map Int.ofNat - coordinateBox c) - zshift (zSS [c.v,c.u,c.d1,c.d2]) c.A1 =
      zshift (zSS [c.v,c.u,c.d1]) (c.A1+c.q) +
      zshift (zSS [c.u,c.d1,c.d2]) c.A2 + smallRemainderBlocks c := by
    rw [← hr, largeRemainderBlocks, add_assoc, add_assoc, add_tsub_cancel_left, add_assoc]
  have hx : c.A2 ∈ coordinateWeights c := by
    simp [coordinateWeights, coordinateRemainder_blocks, largeRemainderBlocks, zshift, zSS, zbranch]
  have hyMem : c.A1+c.q ∈ coordinateWeights c := by
    simp [coordinateWeights, coordinateRemainder_blocks, largeRemainderBlocks, zshift, zSS, zbranch]
  rw [hi] at hx hyMem
  obtain ⟨x, hx, he⟩ := Multiset.mem_map.mp hx
  change (x : ℤ) = c.A2 at he
  apply List.mem_flatMap.mpr
  refine ⟨k, List.mem_range.mpr (Finset.mem_range.mp hk), List.mem_flatMap.mpr ?_⟩
  refine ⟨c.A2, ?_, ?_⟩
  · apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨x,List.mem_range.mpr (Multiset.mem_range.mp hx),he⟩, ?_⟩
    rw [ht]
    exact decide_eq_true ((Multiset.le_add_left _ _).trans (Multiset.le_add_right _ _))
  simp only [← hs, ← hy, add_sub_cancel_left]
  rw [if_pos]
  swap
  · apply List.mem_filter.mpr
    obtain ⟨y,hyBound,heq⟩ := Multiset.mem_map.mp hyMem
    refine ⟨List.mem_map.mpr ⟨y,List.mem_range.mpr (Multiset.mem_range.mp hyBound),heq⟩, ?_⟩
    rw [ht]
    exact decide_eq_true ((Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _))
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨(c.p,c.A3), ?_, rfl⟩, decide_eq_true hi⟩
  exact interval_residualAnchorPairs c hu hv hd₁ hd₂ hi

/-- The input supplies only the six axes, box translation and core origin. -/
theorem coreIntervalPlacements_at_core (c : GaugeCoordinates) (p q x a : ℤ) :
    coreIntervalPlacements {c with p := p, q := q, A2 := x, A3 := a} =
      coreIntervalPlacements c := rfl

/-- Origins of the 16-point core contained in the box complement. -/
def boxCoreOrigins (c : GaugeCoordinates) : List ℤ :=
  let points := (Multiset.range 109).map Int.ofNat - coordinateBox c
  intervalBlockOrigins points [c.v,c.u,c.d1,c.d2]

/-- Reconstruct all anchors at fixed box roles and translation. -/
def boxIntervalPlacements (c : GaugeCoordinates) : List GaugeCoordinates :=
  (boxCoreOrigins c).flatMap fun a =>
    coreIntervalPlacements {c with A1 := a}

theorem boxIntervalPlacements_sound {c e : GaugeCoordinates}
    (he : e ∈ boxIntervalPlacements c) :
    coordinateWeights e = (Multiset.range 109).map Int.ofNat := by
  obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp he
  exact coreIntervalPlacements_sound hm

theorem boxIntervalPlacements_complete (c : GaugeCoordinates)
    (hu : 0 ≤ c.u) (hv : 0 ≤ c.v) (hd₁ : 0 ≤ c.d1) (hd₂ : 0 ≤ c.d2)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    c ∈ boxIntervalPlacements c := by
  have hm : c.A1 ∈ coordinateWeights c := by
    simp [coordinateWeights, coordinateRemainder_blocks, largeRemainderBlocks, zshift, zSS, zbranch]
  rw [hi] at hm
  obtain ⟨a, ha, he⟩ := Multiset.mem_map.mp hm
  apply List.mem_flatMap.mpr
  refine ⟨c.A1, List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨a,List.mem_range.mpr (Multiset.mem_range.mp ha),he⟩, ?_⟩,
    coreIntervalPlacements_complete c hu hv hd₁ hd₂ hi⟩
  rw [← (interval_remainder_blocks c hi).1, largeRemainderBlocks]
  exact decide_eq_true (((Multiset.le_add_right _ _).trans
    (Multiset.le_add_right _ _)).trans (Multiset.le_add_right _ _))

theorem boxIntervalPlacements_at_box (c : GaugeCoordinates) (p q a x b : ℤ) :
    boxIntervalPlacements {c with p := p, q := q, A1 := a, A2 := x, A3 := b} =
      boxIntervalPlacements c := rfl

end ScholzBrauer.Clift109
