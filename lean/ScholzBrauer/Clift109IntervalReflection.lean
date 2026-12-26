import ScholzBrauer.Clift109RemainderBlocks
import ScholzBrauer.Clift109IntervalFixtures

namespace ScholzBrauer.Clift109

/-- Complement every weight about 108, retaining the six axis roles. -/
def reflectInterval (c : GaugeCoordinates) : GaugeCoordinates :=
  ⟨c.u, c.v, c.w, c.d1, c.d2, c.d3,
   108 - (c.u + c.v + c.w + c.d1 + c.d2 + c.d3) - c.t,
   c.d1 + c.d2 - c.p, c.d2 - c.q,
   108 - c.u - c.v - c.d1 - c.d2 - c.A1,
   108 - c.u - c.d1 - c.d2 - c.A2, 108 - c.d1 - c.d2 - c.A3⟩

theorem reflectInterval_involutive (c : GaugeCoordinates) :
    reflectInterval (reflectInterval c) = c := by
  ext <;> simp [reflectInterval]

theorem reflectInterval_swapBoxOnly (c : GaugeCoordinates) :
    reflectInterval (swapBoxOnly c) = swapBoxOnly (reflectInterval c) := by
  ext <;> simp [reflectInterval, swapBoxOnly]
  ring

/-- Complementing a subset exchanges its selected and unselected axes. -/
private theorem reflect_block (ds : List ℤ) (a k : ℤ) :
    (zshift (zSS ds) a).map (fun x => k - x) =
      zshift (zSS ds) (k - ds.sum - a) := by
  induction ds generalizing a with
  | nil => simp [zSS, zshift]
  | cons d ds ih =>
    simp only [zSS, zbranch, zshift_add, zshift_shift, Multiset.map_add,
      List.sum_cons, ih]
    rw [add_comm]
    congr 1 <;> congr 1 <;> ring

theorem coordinateWeights_reflect (c : GaugeCoordinates) :
    (coordinateWeights c).map (fun x => 108 - x) = coordinateWeights (reflectInterval c) := by
  simp only [coordinateWeights, coordinateRemainder_blocks, coordinateBox, largeRemainderBlocks,
    smallRemainderBlocks, Multiset.map_add, Multiset.map_singleton, reflect_block,
    reflectInterval, List.sum_cons, List.sum_nil]
  congr 1 <;> repeat' first | apply congrArg₂ (· + ·) | apply congrArg (zshift _) | apply congrArg Multiset.singleton
  all_goals first | rfl | ring

private theorem reflect_range :
    ((Multiset.range 109).map Int.ofNat).map (fun x => 108 - x) =
      (Multiset.range 109).map Int.ofNat := by decide

theorem reflectInterval_interval (c : GaugeCoordinates)
    (h : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    coordinateWeights (reflectInterval c) = (Multiset.range 109).map Int.ofNat := by
  rw [← coordinateWeights_reflect, h, reflect_range]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem reflectInterval_fixture {c : GaugeCoordinates} (hc : c ∈ intervalFixtureRows) :
    reflectInterval c ∈ intervalFixtureRows := by
  have h : intervalFixtureRows.all (fun r => intervalFixtureRows.contains (reflectInterval r)) =
      true := by decide
  simpa using (List.all_eq_true.mp h c hc)

/-- Choose the lower translation of an interval. A classification at that
translation supplies a fixture in the original roles, including a possible
exchange of the two parallel box-only inputs. -/
theorem interval_lower_translation (c : GaugeCoordinates)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ e, (e = c ∨ e = reflectInterval c) ∧
      e.t ≤ (reflectInterval e).t ∧
      coordinateWeights e = (Multiset.range 109).map Int.ofNat ∧
      (∀ r ∈ intervalFixtureRows, e = r ∨ e = swapBoxOnly r →
        ∃ s ∈ intervalFixtureRows, c = s ∨ c = swapBoxOnly s) := by
  by_cases hl : c.t ≤ (reflectInterval c).t
  · exact ⟨c, Or.inl rfl, hl, hi, fun r hr he => ⟨r, hr, he⟩⟩
  · refine ⟨reflectInterval c, Or.inr rfl, ?_, reflectInterval_interval c hi, ?_⟩
    · rw [reflectInterval_involutive]
      exact le_of_lt (lt_of_not_ge hl)
    · intro r hr he
      refine ⟨reflectInterval r, reflectInterval_fixture hr, ?_⟩
      rcases he with he | he
      · exact Or.inl (by simpa [reflectInterval_involutive] using congrArg reflectInterval he)
      · exact Or.inr (by simpa [reflectInterval_involutive, reflectInterval_swapBoxOnly]
                            using congrArg reflectInterval he)

theorem interval_translation_nonneg (c : GaugeCoordinates)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) : 0 ≤ c.t := by
  have hm : c.t ∈ coordinateWeights c := by
    apply Multiset.mem_add.mpr ∘ Or.inl
    unfold coordinateBox zshift
    exact Multiset.mem_map.mpr ⟨0,by simp [zSS,zbranch],zero_add _⟩
  rw [hi] at hm
  obtain ⟨n,_,he⟩ := Multiset.mem_map.mp hm
  exact he ▸ Int.natCast_nonneg n

end ScholzBrauer.Clift109
