import ScholzBrauer.Clift109BlockMoment
import ScholzBrauer.Clift109Span103Transpose
import ScholzBrauer.Clift109FixtureCaps

set_option Elab.async false

namespace ScholzBrauer.Clift109

private abbrev retained (u v w d e f t : ℤ) :=
  t = 0 ∧ ((w = 4 ∧ f = 15) ∨ (w = 15 ∧ f = 4)) ∧
    ((u = 1 ∧ v = 2 ∧ d = 58 ∧ e = 23) ∨
     (u = 58 ∧ v = 23 ∧ d = 1 ∧ e = 2) ∨
     (u = 1 ∧ v = 23 ∧ d = 58 ∧ e = 2) ∨
     (u = 58 ∧ v = 2 ∧ d = 1 ∧ e = 23))

private def checkRoles (t : ℕ) : List ℤ → Bool
  | [u,v,w,d,e,f] =>
    !blockMomentTest u.toNat v.toNat w.toNat d.toNat e.toNat f.toNat t ||
      decide (retained u v w d e f t)
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lower_checked (t : ℕ) (ht : t < 3) :
    ([1,2,4,15,23,58] : List ℤ).permutations'.all (checkRoles t) = true := by
  interval_cases t <;> as_aux_lemma => decide +kernel

private theorem interval_translation_nonneg (c : GaugeCoordinates)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) : 0 ≤ c.t := by
  have hm : c.t ∈ coordinateWeights c := by
    apply Multiset.mem_add.mpr ∘ Or.inl
    unfold coordinateBox zshift
    exact Multiset.mem_map.mpr ⟨0,by simp [zSS,zbranch],zero_add _⟩
  rw [hi] at hm
  obtain ⟨n,_,he⟩ := Multiset.mem_map.mp hm
  exact he ▸ Int.natCast_nonneg n

/-- Across all assignments of this six-axis shape, either order of the parallel
inputs is allowed. At the lower translation only four canonical inputs survive. -/
theorem span103_lower_roles (c : GaugeCoordinates)
    (haxes : [c.u,c.v,c.w,c.d1,c.d2,c.d3].Perm [1,2,4,15,23,58])
    (hl : c.t ≤ (reflectInterval c).t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    c.t = 0 ∧ ((c.w = 4 ∧ c.d3 = 15) ∨ (c.w = 15 ∧ c.d3 = 4)) ∧
      ((c.u = 1 ∧ c.v = 2 ∧ c.d1 = 58 ∧ c.d2 = 23) ∨
       (c.u = 58 ∧ c.v = 23 ∧ c.d1 = 1 ∧ c.d2 = 2) ∨
       (c.u = 1 ∧ c.v = 23 ∧ c.d1 = 58 ∧ c.d2 = 2) ∨
       (c.u = 58 ∧ c.v = 2 ∧ c.d1 = 1 ∧ c.d2 = 23)) := by
  have hs := haxes.sum_eq
  simp at hs
  change c.t ≤ 108 - (c.u+c.v+c.w+c.d1+c.d2+c.d3) - c.t at hl
  have ht := interval_translation_nonneg c hi
  have nonneg (i : ℤ) (h : i ∈ [c.u,c.v,c.w,c.d1,c.d2,c.d3]) : 0 ≤ i := by
    have hm := haxes.mem_iff.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have pass := blockMomentTest_complete c.u.toNat c.v.toNat c.w.toNat c.d1.toNat
    c.d2.toNat c.d3.toNat c.t.toNat c.p c.q c.A1 c.A2 c.A3 (by
      simpa only [Int.toNat_of_nonneg (nonneg c.u (by simp)),
        Int.toNat_of_nonneg (nonneg c.v (by simp)), Int.toNat_of_nonneg (nonneg c.w (by simp)),
        Int.toNat_of_nonneg (nonneg c.d1 (by simp)), Int.toNat_of_nonneg (nonneg c.d2 (by simp)),
        Int.toNat_of_nonneg (nonneg c.d3 (by simp)), Int.toNat_of_nonneg ht] using hi)
  have checked := List.all_eq_true.mp (lower_checked c.t.toNat (by omega)) _
    (List.mem_permutations'.mpr haxes)
  simpa only [checkRoles, pass, Bool.not_true, Bool.false_or, decide_eq_true_eq,
    Int.toNat_of_nonneg ht] using checked

/-- Every interval at the dimension multiset {1,2,4,15,23,58} is a fixture or
its parallel-input exchange, at all translations and all signed anchors. -/
theorem span103_all_roles_coverage (c : GaugeCoordinates)
    (haxes : [c.u,c.v,c.w,c.d1,c.d2,c.d3].Perm [1,2,4,15,23,58])
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ r ∈ intervalFixtureRows, c = r ∨ c = swapBoxOnly r := by
  obtain ⟨e,he,hl,hei,back⟩ := interval_lower_translation c hi
  have haxes' : [e.u,e.v,e.w,e.d1,e.d2,e.d3].Perm [1,2,4,15,23,58] := by
    rcases he with rfl | rfl <;> exact haxes
  obtain ⟨ht,hbox,roles⟩ := span103_lower_roles e haxes' hl hei
  have lower : ∃ r ∈ intervalFixtureRows, e = r ∨ e = swapBoxOnly r := by
    rcases roles with h | h | crossed
    · apply span103_fixture_coverage e _ hei
      obtain ⟨hu,hv,hd,hd₂⟩ := h
      rcases hbox with ⟨hw,hf⟩ | ⟨hw,hf⟩ <;> simp [SameSinkBox,swapBoxOnly,hu,hv,hd,hd₂,hw,hf]
    · apply span103_transposed_fixture_coverage e _ hei
      obtain ⟨hu,hv,hd,hd₂⟩ := h
      rcases hbox with ⟨hw,hf⟩ | ⟨hw,hf⟩ <;> simp [SameSinkBox,swapBoxOnly,hu,hv,hd,hd₂,hw,hf]
    · exact (span103_crossed_endpoints_no_interval e crossed hbox (.inl ht) hei).elim
  obtain ⟨r,hr,her⟩ := lower
  exact back r hr her

/-- Exclude the whole six-axis shape from the original natural cap problem. -/
theorem span103_axes_excluded_of_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1+s.2) + B s.2 * 2 ^ b (s.1+s.2) = B (s.1+s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1+s.2) ≤ cap s.1 ∧ b (s.1+s.2) ≤ cap s.2)
    (h109 : B 109 = 2^109-1)
    (hb : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    let c := minimumCoordinates (fun i => a i) (fun i => b i)
    ¬[c.u,c.v,c.w,c.d1,c.d2,c.d3].Perm [1,2,4,15,23,58] := by
  intro c haxes
  obtain ⟨r,hr,he⟩ := span103_all_roles_coverage c haxes
    (normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hb)
  exact interval_fixture_caps_excluded a b cap hcap hb r hr he

end ScholzBrauer.Clift109
