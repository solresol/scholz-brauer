import ScholzBrauer.Clift109Span108Roles
import ScholzBrauer.Clift109MomentPlacements
import ScholzBrauer.Clift109FixtureCaps

set_option Elab.async false

namespace ScholzBrauer.Clift109

/-- Exactly eight stored rows have one of the canonical assignments. -/
theorem span108_fixture_count :
    (intervalFixtureRows.filter fun c =>
      decide ([c.u,c.v,c.w,c.d1,c.d2,c.d3] ∈ span108MomentRoles)).length = 8 := by
  decide +kernel

private def roleBox : List ℤ → GaugeCoordinates
  | [u,v,w,d,e,f] => ⟨u,v,w,d,e,f,0,0,0,0,0,0⟩
  | _ => ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩

private def coreOrigins (r : List ℤ) : List ℤ :=
  if (roleBox r).d3 = 58 then [8,9,23,24,38,39,53,54] else [8,9,10,11]

set_option maxRecDepth 8192 in
private theorem origins_checked (r : List ℤ) (hr : r ∈ span108MomentRoles) :
    boxCoreOrigins (roleBox r) = coreOrigins r := by
  simp only [span108MomentRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem placements_checked (r : List ℤ) (hr : r ∈ span108MomentRoles)
    (a : ℤ) (ha : a ∈ boxCoreOrigins (roleBox r)) :
    (coreIntervalPlacements {(roleBox r) with A1 := a}).all
      (fun c => decide (c ∈ intervalFixtureRows)) = true := by
  rw [origins_checked _ hr] at ha
  simp only [span108MomentRoles, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | change a ∈ ([8,9,23,24,38,39,53,54] : List ℤ) at ha
          | change a ∈ ([8,9,10,11] : List ℤ) at ha
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rest
    all_goals try rcases rest with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem canonical_coverage (c : GaugeCoordinates)
    (ht : c.t = 0) (hr : [c.u,c.v,c.w,c.d1,c.d2,c.d3] ∈ span108MomentRoles)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    c ∈ intervalFixtureRows := by
  have bounds : 0 ≤ c.u ∧ 0 ≤ c.v ∧ 0 ≤ c.d1 ∧ 0 ≤ c.d2 := by
    simp [span108MomentRoles] at hr
    omega
  obtain ⟨hu,hv,hd,he⟩ := bounds
  have hp := boxIntervalPlacements_complete c hu hv hd he hi
  rw [← boxIntervalPlacements_at_box c 0 0 0 0 0] at hp
  obtain ⟨u,v,w,d,e,f,t,p,q,a,x,z⟩ := c
  change t = 0 at ht
  subst t
  change _ ∈ boxIntervalPlacements (roleBox [u,v,w,d,e,f]) at hp
  obtain ⟨start,hstart,hc⟩ := List.mem_flatMap.mp hp
  exact of_decide_eq_true (List.all_eq_true.mp (placements_checked _ hr _ hstart) _ hc)

/-- Every interval with these six axes reaches a listed row, up to exchange
of the two box-only roles. The signed anchors are unrestricted. -/
theorem span108_all_roles_coverage (c : GaugeCoordinates)
    (haxes : [c.u,c.v,c.w,c.d1,c.d2,c.d3].Perm [1,2,4,15,28,58])
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ r ∈ intervalFixtureRows, c = r ∨ c = swapBoxOnly r := by
  obtain ⟨ht,hr⟩ := span108_interval_roles c haxes hi
  by_cases h : c.w ≤ c.d3
  · rw [min_eq_left h, max_eq_right h] at hr
    exact ⟨c, canonical_coverage c ht hr hi, Or.inl rfl⟩
  · have h' := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h'] at hr
    exact ⟨swapBoxOnly c, canonical_coverage _ ht hr ((coordinateWeights_swapBoxOnly c).trans hi),
      Or.inr rfl⟩

/-- Exclude the whole six-axis shape from the original natural cap problem. -/
theorem span108_axes_excluded_of_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1+s.2) + B s.2 * 2 ^ b (s.1+s.2) = B (s.1+s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1+s.2) ≤ cap s.1 ∧ b (s.1+s.2) ≤ cap s.2)
    (h109 : B 109 = 2^109-1)
    (hb : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    let c := minimumCoordinates (fun i => a i) (fun i => b i)
    ¬[c.u,c.v,c.w,c.d1,c.d2,c.d3].Perm [1,2,4,15,28,58] := by
  intro c haxes
  obtain ⟨r,hr,he⟩ := span108_all_roles_coverage c haxes
    (normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hb)
  exact interval_fixture_caps_excluded a b cap hcap hb r hr he

end ScholzBrauer.Clift109
