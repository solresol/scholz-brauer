import ScholzBrauer.Clift109IntervalFixtures
import ScholzBrauer.Clift109Normalize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option Elab.async false

namespace ScholzBrauer.Clift109

/-- Linear lower bounds on the total cap. Each combines edge upper bounds
and nonnegativity. In signed gauge coordinates the interior potentials cancel. -/
private def capLowerBounds (c : GaugeCoordinates) : List ℤ :=
  [c.v + c.w - c.d1 - 2 * c.d2 - c.d3 + c.p + c.q + c.A3,
   c.u + c.w + c.d1 - c.d2 + c.d3 + c.q + c.A2,
   c.u + c.v + c.d2 - c.d3 + c.p + c.A1,
   c.u + c.v - c.d1 + c.d2 + c.d3 + c.p + c.A1,
   c.u + c.w + c.d1 + c.d2 - c.d3 + c.A2,
   c.u + c.v + c.w - 2 * c.d2 + c.t + c.p + c.q,
   c.u + c.v + c.w + c.d3 + c.t + c.q,
   c.u + c.v + c.w + c.d2 + c.d3 + c.t + c.p - c.q,
   c.w + c.d1 + c.d3 + c.q - c.A1 + c.A2 + c.A3,
   c.v + c.w + c.d2 - c.d3 + c.A3,
   c.w + c.d1 - c.d3 - c.A1 + c.A2 + c.A3,
   c.u + c.v - c.d2 + c.d3 + c.q + c.A1,
   c.v + c.w + c.d1 + c.d2 + c.d3 + c.t - c.A2 + c.A3,
   c.u + c.v - c.d2 - c.d3 + c.q + c.A1,
   c.u + c.v + c.w + c.t + c.p - c.q,
   c.u + c.v + c.w + c.t + c.q,
   c.u + c.v + c.w + c.d2 + c.t + c.p - c.q,
   c.u + c.v + c.w + c.d3 + c.t + c.p - c.q,
   c.w - c.d3 - c.A1 + c.A2 + c.A3,
   c.u + c.w + c.d1 + c.d2 + c.d3 + c.t - c.A1 + c.A2,
   c.w + c.d1 + c.d2 - c.A1 + c.A2 + c.A3,
   c.v + c.w + c.d1 + c.d3 + c.t - c.A2 + c.A3,
   c.u + c.w + c.d1 + c.d2 + c.t - c.A1 + c.A2,
   c.v + c.w + c.d2 + c.d3 + c.t - c.p - 2 * c.A2 + c.A3,
   c.u + c.w + c.d2 + c.d3 + c.t - c.A1 + c.A2,
   c.v + c.w + c.d1 + c.d2 + c.t - c.A2 + c.A3,
   c.u + c.w + c.d1 + c.d3 + c.t - c.A1 + c.A2,
   c.w + c.d2 - c.A1 + c.A2 + c.A3,
   c.w + c.d1 + c.t + c.q - 2 * c.A1 + c.A2 + c.A3,
   c.w + c.d1 - c.A1 + c.A2 + c.A3,
   c.v + c.w + c.d1 + c.t - c.A2 + c.A3,
   c.v + c.w + c.d3 + c.t - c.A2 + c.A3,
   c.u + c.w + c.d1 + c.t - c.A1 + c.A2,
   c.u + c.w + c.d2 + c.t - c.A1 + c.A2,
   c.v + c.w + c.d2 + c.t - c.A2 + c.A3,
   c.u + c.w + c.d3 + c.t - c.A1 + c.A2,
   c.w - c.t - 2 * c.p + c.q - 2 * c.A1 + c.A2 + c.A3,
   c.w - c.A1 + c.A2 + c.A3,
   c.v + c.w + c.d1 + c.d2 + c.A3,
   c.u + c.w + c.t - c.A1 + c.A2,
   c.u + c.v - c.d1 - c.d2 - c.d3 + c.p + c.A1,
   c.u + c.v - c.d1 - c.d2 + c.d3 + c.p + c.A1,
   c.v + c.w + c.t - c.A2 + c.A3,
   c.v + c.w + c.d2 - c.p - c.A2 + c.A3,
   c.v + c.w + c.d1 + c.A3,
   c.v + c.w + c.A3]

set_option maxHeartbeats 4000000 in
private theorem capLowerBounds_sound (a b cap : ℕ → ℤ)
    (hc : ∀ s ∈ selectedSteps,
      (0 ≤ a (s.1+s.2) ∧ a (s.1+s.2) ≤ cap s.1) ∧ (0 ≤ b (s.1+s.2) ∧ b (s.1+s.2) ≤ cap s.2)) :
    ∀ k ∈ capLowerBounds (gaugeCoordinates a b),
      k ≤ cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
        cap 23 + cap 28 + cap 51 + cap 58 := by
  have e2 := hc (1,1) (by decide)
  have e4 := hc (2,2) (by decide)
  have e5 := hc (4,1) (by decide)
  have e7 := hc (5,2) (by decide)
  have e8 := hc (4,4) (by decide)
  have e15 := hc (8,7) (by decide)
  have e23 := hc (15,8) (by decide)
  have e28 := hc (23,5) (by decide)
  have e51 := hc (28,23) (by decide)
  have e58 := hc (51,7) (by decide)
  have e109 := hc (58,51) (by decide)
  norm_num at e2 e4 e5 e7 e8 e15 e23 e28 e51 e58 e109
  intro k hk
  simp only [capLowerBounds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals dsimp only [gaugeCoordinates]
  all_goals linarith only [e2,e4,e5,e7,e8,e15,e23,e28,e51,e58,e109]

/-- Each of the parallel input pairs at 2, 4 and 8 has the same source.
Sorting just these pairs preserves the original caps and the minimum readout. -/
private def highParallel (a b : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 2 ∨ i = 4 ∨ i = 8 then max (a i) (b i) else a i

private def lowParallel (a b : ℕ → ℤ) (i : ℕ) : ℤ :=
  if i = 2 ∨ i = 4 ∨ i = 8 then min (a i) (b i) else b i

private theorem minimumCoordinates_sort_parallel (a b : ℕ → ℤ) :
    minimumCoordinates (highParallel a b) (lowParallel a b) = minimumCoordinates a b := by
  ext <;> simp [minimumCoordinates, highParallel, lowParallel, max_sub_min_eq_abs']

private def octant (x y z : Bool) : Orientations := fun i =>
  match i.val with
  | 3 => x | 4 => y | 5 => z | _ => false

private theorem sorted_orientation (a b : ℕ → ℤ) :
    ∃ x y z : Bool, gaugeCoordinates (highParallel a b) (lowParallel a b) =
      orientCoordinates (minimumCoordinates a b) (octant x y z) := by
  let c := gaugeCoordinates (highParallel a b) (lowParallel a b)
  let o := coordinateSigns c
  have hsgn : o = octant (o 3) (o 4) (o 5) := by
    funext i
    fin_cases i <;> simp [o, c, octant, coordinateSigns, gaugeCoordinates, highParallel, lowParallel]
  refine ⟨o 3, o 4, o 5, ?_⟩
  have h := (orient_normalize c).symm
  rw [← show o = coordinateSigns c from rfl, hsgn] at h
  simpa only [c, normalize_gaugeCoordinates, minimumCoordinates_sort_parallel] using h

/-- All eight remaining sign choices violate a cap lower bound. -/
def capObstructed (c : GaugeCoordinates) : Bool :=
  [false,true].all fun x => [false,true].all fun y => [false,true].all fun z =>
    (capLowerBounds (orientCoordinates c (octant x y z))).any (fun k => 108 < k)

/-- A successful check excludes any natural labelling with this minimum
readout, including all parallel-edge orderings and all endpoint-fixed gauges. -/
theorem capObstructed_impossible (a b cap : ℕ → ℕ)
    (hc : ∀ s ∈ selectedSteps, a (s.1+s.2) ≤ cap s.1 ∧ b (s.1+s.2) ≤ cap s.2)
    (hb : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    capObstructed (minimumCoordinates (fun i => a i) (fun i => b i)) = false := by
  let A : ℕ → ℤ := fun i => a i
  let B : ℕ → ℤ := fun i => b i
  have bounds := capLowerBounds_sound (highParallel A B) (lowParallel A B) (fun i => cap i)
  have hs : ∀ s ∈ selectedSteps,
      (0 ≤ highParallel A B (s.1+s.2) ∧ highParallel A B (s.1+s.2) ≤ cap s.1) ∧
      (0 ≤ lowParallel A B (s.1+s.2) ∧ lowParallel A B (s.1+s.2) ≤ cap s.2) := by
    intro s h
    obtain ⟨ha,hb'⟩ := hc s h
    simp only [selectedSteps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [highParallel, lowParallel, A, B] at ha hb' ⊢ <;> omega
  specialize bounds hs
  have total : (cap 1 : ℤ) + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108 := by exact_mod_cast hb
  obtain ⟨x,y,z,he⟩ := sorted_orientation A B
  rw [he] at bounds
  have mem (t : Bool) : t ∈ [false,true] := by cases t <;> decide
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨k,hk,hgt⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h x (mem x)) y (mem y)) z (mem z))
  exact (not_lt_of_ge ((bounds k hk).trans total)) (of_decide_eq_true hgt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem interval_fixture_bounds :
    intervalFixtureRows.all (fun c => capObstructed c && capObstructed (swapBoxOnly c)) = true := by
  decide +kernel

/-- Conditional cap exclusion for every one of the 216 rows, in both assignments
of w and d3. The separate interval coverage theorem remains necessary. -/
theorem interval_fixture_caps_excluded (a b cap : ℕ → ℕ)
    (hc : ∀ s ∈ selectedSteps, a (s.1+s.2) ≤ cap s.1 ∧ b (s.1+s.2) ≤ cap s.2)
    (hb : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) (c : GaugeCoordinates)
    (hmem : c ∈ intervalFixtureRows)
    (he : minimumCoordinates (fun i => a i) (fun i => b i) = c ∨
      minimumCoordinates (fun i => a i) (fun i => b i) = swapBoxOnly c) : False := by
  have h := List.all_eq_true.mp interval_fixture_bounds c hmem
  simp only [Bool.and_eq_true] at h
  have hn := capObstructed_impossible a b cap hc hb
  rcases he with he|he <;> rw [he] at hn
  · exact Bool.noConfusion (hn.symm.trans h.1)
  · exact Bool.noConfusion (hn.symm.trans h.2)

end ScholzBrauer.Clift109
