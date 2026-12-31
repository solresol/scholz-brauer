import Mathlib.Tactic.IntervalCases
import ScholzBrauer.Clift109IntervalReflection
import ScholzBrauer.Clift109BlockMoment

set_option Elab.async false

namespace ScholzBrauer.Clift109

/-- Canonical role assignments passing the first moment at each lower translation. -/
def span94MomentRoles : ℕ → List (List ℤ)
  | 0 => [[1,2,4,51,28,8],
      [1,28,4,51,2,8],
      [51,2,4,1,28,8],
      [51,28,4,1,2,8]]
  | 1 => [[1,4,8,2,28,51],
      [1,28,8,2,4,51],
      [2,4,8,1,28,51],
      [2,28,8,1,4,51]]
  | 2 => [[1,4,8,2,51,28],
      [1,51,8,2,4,28],
      [2,4,8,1,51,28],
      [2,51,8,1,4,28]]
  | 3 => []
  | 4 => [[1,2,4,28,51,8],
      [1,51,4,28,2,8],
      [28,2,4,1,51,8],
      [28,51,4,1,2,8]]
  | 5 => [[1,4,8,2,28,51],
      [1,4,8,2,51,28],
      [1,28,8,2,4,51],
      [1,51,8,2,4,28],
      [2,4,8,1,28,51],
      [2,4,8,1,51,28],
      [2,28,8,1,4,51],
      [2,51,8,1,4,28]]
  | 6 => [[1,2,4,28,51,8],
      [1,51,4,28,2,8],
      [2,1,4,28,51,8],
      [2,1,4,51,28,8],
      [2,28,4,51,1,8],
      [2,51,4,28,1,8],
      [28,1,4,2,51,8],
      [28,2,4,1,51,8],
      [28,51,4,1,2,8],
      [28,51,4,2,1,8],
      [51,1,4,2,28,8],
      [51,28,4,2,1,8]]
  | 7 => [[1,2,4,51,28,8],
      [1,28,4,51,2,8],
      [51,2,4,1,28,8],
      [51,28,4,1,2,8]]
  | _ => []

private def checkRole (t : ℕ) : List ℤ → Bool
  | [u,v,w,d,e,f] =>
    !blockMomentTest u.toNat v.toNat w.toNat d.toNat e.toNat f.toNat t ||
      decide ([u,v,min w f,d,e,max w f] ∈ span94MomentRoles t)
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private theorem roles_checked (t : ℕ) (ht : t ≤ 7) :
    ([1,2,4,8,28,51] : List ℤ).permutations'.all (checkRole t) = true := by
  interval_cases t <;> decide +kernel

private theorem lower_roles (c : GaugeCoordinates)
    (haxes : [c.u,c.v,c.w,c.d1,c.d2,c.d3].Perm [1,2,4,8,28,51])
    (ht : c.t ≤ 7)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    [c.u,c.v,min c.w c.d3,c.d1,c.d2,max c.w c.d3] ∈ span94MomentRoles c.t.toNat := by
  have hlo := interval_translation_nonneg c hi
  have nonneg (i : ℤ) (h : i ∈ [c.u,c.v,c.w,c.d1,c.d2,c.d3]) : 0 ≤ i := by
    have hm := haxes.mem_iff.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    omega
  have pass := blockMomentTest_complete c.u.toNat c.v.toNat c.w.toNat c.d1.toNat
    c.d2.toNat c.d3.toNat c.t.toNat c.p c.q c.A1 c.A2 c.A3 (by
      simpa only [Int.toNat_of_nonneg (nonneg c.u (by simp)),
        Int.toNat_of_nonneg (nonneg c.v (by simp)), Int.toNat_of_nonneg (nonneg c.w (by simp)),
        Int.toNat_of_nonneg (nonneg c.d1 (by simp)), Int.toNat_of_nonneg (nonneg c.d2 (by simp)),
        Int.toNat_of_nonneg (nonneg c.d3 (by simp)),Int.toNat_of_nonneg hlo] using hi)
  simpa only [checkRole,pass,Bool.not_true,Bool.false_or,decide_eq_true_eq] using
    List.all_eq_true.mp (roles_checked c.t.toNat (by omega)) _ (List.mem_permutations'.mpr haxes)

/-- Reflection extends the lower table to every translation and both box orders. -/
theorem span94_interval_roles (c : GaugeCoordinates)
    (haxes : [c.u,c.v,c.w,c.d1,c.d2,c.d3].Perm [1,2,4,8,28,51])
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    [c.u,c.v,min c.w c.d3,c.d1,c.d2,max c.w c.d3] ∈
      span94MomentRoles (min c.t (14-c.t)).toNat := by
  by_cases ht : c.t ≤ 7
  · rw [min_eq_left (by omega : c.t ≤ 14-c.t)]
    exact lower_roles c haxes ht hi
  have hs := haxes.sum_eq
  simp at hs
  have he : (reflectInterval c).t = 14-c.t := by
    unfold reflectInterval
    dsimp
    omega
  rw [min_eq_right (by omega : 14-c.t ≤ c.t), ← he]
  exact lower_roles (reflectInterval c) haxes (by omega) (reflectInterval_interval c hi)

theorem span94_translation_exclusion (c : GaugeCoordinates)
    (haxes : [c.u,c.v,c.w,c.d1,c.d2,c.d3].Perm [1,2,4,8,28,51])
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    c.t ≠ 3 ∧ c.t ≠ 11 := by
  have h := span94_interval_roles c haxes hi
  have hne : (min c.t (14-c.t)).toNat ≠ 3 := by
    intro he
    rw [he] at h
    exact List.not_mem_nil h
  omega

end ScholzBrauer.Clift109
