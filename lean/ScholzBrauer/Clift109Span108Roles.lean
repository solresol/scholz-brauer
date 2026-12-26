import ScholzBrauer.Clift109IntervalReflection
import ScholzBrauer.Clift109BlockMoment

set_option Elab.async false

namespace ScholzBrauer.Clift109

/-- Ordered (u,v,w,d1,d2,d3) assignments after sorting only the parallel inputs. -/
def span108MomentRoles : List (List ℤ) := [
  [1,2,4,28,15,58], [1,2,4,58,28,15], [1,15,4,28,2,58], [1,28,4,58,2,15],
  [28,2,4,1,15,58], [28,15,4,1,2,58], [58,2,4,1,28,15], [58,28,4,1,2,15]]

private def checkRole : List ℤ → Bool
  | [u,v,w,d,e,f] =>
    !blockMomentTest u.toNat v.toNat w.toNat d.toNat e.toNat f.toNat 0 ||
      decide ([u,v,min w f,d,e,max w f] ∈ span108MomentRoles)
  | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem roles_checked :
    ([1,2,4,15,28,58] : List ℤ).permutations'.all checkRole = true := by decide +kernel

/-- Any interval of this shape has translation zero and one of eight canonical
role assignments. The five signed anchors are unrestricted. -/
theorem span108_interval_roles (c : GaugeCoordinates)
    (haxes : [c.u,c.v,c.w,c.d1,c.d2,c.d3].Perm [1,2,4,15,28,58])
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    c.t = 0 ∧ [c.u,c.v,min c.w c.d3,c.d1,c.d2,max c.w c.d3] ∈ span108MomentRoles := by
  have hs := haxes.sum_eq
  simp at hs
  have hlo := interval_translation_nonneg c hi
  have hhi := interval_translation_nonneg _ (reflectInterval_interval c hi)
  change 0 ≤ 108 - (c.u+c.v+c.w+c.d1+c.d2+c.d3) - c.t at hhi
  have ht : c.t = 0 := by omega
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
  rw [ht] at pass
  change blockMomentTest c.u.toNat c.v.toNat c.w.toNat c.d1.toNat c.d2.toNat c.d3.toNat 0 = true at pass
  exact ⟨ht, by simpa only [checkRole,pass,Bool.not_true,Bool.false_or,decide_eq_true_eq] using
    List.all_eq_true.mp roles_checked _ (List.mem_permutations'.mpr haxes)⟩

end ScholzBrauer.Clift109
