import ScholzBrauer.Clift109RemainderBlocks
import Mathlib.Tactic.LinearCombination

namespace ScholzBrauer.Clift109

/-- Power sum, with multiplicities, of signed weights. -/
def residualMoment (n : ℕ) (r : Multiset ℤ) : ℤ := (r.map (· ^ n)).sum

/-- Six base weights to which the signed offset is added. -/
def residualLeft (c : GaugeCoordinates) : Multiset ℤ :=
  zshift (zSS [c.v,c.u]) c.A1 + zshift (zSS [c.u]) c.A2

/-- Six base weights from which the signed offset is subtracted. -/
def residualRight (c : GaugeCoordinates) (s : ℤ) : Multiset ℤ :=
  zshift (zSS [c.d1,c.d2]) s + zshift (zSS [c.d1]) (s+c.q)

/-- Slope and constant of the signed offset equation. -/
def residualCoefficients (c : GaugeCoordinates) (r : Multiset ℤ) (s : ℤ) : ℤ × ℤ :=
    let L := residualLeft c
    let R := residualRight c s
    let B := 2 * (L.sum - R.sum)
    let C := residualMoment 2 L + residualMoment 2 R + s^2 - residualMoment 2 r
    let D := 3 * (L.sum + R.sum)
    let E := 3 * (residualMoment 2 L - residualMoment 2 R)
    let F := residualMoment 3 L + residualMoment 3 R + s^3 - residualMoment 3 r
    (12*E-D*B, 12*F-D*C)

/-- Eliminating the squared offset between the second and third power sums
gives a linear equation. All coefficients use only the residual, the
singleton and the core/octet placements. -/
theorem residual_linear_offset (c : GaugeCoordinates) (r : Multiset ℤ) (s : ℤ)
    (hr : r = smallRemainderBlocks c) (hs : s = c.A3 + c.p) :
    (residualCoefficients c r s).1*c.p + (residualCoefficients c r s).2 = 0 := by
  dsimp only [residualCoefficients]
  let L := residualLeft c
  let R := residualRight c s
  have h₂ : 12*c.p^2 + 2*(L.sum-R.sum)*c.p +
      (residualMoment 2 L + residualMoment 2 R + s^2 - residualMoment 2 r) = 0 := by
    simp [hr, hs, L, R, residualMoment, residualLeft, residualRight,
      smallRemainderBlocks, zSS, zbranch, zshift]
    ring
  have h₃ : 3*(L.sum+R.sum)*c.p^2 +
      3*(residualMoment 2 L-residualMoment 2 R)*c.p +
      (residualMoment 3 L + residualMoment 3 R + s^3 - residualMoment 3 r) = 0 := by
    simp [hr, hs, L, R, residualMoment, residualLeft, residualRight,
      smallRemainderBlocks, zSS, zbranch, zshift]
    ring
  linear_combination 12*h₃ - 3*(L.sum+R.sum)*h₂

/-- The empty and full subsets give necessary endpoint tests even without
assuming positive axes. -/
theorem interval_rectangle_bounds (c : GaugeCoordinates)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    0 ≤ c.A1+c.p ∧ c.A1+c.p ≤ 108-c.u-c.v ∧
    0 ≤ c.A3 ∧ c.A3 ≤ 108-c.d1-c.d2 := by
  have bound (x : ℤ) (hx : x ∈ smallRemainderBlocks c) : 0 ≤ x ∧ x ≤ 108 := by
    have hm : x ∈ coordinateWeights c := by
      simp [coordinateWeights, coordinateRemainder_blocks, hx]
    rw [hi] at hm
    obtain ⟨n, hn, he⟩ := Multiset.mem_map.mp hm
    change (n : ℤ) = x at he
    have := Multiset.mem_range.mp hn
    omega
  have h₁ := bound (c.A1+c.p) (by simp [smallRemainderBlocks, zSS, zbranch, zshift])
  have h₂ := bound (c.u+c.v+(c.A1+c.p)) (by simp [smallRemainderBlocks, zSS, zbranch, zshift])
  have h₃ := bound c.A3 (by simp [smallRemainderBlocks, zSS, zbranch, zshift])
  have h₄ := bound (c.d2+c.d1+c.A3) (by simp [smallRemainderBlocks, zSS, zbranch, zshift])
  omega

/-- After the singleton test, retain integral solutions within the two
rectangles. Fall back to exact anchor replay for a vanishing coefficient. -/
def boundedResidualPairs (c : GaugeCoordinates) (r : Multiset ℤ) (s : ℤ) :
    List (ℤ × ℤ) :=
  let (a,b) := residualCoefficients c r s
  if a = 0 then residualAnchorPairs c r
  else
    let p := -b / a
    if a*p+b = 0 ∧ 0 ≤ c.A1+p ∧ c.A1+p ≤ 108-c.u-c.v ∧
        0 ≤ s-p ∧ s-p ≤ 108-c.d1-c.d2 then [(p,s-p)] else []

theorem boundedResidualPairs_complete (c : GaugeCoordinates) (r : Multiset ℤ) (s : ℤ)
    (hu : 0 ≤ c.u) (hv : 0 ≤ c.v) (hd₁ : 0 ≤ c.d1) (hd₂ : 0 ≤ c.d2)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat)
    (hr : r = smallRemainderBlocks c) (hs : s = c.A3+c.p) :
    (c.p,c.A3) ∈ boundedResidualPairs c r s := by
  have he := residual_linear_offset c r s hr hs
  unfold boundedResidualPairs
  cases hc : residualCoefficients c r s with
  | mk a b =>
    rw [hc] at he
    change a*c.p+b = 0 at he
    by_cases ha : a = 0
    · simpa only [if_pos ha, hr] using residualAnchorPairs_complete c hu hv hd₁ hd₂
    have hp : -b / a = c.p := by
      rw [show -b = a*c.p by omega, Int.mul_ediv_cancel_left _ ha]
    have hb := interval_rectangle_bounds c hi
    simp only [if_neg ha, hp, hs, add_sub_cancel_right, if_pos (And.intro he hb),
      List.mem_singleton]

/-- Recover from the complement alone, testing the singleton before computing
higher moments. The returned candidates still require full weight replay. -/
def intervalResidualPairs (c : GaugeCoordinates) : List (ℤ × ℤ) :=
  let r := (Multiset.range 109).map Int.ofNat - coordinateBox c - largeRemainderBlocks c
  let t := r.sum - (4*c.A1 + 2*c.A2 + 3*c.u + 2*c.v + 3*c.d1 + 2*c.d2 + 2*c.q)
  if t % 7 = 0 ∧ t / 7 ∈ r then boundedResidualPairs c r (t / 7) else []

theorem intervalResidualPairs_complete (c : GaugeCoordinates)
    (hu : 0 ≤ c.u) (hv : 0 ≤ c.v) (hd₁ : 0 ≤ c.d1) (hd₂ : 0 ≤ c.d2)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    (c.p,c.A3) ∈ intervalResidualPairs c := by
  have hm : c.A3+c.p ∈ smallRemainderBlocks c := by simp [smallRemainderBlocks]
  simp only [intervalResidualPairs, ← (interval_remainder_blocks c hi).1,
    add_tsub_cancel_left, residual_singleton_sum,
    Int.mul_ediv_cancel_left _ (by decide : (7:ℤ) ≠ 0), Int.mul_emod_right, hm,
    and_self, if_true]
  exact boundedResidualPairs_complete c _ _ hu hv hd₁ hd₂ hi rfl rfl

end ScholzBrauer.Clift109
