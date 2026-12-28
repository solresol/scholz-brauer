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

/-- Eliminating the squared offset between the second and third power sums
gives a linear equation. All coefficients use only the residual, the
singleton and the core/octet placements. -/
theorem residual_linear_offset (c : GaugeCoordinates) (r : Multiset ℤ) (s : ℤ)
    (hr : r = smallRemainderBlocks c) (hs : s = c.A3 + c.p) :
    let L := residualLeft c
    let R := residualRight c s
    let B := 2 * (L.sum - R.sum)
    let C := residualMoment 2 L + residualMoment 2 R + s^2 - residualMoment 2 r
    let D := 3 * (L.sum + R.sum)
    let E := 3 * (residualMoment 2 L - residualMoment 2 R)
    let F := residualMoment 3 L + residualMoment 3 R + s^3 - residualMoment 3 r
    (12*E-D*B)*c.p + (12*F-D*C) = 0 := by
  dsimp only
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

end ScholzBrauer.Clift109
