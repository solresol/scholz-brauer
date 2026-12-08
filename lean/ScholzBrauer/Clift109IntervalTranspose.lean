import ScholzBrauer.Clift109Projected827

namespace ScholzBrauer.Clift109

/-- Exchange the two rectangle, pair and singleton factors of the remainder.
The box-only dimensions w and d3 retain their roles. Subtracting A1 from the
old anchors makes the new column rectangle start at zero. -/
def transposeInterval (c : GaugeCoordinates) : GaugeCoordinates :=
  ⟨c.d1, c.d2, c.w, c.u, c.v, c.d3, c.t,
   c.A3 - c.A1, c.A2 - c.A1, c.A1, c.A1 + c.q, c.A1 + c.p⟩

theorem transposeInterval_involutive (c : GaugeCoordinates) :
    transposeInterval (transposeInterval c) = c := by
  ext <;> simp [transposeInterval]

private theorem branch_add (s t : Multiset ℤ) (d : ℤ) :
    zbranch (s + t) d = zbranch s d + zbranch t d := by
  simp only [zbranch, zshift_add]
  ac_rfl

private theorem branch_swap (s : Multiset ℤ) (d e : ℤ) :
    zbranch (zbranch s d) e = zbranch (zbranch s e) d := by
  simp only [zbranch, zshift_add, zshift_shift]
  ac_rfl

/-- Transposition permutes all 109 weights, with multiplicities, at arbitrary
signed coordinates. This identity concerns the interval equation. -/
theorem coordinateWeights_transpose (c : GaugeCoordinates) :
    coordinateWeights (transposeInterval c) = coordinateWeights c := by
  unfold coordinateWeights
  congr 1
  · simp only [coordinateBox, transposeInterval, zSS, branch_swap]
  · have single (x : ℤ) : ({x} : Multiset ℤ) = zshift {0} x := by simp [zshift]
    simp only [coordinateRemainder, rem5, rem7, transposeInterval]
    rw [single c.p, single (c.A3 - c.A1)]
    simp only [zSS, branch_add, zbranch_shift, zshift_add, zshift_shift, branch_swap,
      ← add_assoc, sub_add_cancel]
    ac_rfl

end ScholzBrauer.Clift109
