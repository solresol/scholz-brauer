import ScholzBrauer.Clift109Projected827
import ScholzBrauer.Clift109RemainderBlocks

namespace ScholzBrauer.Clift109

/-- Test an anchor predicate only at marked positions, scanning from the
least significant bit. The fuel bounds the ambient interval. -/
def anyBlockStart (p : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, m, i => m != 0 &&
      ((m.testBit 0 && p i) || anyBlockStart p n (m >>> 1) (i+1))

theorem anyBlockStart_complete {p : ℕ → Bool} {n m i j : ℕ}
    (hj : j < n) (hm : m.testBit j = true) (hp : p (i+j) = true) :
    anyBlockStart p n m i = true := by
  induction n generalizing m i j with
  | zero => omega
  | succ n ih =>
    have hne : m ≠ 0 := by rintro rfl; simp at hm
    simp only [anyBlockStart, bne_iff_ne,
      Bool.or_eq_true, Bool.and_eq_true]
    refine ⟨hne, ?_⟩
    cases j with
    | zero => exact Or.inl ⟨hm, by simpa using hp⟩
    | succ j =>
      right
      apply ih (by omega : j < n)
      · simpa [Nat.testBit_shiftRight, Nat.add_comm] using hm
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp

def natShiftBlock (ds : List ℕ) (a : ℕ) := zshift (zSS (ds.map Int.ofNat)) a

/-- Removing a nodup translated block by XOR leaves exactly the remaining
multiset, and its translation was a marked start in the original mask. -/
theorem peel_block {ds : List ℕ} {a m : ℕ} {rest : Multiset ℤ}
    (hn : (natShiftBlock ds a + rest).Nodup)
    (hm : ∀ i : ℕ, m.testBit i = true ↔ (i : ℤ) ∈ natShiftBlock ds a + rest) :
    (blockStarts m ds).testBit a = true ∧
    ∀ i : ℕ, (m ^^^ (subsetMask ds <<< a)).testBit i = true ↔ (i : ℤ) ∈ rest := by
  constructor
  · apply (blockStarts_bit ..).mpr
    intro k hk
    apply (hm _).mpr
    apply Multiset.mem_add.mpr ∘ Or.inl
    apply (translatedMask_bit ..).mp
    simp [Nat.testBit_shiftLeft, subsetMask_bit, hk]
  · intro i
    have hbit := translatedMask_bit ds a i
    change _ ↔ (i : ℤ) ∈ natShiftBlock ds a at hbit
    rw [Nat.testBit_xor]
    by_cases h : (i : ℤ) ∈ natShiftBlock ds a
    · have hm' := (hm i).mpr (Multiset.mem_add.mpr (.inl h))
      simp [hm', hbit.mpr h, Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2 h]
    · have hbit' := Bool.eq_false_iff.mpr (fun hb => h (hbit.mp hb))
      simp [hbit', hm, Multiset.mem_add, h]

theorem fullIntervalMask_bit (i : ℕ) : (2^109-1).testBit i = true ↔ (i : ℤ) ∈ (Multiset.range 109).map Int.ofNat := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  constructor
  · intro h
    exact Multiset.mem_map.mpr ⟨i,Multiset.mem_range.mpr h,rfl⟩
  · intro h
    obtain ⟨j,hj,he⟩ := Multiset.mem_map.mp h
    exact Int.ofNat_inj.mp he ▸ Multiset.mem_range.mp hj

end ScholzBrauer.Clift109
