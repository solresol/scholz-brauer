import ScholzBrauer.Clift109Normalize

namespace ScholzBrauer.Clift109

/-- The 16-point block and the two eight-point blocks in the 45-weight remainder. -/
def largeRemainderBlocks (c : GaugeCoordinates) : Multiset ℤ :=
  zshift (zSS [c.v,c.u,c.d1,c.d2]) c.A1 +
  zshift (zSS [c.v,c.u,c.d1]) (c.A1+c.q) +
  zshift (zSS [c.u,c.d1,c.d2]) c.A2

/-- Once the three large blocks are removed, their anchors fix q, leaving
two rectangles, two pairs and a singleton to determine p and A3. -/
def smallRemainderBlocks (c : GaugeCoordinates) : Multiset ℤ :=
  zshift (zSS [c.v,c.u]) (c.A1+c.p) + zshift (zSS [c.u]) (c.A2+c.p) +
  zshift (zSS [c.d1,c.d2]) c.A3 + zshift (zSS [c.d1]) (c.A3+c.q) + {c.A3+c.p}

theorem coordinateRemainder_blocks (c : GaugeCoordinates) :
    coordinateRemainder c = largeRemainderBlocks c + smallRemainderBlocks c := by
  simp [coordinateRemainder, largeRemainderBlocks, smallRemainderBlocks, rem5, rem7,
    zSS, zbranch, zshift]
  simp only [Int.add_left_comm, Int.add_comm, ← Multiset.singleton_add]
  ac_rfl

/-- Multiset equality forces every occurrence in all eight blocks to be
distinct and outside the 64-point box. -/
theorem interval_remainder_blocks (c : GaugeCoordinates)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    largeRemainderBlocks c + smallRemainderBlocks c =
      (Multiset.range 109).map Int.ofNat - coordinateBox c ∧
    (coordinateBox c + largeRemainderBlocks c + smallRemainderBlocks c).Nodup := by
  rw [← hi, coordinateWeights, coordinateRemainder_blocks, add_tsub_cancel_left]
  refine ⟨rfl, ?_⟩
  rw [add_assoc, ← coordinateRemainder_blocks]
  change (coordinateWeights c).Nodup
  rw [hi]
  exact (Multiset.nodup_range 109).map Int.ofNat_injective

/-- Starts of translates whose every subset sum is marked in a bit mask. -/
def blockStarts (points : ℕ) : List ℕ → ℕ
  | [] => points
  | d :: ds => blockStarts (points &&& (points >>> d)) ds

theorem blockStarts_bit (points : ℕ) (ds : List ℕ) (r : ℕ) :
    (blockStarts points ds).testBit r = true ↔
      ∀ k ∈ CliftLabelling.subsetSums ds, points.testBit (r+k) = true := by
  induction ds generalizing points with
  | nil => simp [blockStarts, CliftLabelling.subsetSums]
  | cons d ds ih =>
    rw [blockStarts, ih]
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true,
      CliftLabelling.subsetSums, CliftLabelling.shift]
    constructor
    · intro h k hk
      rcases Multiset.mem_add.mp hk with hmem|hmem
      · exact (h k hmem).1
      · obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hmem
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (h j hj).2
    · intro h k hk
      refine ⟨h k (Multiset.mem_add.mpr (.inl hk)), ?_⟩
      have h' := h (k+d) (Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨k,hk,rfl⟩)))
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'

end ScholzBrauer.Clift109
