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

/-- After subtracting the sums of the two unshifted six-point templates,
each signed anchor occurs seven times. -/
theorem residual_singleton_sum (c : GaugeCoordinates) :
    (smallRemainderBlocks c).sum -
      (4*c.A1 + 2*c.A2 + 3*c.u + 2*c.v + 3*c.d1 + 2*c.d2 + 2*c.q) =
      7 * (c.A3 + c.p) := by
  simp [smallRemainderBlocks, zSS, zbranch, zshift]
  ring

/-- Subtract the core origin and the axis contributions from the first moment
of the 45-point complement. The two octet origins now have equal coefficients. -/
def octetMoment (c : GaugeCoordinates) (total : ℤ) : ℤ :=
  total - 18*c.A1 - 19*(c.u+c.d1) - 14*(c.v+c.d2)

theorem remainder_octet_moment (c : GaugeCoordinates) :
    octetMoment c (coordinateRemainder c).sum =
      10*(c.A2 + (c.A1+c.q)) + 7*(c.A3+c.p) := by
  rw [coordinateRemainder_blocks, Multiset.sum_add]
  have hs := residual_singleton_sum c
  simp [octetMoment, largeRemainderBlocks, zSS, zbranch, zshift]
  omega

/-- Before placing either octet, the singleton lies in one residue class.
Once one octet start and the singleton are chosen, the other start is forced. -/
theorem octet_start_recovery (c : GaugeCoordinates) :
    let m := octetMoment c (coordinateRemainder c).sum
    (c.A3+c.p) % 10 = (3*m) % 10 ∧
      c.A1+c.q = (m - 7*(c.A3+c.p)) / 10 - c.A2 := by
  simp only [remainder_octet_moment]
  constructor <;> omega

/-- At a fixed box and core origin, at most eleven singleton values need
testing. The sum used here is computed from the box complement alone. -/
theorem interval_octet_start_choices (c : GaugeCoordinates)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    let total := ((Multiset.range 109).map Int.ofNat - coordinateBox c).sum
    let m := octetMoment c total
    ∃ k ∈ Finset.range 11, c.A3+c.p = (3*m) % 10 + 10*(k : ℤ) ∧
      c.A1+c.q = (m - 7*(c.A3+c.p)) / 10 - c.A2 := by
  have hr := (interval_remainder_blocks c hi).1
  rw [← coordinateRemainder_blocks] at hr
  simp only [← hr]
  obtain ⟨hmod, hstart⟩ := octet_start_recovery c
  have hm : c.A3+c.p ∈ coordinateWeights c := by
    simp [coordinateWeights, coordinateRemainder_blocks, smallRemainderBlocks]
  rw [hi] at hm
  obtain ⟨n, hn, he⟩ := Multiset.mem_map.mp hm
  have hn' := Multiset.mem_range.mp hn
  refine ⟨n / 10, Finset.mem_range.mpr (by omega), ?_, hstart⟩
  change (n : ℤ) = c.A3+c.p at he
  omega

/-- For normalized axes the two translated templates attain their minima at
one of their rectangle or pair origins. Erasing one singleton preserves this
identity even when some of the thirteen weights coincide. -/
theorem residual_least_candidates (c : GaugeCoordinates)
    (hu : 0 ≤ c.u) (hv : 0 ≤ c.v) (hd₁ : 0 ≤ c.d1) (hd₂ : 0 ≤ c.d2)
    (m : ℤ) (hm : m ∈ (smallRemainderBlocks c).erase (c.A3 + c.p))
    (hle : ∀ x ∈ (smallRemainderBlocks c).erase (c.A3 + c.p), m ≤ x) :
    c.p = m - min c.A1 c.A2 ∨ c.p = (c.A3 + c.p) - m + min 0 c.q := by
  have erase_last (s : Multiset ℤ) (a : ℤ) : (s + {a}).erase a = s := by
    rw [add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
  simp only [smallRemainderBlocks, erase_last] at hm hle
  simp [zSS, zbranch, zshift] at hm hle
  omega

/-- Recover signed (p,A3) pairs from a residual and the already placed
coordinates. Exact multiset equality discards spurious candidates. -/
def residualAnchorPairs (c : GaugeCoordinates) (r : Multiset ℤ) : List (ℤ × ℤ) :=
  let s := (r.sum -
    (4*c.A1 + 2*c.A2 + 3*c.u + 2*c.v + 3*c.d1 + 2*c.d2 + 2*c.q)) / 7
  let rest := (r.erase s).toFinset
  if h : rest.Nonempty then
    let m := rest.min' h
    let ps := [m - min c.A1 c.A2, s - m + min 0 c.q]
    (ps.map (fun p => (p, s-p))).filter fun a =>
      decide (smallRemainderBlocks {c with p := a.1, A3 := a.2} = r)
  else []

theorem residualAnchorPairs_sound (c : GaugeCoordinates) (r : Multiset ℤ) (a : ℤ × ℤ)
    (ha : a ∈ residualAnchorPairs c r) :
    smallRemainderBlocks {c with p := a.1, A3 := a.2} = r := by
  simp only [residualAnchorPairs] at ha
  split at ha
  · exact of_decide_eq_true (List.mem_filter.mp ha).2
  · simp at ha

/-- Every true residual yields its actual anchors. No upper bounds or sign
conditions on the translations are needed. -/
theorem residualAnchorPairs_complete (c : GaugeCoordinates)
    (hu : 0 ≤ c.u) (hv : 0 ≤ c.v) (hd₁ : 0 ≤ c.d1) (hd₂ : 0 ≤ c.d2) :
    (c.p, c.A3) ∈ residualAnchorPairs c (smallRemainderBlocks c) := by
  let rest := ((smallRemainderBlocks c).erase (c.A3+c.p)).toFinset
  have h : rest.Nonempty := by
    refine ⟨c.A3, ?_⟩
    simp only [rest, Multiset.mem_toFinset, smallRemainderBlocks]
    rw [add_comm _ ({_} : Multiset ℤ), Multiset.singleton_add, Multiset.erase_cons_head]
    simp [zSS, zbranch, zshift]
  have hm := Finset.min'_mem rest h
  have hle := Finset.min'_le rest
  have hc := residual_least_candidates c hu hv hd₁ hd₂ (rest.min' h)
    (Multiset.mem_toFinset.mp hm) (fun x hx => hle x (Multiset.mem_toFinset.mpr hx))
  simp only [residualAnchorPairs, residual_singleton_sum, Int.mul_ediv_cancel_left _ (by decide : (7:ℤ) ≠ 0)]
  change _ ∈ dite rest.Nonempty _ _
  rw [dif_pos h, List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨c.p, ?_, ?_⟩, ?_⟩
  · simpa using hc
  · simp
  · simp

/-- Apply the reconstruction directly to the interval after the common box
and three actual large blocks have been subtracted. -/
theorem interval_residualAnchorPairs (c : GaugeCoordinates)
    (hu : 0 ≤ c.u) (hv : 0 ≤ c.v) (hd₁ : 0 ≤ c.d1) (hd₂ : 0 ≤ c.d2)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    (c.p, c.A3) ∈ residualAnchorPairs c
      ((Multiset.range 109).map Int.ofNat - coordinateBox c - largeRemainderBlocks c) := by
  rw [← (interval_remainder_blocks c hi).1, add_tsub_cancel_left]
  exact residualAnchorPairs_complete c hu hv hd₁ hd₂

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
