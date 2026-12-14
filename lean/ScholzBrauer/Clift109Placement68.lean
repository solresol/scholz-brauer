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

/-- Place a core, erase it, place the first octet and test the second
octet against the remaining points. Each removal is at a marked start. -/
def places68 (points v d₂ : ℕ) : Bool :=
  let core := [6,8,v,d₂]
  let left := [6,8,v]
  anyBlockStart (fun a =>
    let rest := points ^^^ (subsetMask core <<< a)
    anyBlockStart (fun b =>
      blockStarts (rest ^^^ (subsetMask left <<< b)) [6,8,d₂] != 0)
      109 (blockStarts rest left) 0) 109 (blockStarts points core) 0

/-- Test both assignments of the octet roles, with the two unused axes
affecting only the translated box. -/
def admits68 (row : List ℕ × ℕ) : Bool :=
  let points := (2^109-1) ^^^ (subsetMask (row.1 ++ [6,8]) <<< row.2)
  row.1.any fun v => row.1.any fun d₂ => v != d₂ && places68 points v d₂

/-- A legal sequence of starts in the successive residual masks is seen
by the finite checker in its original octet roles. -/
theorem places68_of_starts {points v d₂ a b c : ℕ} (ha : a < 109) (hb : b < 109)
    (h₁ : (blockStarts points [6,8,v,d₂]).testBit a = true)
    (h₂ : (blockStarts (points ^^^ (subsetMask [6,8,v,d₂] <<< a)) [6,8,v]).testBit b = true)
    (h₃ : (blockStarts ((points ^^^ (subsetMask [6,8,v,d₂] <<< a)) ^^^
      (subsetMask [6,8,v] <<< b)) [6,8,d₂]).testBit c = true) :
    places68 points v d₂ = true := by
  unfold places68
  apply anyBlockStart_complete ha h₁
  simp only [Nat.zero_add]
  apply anyBlockStart_complete hb h₂
  simp only [Nat.zero_add, bne_iff_ne]
  intro he
  simp [he] at h₃

/-- With two sorted free axes fixed, enumerate only the admissible suffixes.
The full box mask is the initial support of the four prescribed axes. -/
private def suffixes68 (x y : ℕ) :=
  freeDimensions 2 (y+1) (94-x-y) (subsetMask [y,x,6,8])

private def checkedSuffix68 (x y : ℕ) : Bool :=
  (suffixes68 x y).all fun tail =>
    let ds := x :: y :: tail
    (List.range (95 - ds.sum)).all fun t =>
      let box := subsetMask (ds ++ [6,8]) <<< t
      obstructs box 8 26 || obstructs box 6 26 || !admits68 (ds,t)

private def extendible68 (mask d : ℕ) := mask &&& (mask <<< d) == 0

/-- Four consecutive values of the second free axis per kernel reduction. -/
private def batch68 (x k : ℕ) : Bool :=
  !(extendible68 (subsetMask [6,8]) x) || (List.range 4).all fun j =>
    let y := 4*k+j
    !(x < y && 3*y ≤ 94-x && extendible68 (subsetMask [x,6,8]) y) ||
      checkedSuffix68 x y

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem batches68_checked (x k : ℕ) (hx : x ∈ List.range 24)
    (hk : k ∈ List.range 8) (hx0 : 0 < x) : batch68 x k = true := by
  have hx' := List.mem_range.mp hx
  have hk' := List.mem_range.mp hk
  interval_cases x <;> interval_cases k <;> as_aux_lemma => decide +kernel

theorem projected68_no_placement {row : List ℕ × ℕ} (hr : row ∈ projectedBoxes 6 8) :
    admits68 row = false := by
  obtain ⟨hpack, hrun⟩ := List.mem_filter.mp hr
  obtain ⟨ds, hd, hrow⟩ := List.mem_flatMap.mp hpack
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hrow
  change ds ∈ freeDimensions 4 1 94 (subsetMask [6,8]) at hd
  rw [freeDimensions] at hd
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hd
  let x := 1+i
  change ds ∈ (if subsetMask [6,8] &&& (subsetMask [6,8] <<< x) = 0 then _ else []) at h
  split at h
  next hx =>
    obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp h
    change rest ∈ freeDimensions 3 (x+1) (94-x) (subsetMask [x,6,8]) at hrest
    rw [freeDimensions] at hrest
    obtain ⟨j,hj,hs⟩ := List.mem_flatMap.mp hrest
    let y := x+1+j
    change rest ∈ (if subsetMask [x,6,8] &&& (subsetMask [x,6,8] <<< y) = 0 then _ else []) at hs
    split at hs
    next hy =>
      obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hs
      change tail ∈ suffixes68 x y at htail
      have hi' := List.mem_range.mp hi
      change i < 23 at hi'
      have hj' := List.mem_range.mp hj
      change j < (94-x)/3+1-(x+1) at hj'
      have hxy : x < y := by dsimp [y]; omega
      have hbudget : 3*y ≤ 94-x := by dsimp [y]; omega
      have hbatch := batches68_checked x (y/4) (List.mem_range.mpr (by dsimp [x]; omega))
        (List.mem_range.mpr (by omega)) (by dsimp [x]; omega)
      simp only [batch68, extendible68, hx, beq_self_eq_true, Bool.not_true, Bool.false_or] at hbatch
      have hrow := List.all_eq_true.mp hbatch (y%4) (List.mem_range.mpr (by omega))
      have he : 4*(y/4)+y%4 = y := by omega
      simp [he, hxy, hbudget, hy] at hrow
      have hall := List.all_eq_true.mp (List.all_eq_true.mp hrow tail htail) t ht
      let box := subsetMask ((x :: y :: tail) ++ [6,8]) <<< t
      change (!(obstructs box 8 26 || obstructs box 6 26)) = true at hrun
      change (obstructs box 8 26 || obstructs box 6 26 || !(admits68 _)) = true at hall
      change admits68 (x :: y :: tail,t) = false
      revert hall hrun
      cases obstructs box 8 26 <;> cases obstructs box 6 26 <;> simp
    next => simp at hs
  next => simp at h

private def block (ds : List ℕ) (a : ℕ) := zshift (zSS (ds.map Int.ofNat)) a

/-- Removing a nodup translated block by XOR leaves exactly the remaining
multiset, and its translation was a marked start in the original mask. -/
private theorem peel_block {ds : List ℕ} {a m : ℕ} {rest : Multiset ℤ}
    (hn : (block ds a + rest).Nodup)
    (hm : ∀ i : ℕ, m.testBit i = true ↔ (i : ℤ) ∈ block ds a + rest) :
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
    change _ ↔ (i : ℤ) ∈ block ds a at hbit
    rw [Nat.testBit_xor]
    by_cases h : (i : ℤ) ∈ block ds a
    · have hm' := (hm i).mpr (Multiset.mem_add.mpr (.inl h))
      simp [hm', hbit.mpr h, Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2 h]
    · have hbit' := Bool.eq_false_iff.mpr (fun hb => h (hbit.mp hb))
      simp [hbit', hm, Multiset.mem_add, h]

/-- In this orientation the actual core and octets provide starts in
successively smaller masks, contradicting the projected coverage check. -/
theorem interval68_excluded (c : GaugeCoordinates) (hu : c.u = 6) (hd : c.d1 = 8)
    (hv : 0 ≤ c.v) (hw : 0 ≤ c.w) (hd₂ : 0 ≤ c.d2) (hd₃ : 0 ≤ c.d3) (ht : 0 ≤ c.t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) : False := by
  obtain ⟨row,hr,hp,ht'⟩ := projectedBoxes_coverage c (u := 6) (d := 8)
    hu hd hv hw hd₂ hd₃ ht hi
  obtain ⟨v,hv',hvc⟩ := List.mem_map.mp (hp.mem_iff.mp (show c.v ∈ _ by simp))
  obtain ⟨d₂,hd₂',hd₂c⟩ := List.mem_map.mp (hp.mem_iff.mp (show c.d2 ∈ _ by simp))
  have hbox : coordinateBox c = block (row.1 ++ [6,8]) row.2 := by
    rw [coordinateBox, zSS_perm (projected_full_roles c row.1 hp (u := 6) (d := 8) hu hd), ht']
    simp [block]
  let core := zSS [c.v,c.u,c.d1,c.d2]
  let left := zSS [c.v,c.u,c.d1]
  let right := zSS [c.u,c.d1,c.d2]
  let full := (Multiset.range 109).map Int.ofNat
  have hpart : coordinateBox c + (zshift core c.A1 + (zshift left (c.A1+c.q) +
      (zshift right c.A2 + smallRemainderBlocks c))) = full := by
    unfold full
    rw [← hi, coordinateWeights, coordinateRemainder_blocks]
    unfold largeRemainderBlocks core left right
    ac_rfl
  have anchors (z : ℤ) (hz : z ∈ full) := Multiset.mem_map.mp hz
  obtain ⟨a,ha,he₁⟩ := anchors c.A1 (by rw [← hpart]; simp [core,zshift,zSS,zbranch])
  obtain ⟨b,hb,he₂⟩ := anchors (c.A1+c.q) (by rw [← hpart]; simp [left,zshift,zSS,zbranch])
  obtain ⟨e,_,he₃⟩ := anchors c.A2 (by rw [← hpart]; simp [right,zshift,zSS,zbranch])
  have hc : zshift core c.A1 = block [6,8,v,d₂] a := by
    rw [← he₁, block]; congr 1
    apply zSS_perm
    simpa [hu,hd,←hvc,←hd₂c] using
      (List.perm_middle (l₁ := [6,8]) (a := (v : ℤ)) (l₂ := [d₂])).symm
  have hl : zshift left (c.A1+c.q) = block [6,8,v] b := by
    rw [← he₂, block]; congr 1
    apply zSS_perm
    simpa [hu,hd,←hvc] using
      (List.perm_middle (l₁ := [6,8]) (a := (v : ℤ)) (l₂ := [])).symm
  have hrr : zshift right c.A2 = block [6,8,d₂] e := by
    simp [right,block,hu,hd,←hd₂c,←he₃]
  rw [hbox,hc,hl,hrr] at hpart
  have hn := (Multiset.nodup_range 109).map Int.ofNat_injective
  change full.Nodup at hn
  rw [← hpart] at hn
  have hm (i : ℕ) : (2^109-1).testBit i = true ↔ (i : ℤ) ∈ full := by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · intro h
      exact Multiset.mem_map.mpr ⟨i,Multiset.mem_range.mpr h,rfl⟩
    · intro h
      obtain ⟨j,hj,he⟩ := Multiset.mem_map.mp h
      exact Int.ofNat_inj.mp he ▸ Multiset.mem_range.mp hj
  simp_rw [← hpart] at hm
  obtain ⟨_, m₁⟩ := peel_block hn hm
  have hn₁ := (Multiset.nodup_add.mp hn).2.1
  obtain ⟨s₁, m₂⟩ := peel_block hn₁ m₁
  have hn₂ := (Multiset.nodup_add.mp hn₁).2.1
  obtain ⟨s₂, m₃⟩ := peel_block hn₂ m₂
  obtain ⟨s₃, _⟩ := peel_block (Multiset.nodup_add.mp hn₂).2.1 m₃
  have hne : v ≠ d₂ := by
    intro eq
    have nd := (Multiset.nodup_add.mp hn₁).1
    change (zshift (zSS _) _).Nodup at nd
    have hcore := Multiset.Nodup.of_map _ nd
    change (zbranch (zbranch (zbranch (zSS [↑d₂]) (↑v)) 8) 6).Nodup at hcore
    have hdup := (Multiset.nodup_add.mp (Multiset.nodup_add.mp
      (Multiset.nodup_add.mp hcore).1).1).2.2
    have mem : (d₂ : ℤ) ∈ zSS [↑d₂] := by simp [zSS,zbranch,zshift]
    exact Multiset.disjoint_left.mp hdup mem (by simp [eq,zSS,zbranch,zshift])
  have hab : admits68 row = true :=
    List.any_eq_true.mpr ⟨v,hv',List.any_eq_true.mpr ⟨d₂,hd₂',
      Bool.and_eq_true_iff.mpr ⟨by simpa using hne, places68_of_starts
        (Multiset.mem_range.mp ha) (Multiset.mem_range.mp hb) s₁ s₂ s₃⟩⟩⟩
  simp [projected68_no_placement hr] at hab

end ScholzBrauer.Clift109
