import ScholzBrauer.Clift109OuterBoxes
import ScholzBrauer.Clift109TranslatedExceptions

namespace ScholzBrauer.Clift109
open CliftLabelling

/-- Bit support of the subset sums, irrespective of their multiplicities. -/
def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := subsetMask ds; m ||| (m <<< d)

theorem subsetMask_bit (ds : List ℕ) (i : ℕ) :
    (subsetMask ds).testBit i = true ↔ i ∈ subsetSums ds := by
  induction ds generalizing i with
  | nil => simp only [subsetMask, subsetSums, Nat.testBit_one_eq_true_iff_self_eq_zero, Multiset.mem_singleton]
  | cons d ds ih =>
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, subsetSums, Multiset.mem_add, shift,
      Multiset.mem_map]
    constructor
    · rintro (h | ⟨hle, h⟩)
      · exact .inl h
      · exact .inr ⟨i-d, h, by omega⟩
    · rintro (h | ⟨a,h,rfl⟩)
      · exact .inl h
      · exact .inr ⟨by omega, by simpa using h⟩

private theorem disjointMask_of_nodup (d : ℕ) (ds : List ℕ) (hn : (subsetSums (d :: ds)).Nodup) :
    subsetMask ds &&& (subsetMask ds <<< d) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    subsetMask_bit] at h
  obtain ⟨hi, hle, hj⟩ := h
  exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2 hi (Multiset.mem_map.mpr ⟨i-d, hj, by omega⟩)

/-- Extend the support of fixed dimensions by sorted free dimensions. A
collision rejects the entire prefix before the remaining roles are explored. -/
def freeDimensions : ℕ → ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _, _ => [[]]
  | n+1, lower, budget, mask =>
    (List.range (budget / (n+1) + 1 - lower)).flatMap fun i =>
      let d := lower + i
      let shifted := mask <<< d
      if mask &&& shifted = 0 then
        (freeDimensions n (d+1) (budget-d) (mask ||| shifted)).map (d :: ·)
      else []

theorem freeDimensions_complete (fixed ds : List ℕ) (lower budget : ℕ)
    (hp : ∀ d ∈ ds, lower ≤ d) (hs : ds.Pairwise (· < ·)) (hb : ds.sum ≤ budget)
    (hn : (subsetSums (ds.reverse ++ fixed)).Nodup) :
    ds ∈ freeDimensions ds.length lower budget (subsetMask fixed) := by
  induction ds generalizing fixed lower budget with
  | nil => simp [freeDimensions]
  | cons d ds ih =>
    obtain ⟨hd,hs⟩ := List.pairwise_cons.mp hs
    have hmul := length_mul_le_sum d (d :: ds) (by simpa using fun x h => (hd x h).le)
    have hdiv := (Nat.le_div_iff_mul_le (by omega : 0 < ds.length+1)).mpr (hmul.trans hb)
    have hl := hp d (by simp)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hn
    have hnd := Multiset.nodup_of_le (subsetSums_sublist
      (List.sublist_append_right ds.reverse (d :: fixed))) hn
    have ht := ih (d :: fixed) (d+1) (budget-d) hd hs (by simp only [List.sum_cons] at hb; omega) hn
    apply List.mem_flatMap.mpr
    refine ⟨d-lower, List.mem_range.mpr (by omega), ?_⟩
    simp only [show lower + (d-lower) = d by omega, disjointMask_of_nodup _ _ hnd, if_true]
    exact List.mem_map.mpr ⟨ds, ht, rfl⟩

def projectedDimensions (u d : ℕ) := freeDimensions 4 1 (108 - (u+d)) (subsetMask [u,d])

def projected827Dimensions := projectedDimensions 8 27

/-- Sorted free dimensions and the shared translation. -/
def packingBoxes (u d : ℕ) : List (List ℕ × ℕ) :=
  (projectedDimensions u d).flatMap fun ds => (List.range (109 - (u+d) - ds.sum)).map (ds, ·)

def packing827Boxes := packingBoxes 8 27

/-- Greedily select the first point of every remaining run, and remove it and
its successor. Stop early when no points remain.
Sound rejection below checks the resulting independent set directly. -/
private def alternatingPoints (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m =>
    if m = 0 then 0 else
    let starts := m ^^^ (m &&& (m <<< d))
    let covered := m &&& (starts ||| (starts <<< d))
    starts ||| alternatingPoints d n (m ^^^ covered)

/-- Removing a set bit strictly decreases the number of occupied positions. -/
private def hasBits : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, m => m != 0 && hasBits k (m &&& (m-1))

private def marked (width m : ℕ) := (Finset.range width).filter (fun i => m.testBit i = true)

private theorem hasBits_sound (k width m : ℕ) (hm : m < 2^width)
    (h : hasBits k m = true) : k ≤ (marked width m).card := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    simp only [hasBits, Bool.and_eq_true, bne_iff_ne] at h
    let m' := m &&& (m-1)
    have hle : m' ≤ m := Nat.and_le_left
    have hlt : m' < m := lt_of_le_of_lt Nat.and_le_right (by omega : m-1 < m)
    have hsub : marked width m' ⊆ marked width m := by
      intro i hi
      obtain ⟨hi,hbit⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi, (Bool.and_eq_true_iff.mp
        ((Nat.testBit_and ..) ▸ hbit)).1⟩
    have hstrict : marked width m' ⊂ marked width m := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro he
      apply hlt.ne
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < width
      · apply Bool.eq_iff_iff.mpr
        have hmem := Finset.ext_iff.mp he i
        simpa [marked,hi] using hmem
      · have hi' : m < 2^i := hm.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow (hle.trans_lt hi'), Nat.testBit_lt_two_pow hi']
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih m' (hle.trans_lt hm) h.2)
      (Finset.card_lt_card hstrict))

/-- At a positive step, a run in 0..108 has length at most ⌊108/d⌋ + 1.
Each round consumes its first two points (one for a singleton). -/
private def complementPoints (box d : ℕ) : ℕ :=
  alternatingPoints d (108 / d / 2 + 1) ((2^109-1) ^^^ ((2^109-1) &&& box))

/-- Check an independent set larger than the residual capacity in 0..108. -/
def obstructs (box d capacity : ℕ) : Bool :=
  let pts := complementPoints box d
  pts < 2^109 && pts &&& box == 0 && pts &&& (pts <<< d) == 0 && hasBits (capacity+1) pts

def projectedBoxes (u d : ℕ) : List (List ℕ × ℕ) :=
  (packingBoxes u d).filter fun (ds,t) =>
    let box := subsetMask (ds ++ [u,d]) <<< t
    !(obstructs box d 26 || obstructs box u 26)

def projected827Boxes := projectedBoxes 8 27

private theorem zSS_nat (ds : List ℕ) :
    zSS (ds.map Int.ofNat) = (subsetSums ds).map Int.ofNat := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [zSS, zbranch, ih, subsetSums, shift, zshift, Multiset.map_map,
      Nat.cast_add]

theorem translatedMask_bit (ds : List ℕ) (t i : ℕ) :
    (subsetMask ds <<< t).testBit i = true ↔
      (i : ℤ) ∈ zshift (zSS (ds.map Int.ofNat)) t := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, subsetMask_bit, zSS_nat]
  simp only [zshift, Multiset.mem_map]
  constructor
  · rintro ⟨hle, h⟩
    exact ⟨((i-t : ℕ) : ℤ), ⟨i-t, h, rfl⟩, by omega⟩
  · rintro ⟨_, ⟨j,hj,rfl⟩, he⟩
    change (j : ℤ) + t = i at he
    have he' : j+t = i := by omega
    exact ⟨by omega, by simpa [← he'] using hj⟩

private theorem disjoint_bits {a b : ℕ} (h : a &&& b = 0) (i : ℕ) :
    a.testBit i = true → b.testBit i ≠ true := by
  intro ha hb
  have hh := congrArg (fun n : ℕ => n.testBit i) h
  simp [Nat.testBit_and, ha, hb] at hh

/-- An independent set outside the occupied weights can use at most one
point per translated pair, plus one per remaining exception. -/
theorem obstruction_impossible (box d capacity : ℕ) (occupied a e : Multiset ℤ)
    (hmask : ∀ i : ℕ, (i : ℤ) ∈ occupied → box.testBit i = true)
    (hcap : a.card + e.card ≤ capacity)
    (hi : occupied + (zbranch a d + e) = (Multiset.range 109).map Int.ofNat) :
    obstructs box d capacity = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  let pts := complementPoints box d
  change (decide (pts < 2^109) && (pts &&& box == 0) &&
    (pts &&& (pts <<< d) == 0) && hasBits (capacity+1) pts) = true at bad
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at bad
  obtain ⟨⟨⟨hwidth, hout⟩, hind⟩, hmany⟩ := bad
  let P := fun x : ℤ => 0 ≤ x ∧ pts.testBit x.toNat = true
  have hsep (x : ℤ) (hx : P (x+d)) : ¬ P x := by
    rintro ⟨hx0,hx1⟩
    have hi' : (x+d).toNat = x.toNat + d := by omega
    have hn := disjoint_bits hind _ hx.2
    apply hn
    simp [Nat.testBit_shiftLeft, hi', hx1]
  have hshift : (zshift a d).filter P = (a.filter (fun x => P (x+d))).map (· + (d : ℤ)) :=
    Multiset.filter_map ..
  have hle : a.filter (fun x => P (x+d)) ≤ a.filter (fun x => ¬ P x) :=
    Multiset.monotone_filter_right _ (fun x => hsep x)
  have hpair : ((zbranch a d + e).filter P).card ≤ capacity := by
    simp only [zbranch, Multiset.filter_add, hshift, Multiset.card_add, Multiset.card_map]
    have he' := Multiset.card_le_card (Multiset.filter_le P e)
    have ha' := congrArg Multiset.card (Multiset.filter_add_not P a)
    simp only [Multiset.card_add] at ha'
    have := Multiset.card_le_card hle
    omega
  let marks := (marked 109 pts).val.map Int.ofNat
  have hmarks : marks ≤ (zbranch a d + e).filter P := by
    apply (Multiset.le_iff_subset ((marked 109 pts).nodup.map Int.ofNat_injective)).mpr
    intro x hx
    obtain ⟨i, hi', rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨hi', hbit⟩ := Finset.mem_filter.mp hi'
    have hi'' := Finset.mem_range.mp hi'
    have hr : (i : ℤ) ∈ (Multiset.range 109).map Int.ofNat :=
      Multiset.mem_map.mpr ⟨i, Multiset.mem_range.mpr hi'', rfl⟩
    rw [← hi, Multiset.mem_add] at hr
    have hnb := disjoint_bits hout i hbit
    exact Multiset.mem_filter.mpr ⟨hr.resolve_left (fun h => hnb (hmask i h)),
      Int.natCast_nonneg _, by simpa using hbit⟩
  have hsize := (Multiset.card_le_card hmarks).trans hpair
  change ((marked 109 pts).val.map Int.ofNat).card ≤ capacity at hsize
  rw [Multiset.card_map] at hsize
  exact (Nat.not_succ_le_self capacity) ((hasBits_sound (capacity+1) 109 pts hwidth hmany).trans hsize)

/-- The surviving rows list the four free dimensions in increasing order. -/
def sparse827ProjectedRows : List (List ℕ × ℕ) :=
  [([1, 5, 10, 48], 1),
   ([1, 5, 10, 48], 2),
   ([1, 5, 10, 48], 3),
   ([1, 5, 10, 48], 4),
   ([1, 5, 10, 48], 5),
   ([1, 5, 10, 48], 6),
   ([1, 5, 10, 48], 7),
   ([1, 5, 10, 48], 8),
   ([1, 5, 11, 48], 0),
   ([1, 5, 11, 48], 1),
   ([1, 5, 11, 48], 2),
   ([1, 5, 11, 48], 6),
   ([1, 5, 11, 48], 7),
   ([1, 5, 11, 48], 8),
   ([1, 5, 11, 54], 0),
   ([1, 5, 11, 54], 1),
   ([1, 5, 11, 54], 2),
   ([1, 6, 11, 48], 0),
   ([1, 6, 11, 48], 1),
   ([1, 6, 11, 48], 2),
   ([1, 6, 11, 48], 5),
   ([1, 6, 11, 48], 6),
   ([1, 6, 11, 48], 7)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem packing827_counts :
    projected827Dimensions.length = 423 ∧ packing827Boxes.length = 2824 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem projected827_checked : projected827Boxes = sparse827ProjectedRows := by
  decide +kernel

theorem projected827_role_counts :
    sparse827ProjectedRows.length = 23 ∧ sparse827ProjectedRows.Nodup ∧
    ∀ row ∈ sparse827ProjectedRows,
      row.1.permutations.length = 24 ∧ row.1.permutations.Nodup := by
  simp only [List.length_permutations, List.nodup_permutations_iff]
  decide +kernel

theorem projected_full_roles (c : GaugeCoordinates) (ds : List ℕ)
    (hp : [c.d3,c.d2,c.w,c.v].Perm (ds.map Int.ofNat)) {u d : ℤ} (hu : c.u = u) (hd : c.d1 = d) :
    [c.d3,c.d2,c.d1,c.w,c.v,c.u].Perm (ds.map Int.ofNat ++ [u,d]) := by
  rw [hu, hd]
  exact (((List.perm_append_singleton d [c.w,c.v,u]).symm.cons c.d2).cons c.d3).trans
    (hp.append_right [u,d])

/-- Every actual interval tuple reaches a projected row with its free roles preserved. -/
theorem projectedBoxes_coverage (c : GaugeCoordinates) {u d : ℕ} (hu : c.u = u) (hd : c.d1 = d)
    (hv : 0 ≤ c.v) (hw : 0 ≤ c.w) (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ row ∈ projectedBoxes u d, [c.d3, c.d2, c.w, c.v].Perm (row.1.map Int.ofNat) ∧
      c.t = (row.2 : ℤ) := by
  let free := [c.d3.toNat, c.d2.toNat, c.w.toNat, c.v.toNat]
  let ds := free.mergeSort (· ≤ ·)
  let t := c.t.toNat
  have hp : free.Perm ds := (List.mergeSort_perm ..).symm
  have hroles : [c.d3, c.d2, c.w, c.v].Perm (ds.map Int.ofNat) := by
    simpa [free, hv, hw, hd2, hd3] using hp.map Int.ofNat
  have ht' : (t : ℤ) = c.t := Int.toNat_of_nonneg ht
  have hbox : coordinateBox c = zshift (zSS ((ds ++ [u,d]).map Int.ofNat)) t := by
    rw [coordinateBox, ht', hu, hd]
    congr 1
    apply zSS_perm
    rw [List.map_append]
    simpa only [hu,hd] using projected_full_roles c ds hroles hu hd
  have hboxle : coordinateBox c ≤ (Multiset.range 109).map Int.ofNat := by
    rw [← hi]
    exact Multiset.le_add_right _ _
  have hnd := Multiset.nodup_of_le hboxle ((Multiset.nodup_range 109).map Int.ofNat_injective)
  rw [hbox, zSS_nat] at hnd hboxle
  have hds := Multiset.Nodup.of_map Int.ofNat (Multiset.Nodup.of_map _ hnd)
  have hmax : (((ds ++ [u,d]).sum + t : ℕ) : ℤ) ∈ (Multiset.range 109).map Int.ofNat := by
    apply Multiset.mem_of_le hboxle
    exact Multiset.mem_map.mpr ⟨_, Multiset.mem_map.mpr ⟨_, sum_mem_subsetSums _, rfl⟩,
      by simp⟩
  obtain ⟨j, hj, he⟩ := Multiset.mem_map.mp hmax
  have hj' := Multiset.mem_range.mp hj
  have hsum : ds.sum + t + u + d ≤ 108 := by
    change (j : ℤ) = (((ds ++ [u,d]).sum + t : ℕ) : ℤ) at he
    apply Int.ofNat_inj.mp at he
    simp only [List.sum_append, List.sum_cons, List.sum_nil] at he
    omega
  have hpos := positive_of_subsetSums_nodup _ hds
  have hnodup := (List.nodup_append.mp (nodup_of_subsetSums_nodup _ hds)).1
  have hs : ds.Pairwise (· < ·) := ((List.pairwise_mergeSort' (· ≤ ·) free).and hnodup).imp
    (fun h => lt_of_le_of_ne h.1 h.2)
  have hn' : (subsetSums (ds.reverse ++ [u,d])).Nodup := by
    rw [subsetSums_perm ((List.reverse_perm ds).append_right [u,d])]
    exact hds
  have hdim := freeDimensions_complete [u,d] ds 1 (108 - (u+d))
    (fun x hx => hpos x (List.mem_append_left _ hx)) hs (by omega) hn'
  have hlen : ds.length = 4 := hp.length_eq.symm
  rw [hlen] at hdim
  have hpack : (ds,t) ∈ packingBoxes u d := List.mem_flatMap.mpr
    ⟨_, hdim, List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩⟩
  rw [coordinateWeights, hbox] at hi
  let box := zshift (zSS ((ds ++ [u,d]).map Int.ofNat)) t
  have hm (i : ℕ) (h : (i : ℤ) ∈ box) := (translatedMask_bit (ds ++ [u,d]) t i).mpr h
  have h1 := obstruction_impossible _ d 26 box (sinkHalf c) (sinkExceptions c) hm
    (by rw [card_sinkHalf, card_sinkExceptions]) (by rwa [remainder_sink_factor, hd] at hi)
  have h2 := obstruction_impossible _ u 26 box (sourceHalf c) (zshift (rem5 c) c.A3) hm
    (by rw [card_sourceHalf, card_sourceExceptions]) (by rwa [remainder_source_factor, hu] at hi)
  exact ⟨(ds,t), List.mem_filter.mpr ⟨hpack, by simp [h1,h2]⟩, hroles, ht'.symm⟩

theorem projected827_full_roles (c : GaugeCoordinates) (ds : List ℕ)
    (hp : [c.d3,c.d2,c.w,c.v].Perm (ds.map Int.ofNat)) (hu : c.u = 8) (hd : c.d1 = 27) :
    [c.d3,c.d2,c.d1,c.w,c.v,c.u].Perm (ds.map Int.ofNat ++ [8,27]) := projected_full_roles c ds hp hu hd

/-- Every interval tuple with nonnegative box coordinates at (8,27) reaches
a projected row. The permutation records the actual assignment of all four
free roles, which need not occur in sorted order. -/
theorem projected827_coverage (c : GaugeCoordinates) (hu : c.u = 8) (hd : c.d1 = 27)
    (hv : 0 ≤ c.v) (hw : 0 ≤ c.w) (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    ∃ row ∈ projected827Boxes, [c.d3, c.d2, c.w, c.v].Perm (row.1.map Int.ofNat) ∧
      c.t = (row.2 : ℤ) := by
  exact projectedBoxes_coverage c (u := 8) (d := 27) hu hd hv hw hd2 hd3 ht hi

/-- The minimum coordinates of every original budget-108 labelling satisfy
the nonnegativity and interval hypotheses of the projected classification. -/
theorem projected827_of_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1 + s.2) + B s.2 * 2 ^ b (s.1 + s.2) = B (s.1 + s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1 + s.2) ≤ cap s.1 ∧ b (s.1 + s.2) ≤ cap s.2)
    (h109 : B 109 = 2 ^ 109 - 1)
    (hbudget : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    let c := minimumCoordinates (fun i => a i) (fun i => b i)
    c.u = 8 → c.d1 = 27 → ∃ row ∈ projected827Boxes,
      [c.d3, c.d2, c.w, c.v].Perm (row.1.map Int.ofNat) ∧ c.t = (row.2 : ℤ) := by
  intro c hu hd
  apply projected827_coverage c hu hd (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) _ (normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hbudget)
  dsimp [c, minimumCoordinates]
  positivity

end ScholzBrauer.Clift109
