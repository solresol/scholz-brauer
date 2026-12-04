import ScholzBrauer.Clift109Projected827
import ScholzBrauer.Clift109Isolated

namespace ScholzBrauer.Clift109

private abbrev Placement := ℤ × ℤ × ℤ

/-- Invert the signed digit at a proposed singleton. Its magnitude is
4^(z % 27), so at most five representatives lie in 0..108. -/
private def singletonDigits (target : ℤ) : List ℤ :=
  let m := target.natAbs
  if m &&& (m-1) != 0 then [] else
    let r : ℤ := (m.log2 / 2 : ℕ)
    [r,r+27,r+54,r+81,r+108].filter (fun z => z < 109 && alternatingDigit 27 z == target)

private theorem singletonDigits_complete : ∀ z ∈ sinkPositionRange,
    z ∈ singletonDigits (alternatingDigit 27 z) := by decide +kernel

private theorem target827 : alternatingTarget 27 = 1 := by decide +kernel

private def edge827 (s : ℤ) := alternatingEdge 27 8 s

/-- The signed fingerprint only depends on the rectangle step and starts.
Enumerate it once for each step, before testing any of the projected boxes. -/
private def fingerprints827 (v : ℤ) : List Placement :=
  let pairs := (sinkPositionRange.filter (fun s => s+8 < 109)).map (fun s => (s, edge827 s))
  (sinkPositionRange.filter (fun r => r+8+v < 109)).flatMap fun r =>
    let target := 1 - edge827 r - edge827 (r+v)
    pairs.flatMap fun (s,score) => (singletonDigits (target-score)).map (r,s,·)

private def exceptions827 (v : ℤ) (p : Placement) : List ℤ :=
  let (r,s,z) := p
  [r,r+8,r+v,r+8+v,s,s+8,z]

private theorem exceptions827_actual (c : GaugeCoordinates) (hu : c.u = 8) :
    sinkExceptions c = (exceptions827 c.v (c.A1+c.p,c.A2+c.p,c.A3+c.p) : Multiset ℤ) := by
  rw [sinkExceptions_eq_placed]
  simp [exceptions827, placedSinkExceptions, zbranch, zshift, hu, ← Multiset.cons_coe, ← Multiset.singleton_add,
    add_assoc]

private theorem actual_fingerprint827 (c : GaugeCoordinates) (hu : c.u = 8) (hd : c.d1 = 27)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    (c.A1+c.p,c.A2+c.p,c.A3+c.p) ∈ fingerprints827 c.v := by
  let r := c.A1+c.p
  let s := c.A2+c.p
  let z := c.A3+c.p
  have he := exceptions827_actual c hu
  have hle : sinkExceptions c ≤ (Multiset.range 109).map Int.ofNat := by
    rw [← hi, coordinateWeights, remainder_sink_factor]
    exact (Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _)
  have mem (x : ℤ) (hx : x ∈ exceptions827 c.v (r,s,z)) : x ∈ sinkPositionRange := by
    apply Multiset.mem_of_le hle
    rwa [he]
  have bound (x : ℤ) (hx : x ∈ sinkPositionRange) : x < 109 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact Int.ofNat_lt.mpr (List.mem_range.mp hi)
  have hr := mem r (by simp [exceptions827])
  have hs := mem s (by simp [exceptions827])
  have hz := mem z (by simp [exceptions827])
  have hrv := bound _ (mem (r+8+c.v) (by simp [exceptions827]))
  have hsu := bound _ (mem (s+8) (by simp [exceptions827]))
  have hf := interval_sink_position_fingerprint c (by omega) hi
  rw [hd, he, target827] at hf
  change alternatingSum 27 (exceptions827 c.v (r,s,z) : Multiset ℤ) = 1 at hf
  have hkey : alternatingDigit 27 z = 1 - edge827 r - edge827 (r+c.v) - edge827 s := by
    simp only [exceptions827, alternatingSum, ← Multiset.cons_coe, Multiset.coe_nil,
      Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero] at hf
    unfold edge827 alternatingEdge
    rw [show r+c.v+8 = r+8+c.v by omega]
    omega
  apply List.mem_flatMap.mpr
  refine ⟨r, List.mem_filter.mpr ⟨hr, by simpa using hrv⟩, List.mem_flatMap.mpr
    ⟨(s,edge827 s), List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs, by simpa using hsu⟩,rfl⟩,
    List.mem_map.mpr ⟨z, ?_, rfl⟩⟩⟩
  rw [← hkey]
  exact singletonDigits_complete z hz

private def avoidsBox (row : List ℕ × ℕ) (v : ℤ) (p : Placement) : Prop :=
  let xs := exceptions827 v p
  xs.Nodup ∧ ∀ x ∈ xs, (subsetMask (row.1 ++ [8,27]) <<< row.2).testBit x.toNat = false

private instance (row : List ℕ × ℕ) (v : ℤ) (p : Placement) : Decidable (avoidsBox row v p) :=
  inferInstanceAs (Decidable (_ ∧ ∀ x ∈ exceptions827 v p, _))

private def listed827 (row : List ℕ × ℕ) (v : ℤ) (p : Placement) : Prop :=
  (∃ k ∈ sparse827Rows, row.1.map Int.ofNat = [1,5,11,54] ∧ (row.2 : ℤ) = 1 ∧
    v = k.v ∧ p = (k.r,k.s,k.z)) ∨
  (∃ k ∈ isolated827Rows, row.1.map Int.ofNat = [1,k.a,k.b,k.e] ∧ (row.2 : ℤ) = k.t ∧
    v = k.v ∧ p = (k.r,k.s,k.z))

private instance (row : List ℕ × ℕ) (v : ℤ) (p : Placement) : Decidable (listed827 row v p) := by
  unfold listed827
  infer_instance

private def fingerprintCoverage (v : ℤ) : Prop :=
  ∀ p ∈ fingerprints827 v, ∀ row ∈ sparse827ProjectedRows, v ∈ row.1.map Int.ofNat →
    avoidsBox row v p → listed827 row v p

private instance (v : ℤ) : Decidable (fingerprintCoverage v) := by
  unfold fingerprintCoverage
  infer_instance

private def rectangleSteps827 : List ℤ := [1,5,6,10,11,48,54]

private theorem rectangleSteps827_complete : ∀ row ∈ sparse827ProjectedRows,
    ∀ v ∈ row.1.map Int.ofNat, v ∈ rectangleSteps827 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem fingerprintCoverage_checked (v : ℤ) (hv : v ∈ rectangleSteps827) :
    fingerprintCoverage v := by
  simp only [rectangleSteps827, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> as_aux_lemma => decide +kernel

private theorem actual_avoids827 (c : GaugeCoordinates) (row : List ℕ × ℕ)
    (hu : c.u = 8) (hd : c.d1 = 27) (ht : c.t = (row.2 : ℤ))
    (hp : [c.d3,c.d2,c.w,c.v].Perm (row.1.map Int.ofNat))
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) :
    avoidsBox row c.v (c.A1+c.p,c.A2+c.p,c.A3+c.p) := by
  have he := exceptions827_actual c hu
  have hbox : coordinateBox c = zshift (zSS ((row.1 ++ [8,27]).map Int.ofNat)) row.2 := by
    rw [coordinateBox, zSS_perm (projected827_full_roles c row.1 hp hu hd), ht, List.map_append]
    rfl
  rw [coordinateWeights, remainder_sink_factor] at hi
  have hnd := (Multiset.nodup_range 109).map Int.ofNat_injective
  rw [← hi] at hnd
  obtain ⟨_, hrest, hdis⟩ := Multiset.nodup_add.mp hnd
  refine ⟨by simpa only [he] using (Multiset.nodup_add.mp hrest).2.1, ?_⟩
  intro x hx
  have hx' : x ∈ sinkExceptions c := (he ▸ hx)
  have hr := Multiset.mem_add.mpr (Or.inr hx' : x ∈ zbranch (sinkHalf c) c.d1 ∨ _)
  have hx0 : 0 ≤ x := by
    have hmem := hi ▸ (Multiset.mem_add.mpr (Or.inr hr : x ∈ coordinateBox c ∨ _))
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hmem
    exact Int.natCast_nonneg _
  apply Bool.eq_false_iff.mpr
  intro hb
  apply Multiset.disjoint_left.mp hdis _ hr
  rw [hbox, ← Int.toNat_of_nonneg hx0]
  exact (translatedMask_bit _ _ _).mp hb

/-- The 23 projected boxes admit no interval with the prescribed half for
any assignment of the free roles. The 64 isolated and 14 unrestricted-half
certificates cover all remaining signed fingerprints. -/
theorem sparse827_interval_excluded (c : GaugeCoordinates) (hu : c.u = 8) (hd : c.d1 = 27)
    (hv : 0 ≤ c.v) (hw : 0 ≤ c.w) (hd2 : 0 ≤ c.d2) (hd3 : 0 ≤ c.d3) (ht : 0 ≤ c.t) :
    coordinateWeights c ≠ (Multiset.range 109).map Int.ofNat := by
  intro hi
  obtain ⟨row, hrow, hp, ht'⟩ := projected827_coverage c hu hd hv hw hd2 hd3 ht hi
  rw [projected827_checked] at hrow
  have hv' := hp.mem_iff.mp (show c.v ∈ [c.d3,c.d2,c.w,c.v] by simp)
  have key := fingerprintCoverage_checked c.v (rectangleSteps827_complete row hrow c.v hv')
    _ (actual_fingerprint827 c hu hd hi) row hrow hv' (actual_avoids827 c row hu hd ht' hp hi)
  have hfull := projected827_full_roles c row.1 hp hu hd
  rcases key with ⟨k,hk,hds,htk,hv,he⟩ | ⟨k,hk,hds,htk,hv,he⟩
  · rw [hds] at hfull
    obtain ⟨hr,hs,hz⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    exact sparse827_no_interval c k hk (ht'.trans htk) (hfull.trans (by decide)) hu hv hd hr hs hz hi
  · rw [hds] at hfull
    have perm : ([1,k.a,k.b,k.e] ++ [8,27]).Perm [k.e,k.b,k.a,27,8,1] := by
      apply Multiset.coe_eq_coe.mp
      simp only [List.cons_append, List.nil_append, ← Multiset.cons_coe, ← Multiset.singleton_add]
      ac_rfl
    obtain ⟨hr,hs,hz⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    exact isolated827_no_interval c k hk (ht'.trans htk) (hfull.trans perm) hu hv hd hr hs hz hi

/-- Necessary ordered pairs after closing the (8,27) interval branch. -/
def projectedStepPairs := alternatingStepPairs.erase (8,27)

theorem card_projectedStepPairs : projectedStepPairs.card = 277 := by
  rw [projectedStepPairs, Finset.card_erase_of_mem (by decide +kernel), card_alternatingStepPairs]

theorem projected_pairs_of_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1 + s.2) + B s.2 * 2 ^ b (s.1 + s.2) = B (s.1 + s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1 + s.2) ≤ cap s.1 ∧ b (s.1 + s.2) ≤ cap s.2)
    (h109 : B 109 = 2 ^ 109 - 1)
    (hbudget : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    let c := minimumCoordinates (fun i => a i) (fun i => b i)
    (c.u,c.d1) ∈ projectedStepPairs := by
  intro c
  refine Finset.mem_erase.mpr ⟨?_, alternating_pairs_of_budget B a b cap h1 hsteps hcap h109 hbudget⟩
  intro heq
  obtain ⟨hu,hd⟩ := Prod.mk.inj heq
  apply sparse827_interval_excluded c hu hd (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) _ (normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hbudget)
  dsimp [c, minimumCoordinates]
  positivity

end ScholzBrauer.Clift109
