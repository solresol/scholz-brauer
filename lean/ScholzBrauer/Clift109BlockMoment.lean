import ScholzBrauer.Clift109BlockMasks

namespace ScholzBrauer.Clift109

/-- Place the core and both octets into successive complements. Their starts
determine seven times the remaining singleton by the first moment. -/
def blockMomentTest (u v w d e f t : ℕ) : Bool :=
  let points := (2^109-1) ^^^ (subsetMask [f,e,d,w,v,u] <<< t)
  let total : ℤ := 5886 - 64*(t : ℤ) - 32*(u+v+w+d+e+f : ℕ)
  let core := [v,u,d,e]
  let left := [u,d,e]
  let right := [v,u,d]
  anyBlockStart (fun a =>
    let rest := points ^^^ (subsetMask core <<< a)
    anyBlockStart (fun x =>
      let rest' := rest ^^^ (subsetMask left <<< x)
      anyBlockStart (fun y =>
        let seven := total - 18*(a : ℤ) - 19*(u+d : ℕ) - 14*(v+e : ℕ) - 10*(x+y : ℕ)
        seven ≥ 0 && seven % 7 == 0 &&
          (rest' ^^^ (subsetMask right <<< y)).testBit (seven / 7).toNat)
        109 (blockStarts rest' right) 0)
      109 (blockStarts rest left) 0)
    109 (blockStarts points core) 0

private theorem box_sum (c : GaugeCoordinates) :
    (coordinateBox c).sum = 64*c.t + 32*(c.u+c.v+c.w+c.d1+c.d2+c.d3) := by
  simp [coordinateBox, zSS, zbranch, zshift]
  ring

/-- Every normalized interval with natural axes and translation passes the
mask test, including the membership test for its actual signed singleton. -/
theorem blockMomentTest_complete (u v w d e f t : ℕ) (p q a x z : ℤ)
    (hi : coordinateWeights ⟨u,v,w,d,e,f,t,p,q,a,x,z⟩ = (Multiset.range 109).map Int.ofNat) :
    blockMomentTest u v w d e f t = true := by
  let c : GaugeCoordinates := ⟨u,v,w,d,e,f,t,p,q,a,x,z⟩
  let full := (Multiset.range 109).map Int.ofNat
  have part : coordinateBox c + (zshift (zSS [c.v,c.u,c.d1,c.d2]) a +
      (zshift (zSS [c.u,c.d1,c.d2]) x +
        (zshift (zSS [c.v,c.u,c.d1]) (a+q) + smallRemainderBlocks c))) = full := by
    unfold full
    rw [← hi, coordinateWeights, coordinateRemainder_blocks, largeRemainderBlocks]
    dsimp only [c]
    ac_rfl
  have origin (ds : List ℤ) : (0 : ℤ) ∈ zSS ds := by
    induction ds with
    | nil => simp [zSS]
    | cons b bs ih => exact Multiset.mem_add.mpr (.inl ih)
  have start (ds : List ℤ) (i : ℤ) : i ∈ zshift (zSS ds) i :=
    Multiset.mem_map.mpr ⟨0,origin ds,zero_add i⟩
  obtain ⟨a',ha,ea⟩ := Multiset.mem_map.mp (show a ∈ full by rw [← part]; simp [start])
  obtain ⟨x',hx,ex⟩ := Multiset.mem_map.mp (show x ∈ full by rw [← part]; simp [start])
  obtain ⟨y',hy,ey⟩ := Multiset.mem_map.mp (show a+q ∈ full by rw [← part]; simp [start])
  have sing : z+p ∈ smallRemainderBlocks c := by simp [smallRemainderBlocks,c]
  obtain ⟨s,_,es⟩ := Multiset.mem_map.mp (show z+p ∈ full by rw [← part]; simp [sing])
  change (a' : ℤ) = a at ea
  change (x' : ℤ) = x at ex
  change (y' : ℤ) = a+q at ey
  change (s : ℤ) = z+p at es
  have sumFull : full.sum = 5886 := by decide +kernel
  have totals := congrArg Multiset.sum hi
  change (coordinateBox c + coordinateRemainder c).sum = full.sum at totals
  rw [Multiset.sum_add, box_sum, sumFull] at totals
  have moment := remainder_octet_moment c
  simp only [octetMoment,c] at moment totals
  have hseven : (5886 - 64*(t : ℤ) - 32*(u+v+w+d+e+f : ℕ) - 18*(a' : ℤ) -
      19*(u+d : ℕ) - 14*(v+e : ℕ) - 10*(x'+y' : ℕ)) = 7*(s : ℤ) := by
    push_cast
    omega
  have hblocks : natShiftBlock [f,e,d,w,v,u] t + (natShiftBlock [v,u,d,e] a' +
      (natShiftBlock [u,d,e] x' + (natShiftBlock [v,u,d] y' + smallRemainderBlocks c))) = full := by
    simpa only [natShiftBlock, coordinateBox, c, List.map_cons, List.map_nil, ea, ex, ey] using part
  have nd := (Multiset.nodup_range 109).map Int.ofNat_injective
  change full.Nodup at nd
  have bits (i : ℕ) : (2^109-1).testBit i = true ↔ (i : ℤ) ∈ full := by
    exact fullIntervalMask_bit i
  rw [← hblocks] at nd
  simp_rw [← hblocks] at bits
  obtain ⟨_, m₁⟩ := peel_block nd bits
  have nd₁ := (Multiset.nodup_add.mp nd).2.1
  obtain ⟨ha',m₂⟩ := peel_block nd₁ m₁
  have nd₂ := (Multiset.nodup_add.mp nd₁).2.1
  obtain ⟨hx',m₃⟩ := peel_block nd₂ m₂
  obtain ⟨hy',m₄⟩ := peel_block (Multiset.nodup_add.mp nd₂).2.1 m₃
  unfold blockMomentTest
  apply anyBlockStart_complete (Multiset.mem_range.mp ha) ha'
  simp only [Nat.zero_add]
  apply anyBlockStart_complete (Multiset.mem_range.mp hx) hx'
  simp only [Nat.zero_add]
  apply anyBlockStart_complete (Multiset.mem_range.mp hy) hy'
  simp only [Nat.zero_add, hseven]
  have hs := (m₄ s).mpr (es ▸ sing)
  simpa using hs

end ScholzBrauer.Clift109
