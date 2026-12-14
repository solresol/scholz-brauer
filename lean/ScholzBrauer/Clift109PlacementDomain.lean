import ScholzBrauer.Clift109Placement68
import ScholzBrauer.Clift109EmptyProjections

namespace ScholzBrauer.Clift109

/-- The two octet roles exchange under interval transposition. -/
theorem interval86_excluded (c : GaugeCoordinates) (hu : c.u = 8) (hd : c.d1 = 6)
    (hv : 0 ≤ c.v) (hw : 0 ≤ c.w) (hd₂ : 0 ≤ c.d2) (hd₃ : 0 ≤ c.d3) (ht : 0 ≤ c.t)
    (hi : coordinateWeights c = (Multiset.range 109).map Int.ofNat) : False :=
  interval68_excluded (transposeInterval c) hd hu hd₂ hw hv hd₃ ht
    ((coordinateWeights_transpose c).trans hi)

def largeBlockStepPairs := (containedRectangleStepPairs.erase (6,8)).erase (8,6)

theorem card_largeBlockStepPairs : largeBlockStepPairs.card = 228 := by decide +kernel

theorem large_block_pairs_of_budget (B a b cap : ℕ → ℕ) (h1 : B 1 = 1)
    (hsteps : ∀ s ∈ selectedSteps,
      B s.1 * 2 ^ a (s.1 + s.2) + B s.2 * 2 ^ b (s.1 + s.2) = B (s.1 + s.2))
    (hcap : ∀ s ∈ selectedSteps, a (s.1 + s.2) ≤ cap s.1 ∧ b (s.1 + s.2) ≤ cap s.2)
    (h109 : B 109 = 2 ^ 109 - 1)
    (hbudget : cap 1 + cap 2 + cap 4 + cap 5 + cap 7 + cap 8 + cap 15 +
      cap 23 + cap 28 + cap 51 + cap 58 ≤ 108) :
    let c := minimumCoordinates (fun i => a i) (fun i => b i)
    (c.u,c.d1) ∈ largeBlockStepPairs := by
  intro c
  have hi := normalized_interval_of_budget B a b cap h1 hsteps hcap h109 hbudget
  have ht : 0 ≤ c.t := by dsimp [c,minimumCoordinates]; positivity
  refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,
    contained_rectangle_pairs_of_budget B a b cap h1 hsteps hcap h109 hbudget⟩⟩
  · intro he
    obtain ⟨hu,hd⟩ := Prod.mk.inj he
    exact interval86_excluded c hu hd (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) (abs_nonneg _) ht hi
  · intro he
    obtain ⟨hu,hd⟩ := Prod.mk.inj he
    exact interval68_excluded c hu hd (abs_nonneg _) (abs_nonneg _)
      (abs_nonneg _) (abs_nonneg _) ht hi

def largeBlockRepresentatives :=
  largeBlockStepPairs.image (fun p => (min p.1 p.2, max p.1 p.2))

theorem card_largeBlockRepresentatives : largeBlockRepresentatives.card = 114 := by decide +kernel

end ScholzBrauer.Clift109
