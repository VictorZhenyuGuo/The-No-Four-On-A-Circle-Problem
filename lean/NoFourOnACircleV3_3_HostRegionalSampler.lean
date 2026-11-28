import NoFourOnACircleV3_3_HostSecondSampler
import NoFourOnACircleV3_3_HostClippingFamilies
import NoFourOnACircleV3_2_ActualChecks

/-! # Actual rejected-history checks for the host second sampler -/
namespace NoFourCircle.HostRegionalSampler
open FirstLineGraph FirstDirections FirstSource FiniteTypedHypergraph NibbleProcess PaperScale SecondMatching
open RootTestVariance RootTestGeometry RowConditional SecondGraph SecondGeometry PaperPattern PaperPattern.Rejection JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

def commonGood {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H σ : ℚ)
    (target : List (Site n)) : Bool :=
  decide ((G₂ n old).CodegreeCap (codeLimit n) ∧ (G₂ n old).IsMatching target ∧
    ∀ e ∈ target, e ∈ HostSecondSampler.eligible host old H σ)

theorem rejected_zero {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (old : Finset (Site n)) (H σ : ℚ) (hh : 2 < H)
    (lo : (n : ℝ)^(98/100 : ℝ) ≤ (D₂ n H σ : ℝ)) (hi : (D₂ n H σ : ℝ) ≤ 2 * n)
    (target : List (Site n)) (nd : target.Nodup) (ne : target ≠ [])
    (bad : commonGood host old H σ target = false) :
    HostSecondSampler.actualProb win hn host old H σ hh lo hi target = 0 := by
  rw [HostSecondSampler.actualProb]
  split
  · next code =>
      unfold HostSecondSampler.afterOld
      apply sampler_zero _ _ _ _ _ _ _ ne nd
      intro pair
      have yes : commonGood host old H σ target = true := decide_eq_true ⟨code, pair⟩
      simp [bad] at yes
  · simp [List.isEmpty_iff, ne]

theorem conditional_for_checks {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (old : Finset (Site n)) (H σ η : ℚ) (hh : 2 < H)
    (lo : (n : ℝ)^(98/100 : ℝ) ≤ (D₂ n H σ : ℝ)) (hi : (D₂ n H σ : ℝ) ≤ 2 * n)
    (target : List (Site n)) (nd : target.Nodup) (ne : target ≠ []) (size : target.length ≤ (B n)^10001)
    (fail : HostSecondSampler.failMass host old H σ hh ≤ η) :
    let S := secondScale n H σ
    let eps := NibbleScale.scale (B n) (-51000)
    let t := Nibble.product (target.map (HostSecondSampler.rootWeight host H old)) / (W H)^target.length
    let v := HostSecondSampler.actualProb win hn host old H σ hh lo hi target
    if commonGood host old H σ target then
      (1 - eps) * S^target.length * (t - η) ≤ v ∧ v ≤ (1 + eps) * S^target.length * t else v = 0 := by
  dsimp only
  split
  · next yes =>
      have h := of_decide_eq_true (show decide (_ ∧ _ ∧ _) = true from yes)
      have code := code_monotone hn old h.1
      rw [HostSecondSampler.actualProb, dif_pos h.1]
      have law := HostSecondSampler.second_law win host old H σ hh code lo hi target h.2.1 ne h.2.2 size
      have one : (1 : ℚ) < B n := by exact_mod_cast (show 1 < B n by have := win.base; omega)
      have eps := (zpow_lt_one_of_neg₀ one (show (-51000 : ℤ) < 0 by decide)).le
      have pos := (actual_intensity win old _ code lo hi).1
      exact ⟨(mul_le_mul_of_nonneg_left (sub_le_sub_left fail _)
        (mul_nonneg (sub_nonneg.mpr eps) (pow_nonneg pos _))).trans law.1, law.2⟩
  · next no => exact rejected_zero win hn host old H σ hh lo hi target nd ne (Bool.eq_false_iff.mpr no)

/-- The actual history check rejects only a clipping overload or one of
the original geometric bad-history events. -/
theorem covered_at {n : ℕ} (hn : 1 ≤ n) (host : Finset GridPoint) (old : Finset (Site n))
    (H σ : ℚ) (Q : List (Site n)) (nd : Q.Nodup)
    (legal : compatible n (SecondGeometry.directions (R n)) (Q.map label).toFinset)
    (bad : commonGood host old H σ Q = false) :
    HostClippingFamilies.clippedAt host old H σ Q = true ∨
      geomBad n (Pools.resources (SecondGeometry.directions (R n)) (R n) n)
        (Pools.axes (SecondGeometry.directions (R n)) (R n) n) (Q.map label).toFinset (old.image label) := by
  by_cases cap : (G₂ n old).CodegreeCap (codeLimit n)
  · by_cases m : (G₂ n old).IsMatching Q
    · have miss : ∃ q ∈ Q, q ∉ HostSecondSampler.eligible host old H σ := by
        by_contra! inc
        have b : commonGood host old H σ Q = true := decide_eq_true ⟨cap, m, inc⟩
        simp [bad] at b
      obtain ⟨q, hq, off⟩ := miss
      by_cases seen : q ∈ old
      · exact Or.inr (Or.inr (Or.inl ⟨label q, List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩),
          Finset.mem_image_of_mem label seen⟩))
      · exact Or.inl (List.any_eq_true.mpr ⟨q, hq, decide_eq_true ⟨seen,off⟩⟩)
    · exact Or.inr (failed_target_matching old Q nd legal m)
  · exact Or.inr (actual_codegree_covered hn old _ cap)

end
end NoFourCircle.HostRegionalSampler
