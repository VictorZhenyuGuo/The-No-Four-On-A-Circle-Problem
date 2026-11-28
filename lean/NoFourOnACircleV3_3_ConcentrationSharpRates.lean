import NoFourOnACircleV3_3_FixedDeletionSequence

namespace NoFourCircle.DeletionConcentration
open Filter PaperScale TwoColourPopulation ThirdLayer.PopulationTransfer ThirdLayer.SquareReference
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem scaled_overlap_error_tendsto :
    Tendsto (fun n : ℕ=>(R n:ℝ)*overlapLimitError n) atTop (𝓝 11962368) := by
  have product := ((geometricMass_tendsto.const_mul 1048576).mul
    (cutoff_div_rpow_tendsto (by norm_num : (0:ℝ)<999/2000))).mul
    (log2_div_rpow_tendsto (by norm_num : (0:ℝ)<999/2000))
  have result := product.const_add 11962368
  simp only [mul_zero,add_zero] at result
  apply result.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),PaperConstants.rank_tendsto.eventually_ge_atTop 1]
    with n np rp
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rpos : (0:ℝ)<R n := by exact_mod_cast (show 0<R n by omega)
  have power : (n:ℝ)^(999/1000:ℝ)=(n:ℝ)^(999/2000:ℝ)*(n:ℝ)^(999/2000:ℝ) := by
    rw [←Real.rpow_add npos]
    norm_num
  unfold overlapLimitError
  rw [power]
  field_simp

/-- The stronger O(n/R^2) overlap estimate printed in Section 7, for the
same source, without changing its bandwidth or choosing it after the bound. -/
theorem eventually_actual_overlap_rate {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∀E : Construction c n,PatternLaw E → MomentPaperWindow E → ∀both : Bool,
      (E.population.average (overlapCount both (lightFamily n (R n))):ℝ) ≤
        11962369*(n:ℝ)/(R n:ℝ)^2 := by
  have bounded : ∀ᶠ n : ℕ in atTop,(R n:ℝ)*overlapLimitError n≤11962369 :=
    (scaled_overlap_error_tendsto.eventually (gt_mem_nhds (by norm_num : (11962368:ℝ)<11962369))).mono
      (fun _ h=>h.le)
  filter_upwards [eventually_actual_overlap cp,bounded] with n bound bounded
  intro E law w both
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  have rp : (0:ℝ)<R n := by exact_mod_cast E.window.positiveR
  have first := mul_le_mul_of_nonneg_left (bound E law w both) rp.le
  have combined := first.trans bounded
  apply (le_div_iff₀ (pow_pos rp 2)).mpr
  have scaled := mul_le_mul_of_nonneg_right combined np.le
  field_simp at scaled
  nlinarith only [scaled]

end
end NoFourCircle.DeletionConcentration

namespace NoFourCircle.SectionSeven
open Filter PaperScale DeletionConcentration ThirdLayer.PopulationTransfer TwoColourPopulation
open scoped Topology
noncomputable section

/-- Actual overlap expectation on the already fixed Section 7 sequence. -/
def SampleSequence.expectedOverlap (s : SampleSequence) (both : Bool) (n : ℕ) : ℝ :=
  if hn : s.start≤n then
    ((s.sample n hn).construction.population.average
      (overlapCount both (lightFamily n (R n))):ℝ)
  else 0

theorem SampleSequence.overlap_isBigO (s : SampleSequence) (both : Bool) :
    s.expectedOverlap both =O[atTop] (fun n : ℕ=>(n:ℝ)/(R n:ℝ)^2) := by
  apply Asymptotics.IsBigO.of_bound 11962369
  filter_upwards [eventually_actual_overlap_rate s.positive,eventually_ge_atTop s.start]
    with n bound hn
  rw [SampleSequence.expectedOverlap,dif_pos hn]
  have nn : (0:ℝ)≤((s.sample n hn).construction.population.average
      (overlapCount both (lightFamily n (R n))):ℝ) := by
    apply Rat.cast_nonneg.mpr
    unfold Population.average
    exact Finset.sum_nonneg (fun i _=>mul_nonneg
      ((s.sample n hn).construction.population.nonneg i) (by
        unfold overlapCount indexedCount
        apply Finset.sum_nonneg
        intro p hp
        unfold indicator
        split <;> norm_num))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nn,abs_of_nonneg (by positivity : (0:ℝ)≤(n:ℝ)/(R n:ℝ)^2)]
  simpa only [mul_div_assoc] using bound (s.sample n hn).construction
    (s.sample n hn).pattern (s.sample n hn).window both

end
end NoFourCircle.SectionSeven
