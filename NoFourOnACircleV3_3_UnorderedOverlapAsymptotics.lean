import NoFourOnACircleV3_3_UnorderedOverlap
import NoFourOnACircleV3_3_ConcentrationVarianceRates

namespace NoFourCircle.SectionSeven
open Filter PaperScale DeletionConcentration TwoColourPopulation UnorderedOverlap
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem SampleSequence.expectedUnorderedOverlap_nonneg (s : SampleSequence) (both : Bool) (n : ℕ) :
    0≤s.expectedUnorderedOverlap both n := by
  unfold SampleSequence.expectedUnorderedOverlap
  split
  · exact Rat.cast_nonneg.mpr (expectation_nonneg _ _ _)
  · rfl

theorem SampleSequence.normalized_unordered_overlap_tendsto (s : SampleSequence) (both : Bool) :
    Tendsto (fun n : ℕ=>(R n:ℝ)/(n:ℝ)*s.expectedUnorderedOverlap both n) atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall (fun n=>mul_nonneg (by positivity) (s.expectedUnorderedOverlap_nonneg both n))
  · filter_upwards [eventually_actual_unordered_rate s.positive,eventually_ge_atTop s.start]
      with n bound hn
    rw [SampleSequence.expectedUnorderedOverlap,dif_pos hn]
    have np : (0:ℝ)<n := by exact_mod_cast (s.sample n hn).construction.positive
    have rp : (0:ℝ)<R n := by exact_mod_cast (s.sample n hn).construction.window.positiveR
    have h := mul_le_mul_of_nonneg_left (bound (s.sample n hn).construction
      (s.sample n hn).pattern (s.sample n hn).window both) (le_of_lt (div_pos rp np))
    have eq : (R n:ℝ)/(n:ℝ)*(11962369*(n:ℝ)/(R n:ℝ)^2)=11962369*(1/(R n:ℝ)) := by
      field_simp
    exact h.trans_eq eq
  · simpa only [mul_zero] using cutoff_reciprocal_tendsto.const_mul 11962369

theorem SampleSequence.unordered_overlap_over_mean_tendsto (s : SampleSequence) (both : Bool) :
    Tendsto (fun n : ℕ=>s.expectedUnorderedOverlap both n/s.expectedLightCount both n)
      atTop (𝓝 0) := by
  have lim := (s.normalized_unordered_overlap_tendsto both).div (s.normalized_mean_tendsto both)
    (limitValue_pos both).ne'
  simp only [zero_div] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),PaperConstants.rank_tendsto.eventually_ge_atTop 1]
    with n np rp
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rpos : (0:ℝ)<R n := by exact_mod_cast (show 0<R n by omega)
  exact mul_div_mul_left _ _ (div_pos rpos npos).ne'

/-- Literal E[Y]=o(mu_4), using unordered Y and the actual mean of X_4,
for each already chosen Section 7 family and for both layer choices. -/
theorem SampleSequence.unordered_overlap_isLittleO_mean (s : SampleSequence) (both : Bool) :
    s.expectedUnorderedOverlap both =o[atTop] s.expectedLightCount both := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr (s.unordered_overlap_over_mean_tendsto both)
  have positive := (s.normalized_mean_tendsto both).eventually (lt_mem_nhds (limitValue_pos both))
  filter_upwards [positive] with n hn
  intro zero
  rw [zero,mul_zero] at hn
  exact False.elim (lt_irrefl 0 hn)

end
end NoFourCircle.SectionSeven
