import NoFourOnACircleV3_3_ConcentrationSharpRates

namespace NoFourCircle.DeletionConcentration
open Filter PaperScale TwoColourPopulation ThirdLayer.SquareReference
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Variance about the actual expectation, not a reference center. -/
def actualVariance {c n} (E : Construction c n) (both : Bool) : ℚ :=
  E.population.average (fun o => (count both (lightFamily n (R n)) o-
    E.population.average (count both (lightFamily n (R n))))^2)

theorem actualVariance_nonneg {c n} (E : Construction c n) (both : Bool) :
    0≤actualVariance E both := by
  unfold actualVariance Population.average
  exact Finset.sum_nonneg (fun i _=>mul_nonneg (E.population.nonneg i) (sq_nonneg _))


theorem actualVariance_le_center {c n} (E : Construction c n) (both : Bool) (center : ℚ) :
    actualVariance E both ≤ E.population.average
      (fun o=>(count both (lightFamily n (R n)) o-center)^2) := by
  unfold actualVariance
  rw [centered_second_moment,centered_second_moment,expected_count]
  nlinarith only [sq_nonneg (center-∑V∈lightFamily n (R n),inclusion E both V)]


theorem eventually_actualVariance {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∀E : Construction c n,PatternLaw E → MomentPaperWindow E → ∀both : Bool,
      ((R n:ℝ)/(n:ℝ))^2*(actualVariance E both:ℝ)≤varianceLimitError n := by
  filter_upwards [eventually_actual_variance cp] with n bound
  intro E law w both
  have le := actualVariance_le_center E both (meanCenter E both (lightFamily n (R n)) 4)
  have castle := (Rat.cast_le (K:=ℝ)).mpr le
  exact (mul_le_mul_of_nonneg_left castle (sq_nonneg _)).trans (bound E law w both)

end
end NoFourCircle.DeletionConcentration

namespace NoFourCircle.SectionSeven
open Filter PaperScale DeletionConcentration TwoColourPopulation
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

def SampleSequence.expectedLightCount (s : SampleSequence) (both : Bool) (n : ℕ) : ℝ :=
  if hn : s.start≤n then
    ((s.sample n hn).construction.population.average (count both (lightFamily n (R n))):ℝ)
  else 0

def SampleSequence.lightVariance (s : SampleSequence) (both : Bool) (n : ℕ) : ℝ :=
  if hn : s.start≤n then (actualVariance (s.sample n hn).construction both:ℝ) else 0

theorem SampleSequence.normalized_mean_tendsto (s : SampleSequence) (both : Bool) :
    Tendsto (fun n : ℕ=>(R n:ℝ)/(n:ℝ)*s.expectedLightCount both n)
      atTop (𝓝 (limitValue both)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have small := meanLimitError_tendsto.eventually (gt_mem_nhds ep)
  filter_upwards [eventually_actual_mean_bound s.positive,eventually_ge_atTop s.start,small]
    with n bound hn small
  rw [Real.dist_eq,SampleSequence.expectedLightCount,dif_pos hn]
  exact (bound (s.sample n hn).construction (s.sample n hn).near
    (s.sample n hn).window (s.sample n hn).pattern both).trans_lt small


theorem SampleSequence.lightVariance_nonneg (s : SampleSequence) (both : Bool) (n : ℕ) :
    0≤s.lightVariance both n := by
  unfold SampleSequence.lightVariance
  split
  · exact Rat.cast_nonneg.mpr (actualVariance_nonneg _ _)
  · rfl

theorem SampleSequence.normalized_variance_tendsto (s : SampleSequence) (both : Bool) :
    Tendsto (fun n : ℕ=>((R n:ℝ)/(n:ℝ))^2*s.lightVariance both n) atTop (𝓝 0) := by
  apply squeeze_zero'
  · exact Eventually.of_forall (fun n=>mul_nonneg (sq_nonneg _) (s.lightVariance_nonneg both n))
  · filter_upwards [eventually_actualVariance s.positive,eventually_ge_atTop s.start]
      with n bound hn
    rw [SampleSequence.lightVariance,dif_pos hn]
    exact bound (s.sample n hn).construction (s.sample n hn).pattern (s.sample n hn).window both
  · exact varianceLimitError_tendsto


theorem limitValue_pos (both : Bool) : 0<limitValue both := by
  cases both <;> norm_num [limitValue,collinearConstant] <;> positivity

/-- The variance assertion in Section 7, with the same fixed source as the
mean and deletion limits, and centered at its actual expectation. -/
theorem SampleSequence.variance_over_mean_square_tendsto (s : SampleSequence) (both : Bool) :
    Tendsto (fun n : ℕ=>s.lightVariance both n/(s.expectedLightCount both n)^2)
      atTop (𝓝 0) := by
  have lim := (s.normalized_variance_tendsto both).div ((s.normalized_mean_tendsto both).pow 2)
    (pow_ne_zero 2 (limitValue_pos both).ne')
  simp only [zero_div] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),PaperConstants.rank_tendsto.eventually_ge_atTop 1]
    with n np rp
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have rpos : (0:ℝ)<R n := by exact_mod_cast (show 0<R n by omega)
  have scale : (R n:ℝ)/(n:ℝ)≠0 := (div_pos rpos npos).ne'
  change (((R n:ℝ)/(n:ℝ))^2*s.lightVariance both n)/
    (((R n:ℝ)/(n:ℝ)*s.expectedLightCount both n)^2)=
      s.lightVariance both n/(s.expectedLightCount both n)^2
  rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero 2 scale)]

theorem SampleSequence.variance_isLittleO_mean_square (s : SampleSequence) (both : Bool) :
    s.lightVariance both =o[atTop] (fun n : ℕ=>(s.expectedLightCount both n)^2) := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr (s.variance_over_mean_square_tendsto both)
  have positive := (s.normalized_mean_tendsto both).eventually (lt_mem_nhds (limitValue_pos both))
  filter_upwards [positive] with n hn
  intro hz
  have zero : s.expectedLightCount both n=0 := eq_zero_of_pow_eq_zero hz
  rw [zero,mul_zero] at hn
  exact False.elim (lt_irrefl 0 hn)

end
end NoFourCircle.SectionSeven
