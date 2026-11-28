import NoFourOnACircleV3_2_PhysicalLeading
import NoFourOnACircleV3_2_TwoLayerTheorem
import NoFourOnACircleV3_2_PaperAxisMoment
import NoFourOnACircleV3_2_PaperSharedRate

/-! # The vacancy and the regular two-partner moment on one constructed law -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open FirstSource FirstDirections FirstLineGraph SecondGraph PaperScale TwoColourPopulation
noncomputable section

theorem shared_moment_construction {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∃ E : Construction c n, PatternLaw E ∧ (0≤E.α ∧ E.α≤1) ∧
      ∀(i : SecondGraph.Dir (R n)) (s : ℤ),
        let d:=point (direction (R n) i)
        |(E.population.average (MomentVacancy.vacancy (R n) d s):ℝ)-
          (1-(E.α:ℝ)*(E.β:ℝ)*(MomentVacancy.density n E.H d s:ℝ))| ≤
            (n:ℝ)^(-(2/5):ℝ)*Real.exp (198*Real.log (((E.H:ℝ)+2)*4)) ∧
        (regularGap (asExperiment E) E.α E.β i s:ℝ)≤
          2*max ((εn n*E.α^2:ℚ):ℝ) (gapAtOrder n E.H 4)+
            (24+16*((angleSet n).card:ℝ))*(4*(W E.H:ℝ))^4/(n:ℝ) := by
  have grow : ∀ᶠ n : ℕ in Filter.atTop,24≤(n:ℝ)^(1/100000:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0<(1/100000:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 24
  filter_upwards [two_layer_theorem cp,MomentVacancy.paper_axis_moment,paper_two_partner_vacancy,grow]
    with n data empty two large
  obtain ⟨E,asc,_,_,_,law⟩:=data
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  have b : (n:ℝ)^(-(1/100000):ℝ)≤1/24 := by
    rw [Real.rpow_neg np.le]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<24) large
  have pos : (0:ℝ)<(E.α:ℝ) := by linarith only [asc.1,b]
  have a1 : (E.α:ℝ)≤1 := by linarith only [asc.2,Real.rpow_nonneg np.le (-(1/100000):ℝ)]
  have mp : 0<E.μ := by
    have ap : (0:ℚ)<(n:ℚ)*E.μ := by exact_mod_cast pos
    exact pos_of_mul_pos_right ap (Nat.cast_nonneg _)
  have unit : (n:ℚ)*E.μ≤1 := by exact_mod_cast a1
  refine ⟨E,law,⟨by exact_mod_cast pos.le,by exact_mod_cast a1⟩,?_⟩
  intro i s
  constructor
  · exact empty E.window E.positive E.prior E.μ E.H E.σ E.width mp unit E.slack.2.2 E.bandwidth.1
      E.slack.1 E.minDegree E.maxDegree E.firstLaw E.support i s
  · exact two (asExperiment E) E.μ mp unit E.slack.2.2 E.bandwidth.1 E.slack.1 E.firstLaw E.support i s

end
end NoFourCircle.ThirdLayer.PopulationTransfer
