import NoFourOnACircleV3_3_HostZeroMoments
import NoFourOnACircleV3_3_HostAllReflectionAxes
import NoFourOnACircleV3_3_HostThirdClippingMoments

/-! # One actual host law and one common moment window -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstSource FirstDirections PaperScale SquareReference PopulationTransfer TwoColourPopulation
open BandwidthImplementation
noncomputable section

theorem load_window {c n host} (E : HostPopulation.Construction c n host)
    (w : MomentPaperWindow E) (large : 10≤n) (positive : 0<(HostAxisMass.allowed n host).length) :
    HostThird.LoadWindow (HostTransfer.modelData E) := by
  refine ⟨E.window,large,?_,E.width,w.first,w.second,fun a=>(w.trial a).2⟩
  exact div_pos (by exact_mod_cast positive) (sq_pos_of_pos (by exact_mod_cast E.positive))

/-- Every nonempty host admits one common physical source satisfying the zeroth
moment laws and all numerical hypotheses used by the first and second moments. -/
theorem paper_host_moment_source : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀host : Finset GridPoint,0<(HostAxisMass.allowed n host).length →
    ∃E : HostPopulation.Construction c n host,
      HostThird.NearUnit E ∧ MomentPaperWindow E ∧ HostPopulation.PatternLaw E ∧
      0<E.μ ∧ 68+4*truncationOrder n≤R n ∧ HostThird.LoadWindow (HostTransfer.modelData E) ∧
      vacancyComparison E ∧ recordComparison E ∧
      10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ) := by
  obtain ⟨c,cp,common⟩:=paper_host_zero_moments
  refine ⟨c,cp,?_⟩
  filter_upwards [common,eventual_omissions cp,eventually_ge_atTop (10:ℕ)] with n source omissions large
  intro host positive
  obtain ⟨E,near,w,law,mu,rank,vac,rec⟩:=source host
  exact ⟨E,near,w,law,mu,rank,load_window E w large positive,vac,rec,omissions host E w.width⟩

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
