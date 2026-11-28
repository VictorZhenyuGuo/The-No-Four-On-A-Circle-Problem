import NoFourOnACircleV3_3_HostGenericSquare
import NoFourOnACircleV3_3_HostGenericErrorMonotone

/-! # One actual square law with the paper's full, all-order moment transfer

The existential source is selected before k. Its actual dense-host weight
is the paper's normalized square weight, by square_prefactor and
square_actual in HostGenericSquare.
-/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open Filter FirstSource FirstDirections PaperScale PopulationTransfer TwoColourPopulation
open HostMergedRootLines BandwidthImplementation
noncomputable section

/-- Every cutoff order is valid on the same actually constructed source.
Consequently this includes all k≥1 satisfying any C_*+3k≤R restriction. -/
theorem paper_square_moment_transfer : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃E : HostPopulation.Construction c n (squareHost n),
      HostThird.NearUnit E ∧ Window E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧
      HostThird.LoadWindow (HostTransfer.modelData E) ∧
      ∀k : ℕ,PhysicalMoments E (momentError n E.H k) := by
  obtain ⟨c,cp,common⟩:=square_source
  refine ⟨c,cp,?_⟩
  filter_upwards [common,physical_moments_all_orders] with n source transfer
  obtain ⟨E,near,w,law,mu,load⟩:=source
  exact ⟨E,near,w,law,mu,load,transfer c (squareHost n) E law w load⟩

/-- The same theorem with the prescribed real exponential bandwidth in the
literal error formula, rather than its finite rational implementation. -/
theorem paper_square_moment_transfer_real : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃E : HostPopulation.Construction c n (squareHost n),
      HostThird.NearUnit E ∧ Window E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧
      HostThird.LoadWindow (HostTransfer.modelData E) ∧
      ∀k : ℕ,PhysicalMoments E (momentError n (realWidth c n) k) := by
  obtain ⟨c,cp,common⟩:=paper_square_moment_transfer
  refine ⟨c,cp,?_⟩
  filter_upwards [common] with n source
  obtain ⟨E,near,w,law,mu,load,all⟩:=source
  refine ⟨E,near,w,law,mu,load,?_⟩
  intro k
  exact (all k).mono (momentError_mono_bandwidth n k
    (show (0:ℝ)≤E.H by linarith only [w.width]) E.bandwidth.2)

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
