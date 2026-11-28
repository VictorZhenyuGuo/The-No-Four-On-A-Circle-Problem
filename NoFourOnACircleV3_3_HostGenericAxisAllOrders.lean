import NoFourOnACircleV3_3_HostGenericAllReflectionAxes
import NoFourOnACircleV3_3_HostGenericErrorBudget

/-! # The physical axis second moment at every truncation order -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter PaperScale TwoAxisRoots
noncomputable section

/-- The eventual threshold is independent of the host, source parameters,
axis and k. The error is the literal two-term function, not an assumed rate. -/
theorem all_order_axis : ∀ᶠ n : ℕ in atTop,
    ∀ (c : ℝ) (host : Finset GridPoint) (E : HostPopulation.Construction c n host),
    HostPopulation.PatternLaw E → Window E → HostThird.LoadWindow (HostTransfer.modelData E) →
    ∀ (k : ℕ) (b : Direction), b∈(HostTransfer.modelData E).model.dirs →
    ∀p u : Site, aligned b p u=true → u≠p →
      let a:=ProbeGraph.axisOf p u
      |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤momentError n E.H k := by
  filter_upwards [all_order_transfer] with n transfer
  intro c host E law w load k b hb p u along neq a
  have finite (j : ℕ) (rank : 68+4*j≤R n) :
      |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤rawError n E.H j/(1:ℝ) := by
    simpa only [div_one,rawError] using full_axis_second E law j w load rank b hb p u along neq
  have all:=transfer E.H w.width E.bandwidth.1 1 zero_le_one
    (|(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|) finite k
  simpa only [div_one] using all

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
