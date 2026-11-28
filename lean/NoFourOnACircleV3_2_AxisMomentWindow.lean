import NoFourOnACircleV3_2_SourceWindow
import NoFourOnACircleV3_2_SquareCosts
import NoFourOnACircleV3_2_PaperMarkedVacancies

/-! # Complete two-root square moment at the growing inclusion-exclusion cutoff -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale
open BandwidthImplementation LocalProbeLoss FixedOrder
open scoped BigOperators
noncomputable section

/-- All probability-substitution errors together, after summation over all
root pairs and all ordinary subsets, cost at most H_real^(-20). Both
remaining quantities are explicit deterministic sums of the pinned kernel. -/
theorem paper_axis_cutoff : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃E : Construction c n,PatternLaw E ∧ ∀(a : Axis) (b : Direction),
    let X:=asExperiment E
    let m:=model E
    let A:=reflectedPairs (grid n) m.heavy a
    let L:=PopulationTransfer.leading n E.α E.β E.H
    let k:=truncationOrder n
    let M:=∑j∈X.atoms,X.law.mass j*(axisLoad m.heavy (X.first j) (X.second j) m.grid (m.raw (X.first j) (X.second j)) a/(n:ℚ))^2
    |(M:ℝ)-(∑e∈A,∑f∈A,(predicted (cutoffPair m n b k e f) L:ℝ))/(n:ℝ)^2|≤
      (∑e∈A,∑f∈A,(predicted (nextPair m n b k e f) L:ℝ))/(n:ℝ)^2+(realWidth c n)^(-20:ℝ) := by
  obtain ⟨c,cp,rates⟩:=source_window
  refine ⟨c,cp,?_⟩
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rates,paper_marked_parameters cp,lg.eventually_ge_atTop 10000000] with n bounds data big
  obtain ⟨E,law,_,α,β,_⟩:=data
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  let D:=sourceCap E.H
  have dh : (D:ℝ)≤(E.H:ℝ)^520 := by exact_mod_cast sourceCap_bound (H:=E.H) (by exact_mod_cast hh)
  have dpos : 0≤(D:ℝ) := by
    exact_mod_cast (by unfold D sourceCap;positivity [E.width] : (0:ℚ)≤D)
  refine ⟨E,law,?_⟩
  intro a b
  have main:=square_source_replacement E law α β a b (truncationOrder n) bounds.1
  dsimp only at main ⊢
  apply main.trans
  apply add_le_add le_rfl
  have cost:=bounds.2 E D dpos dh
  dsimp only at cost
  push_cast
  exact cost

end
end NoFourCircle.ThirdLayer.SquareReference
