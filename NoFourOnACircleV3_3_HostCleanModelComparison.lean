import NoFourOnACircleV3_3_HostCleanGatedComparison
import NoFourOnACircleV3_3_HostThirdGates

namespace NoFourCircle.HostFrozenLine.Local
open RootTestGeometry RootTestVariance FirstDirections FirstSource TwoColourPopulation PaperScale HostRegularDensity
open ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer HostProbe SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable

def modelVacancies {c n host} (E : HostPopulation.Construction c n host) (A : Finset Axis) : ℚ :=
  ∏a∈A,(1-(HostTransfer.modelData E).occupancy a)

theorem clean_model_comparison {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (hh : (100:ℝ)≤E.H)
    (r : ι→Demand n host) (hd : ∀i,(r i).d∈dirs (R n)) (clean : CleanDemands r)
    (A : Finset Axis) (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ)
    (axes : ∀a∈A,a=commonAxis (slot a) (off a))
    (trial : ∀a,(HostTransfer.modelData E).occupancy a≤1)
    (dim : 2*Fintype.card ι+2*A.card≤R n)
    (initial : freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) A.toList) :
    let m:=Fintype.card ι
    let s:=prescribed r
    let d:=(SecondGeometry.directions (R n)).card
    ((|recordVacancy E r A-(∏i,independent (r i) E.α E.β E.H)*modelVacancies E A|:ℚ):ℝ) ≤
      (3*(2:ℝ)^A.card*envelope n E.H (2*m+2*A.card))*((4:ℝ)^m/(n:ℝ)^s)+
      ((((m+familyCount m s d:ℕ):ℚ)*(actualRate E.H m s+referenceRate E.H m)+m^2*(A.card:ℚ)*(4*E.H)^m)/(n:ℚ)^(s+1):ℚ) := by
  have gate := (HostThird.reference_vacancies_bounds E ai.1 bi.1 trial slot off A axes).2
  have result := clean_gated_comparison E law ai bi small hh r hd clean A slot off axes gate dim initial
  dsimp only at result ⊢
  rw [HostThird.reference_vacancies E slot off A axes] at result
  exact result

end
end NoFourCircle.HostFrozenLine.Local
