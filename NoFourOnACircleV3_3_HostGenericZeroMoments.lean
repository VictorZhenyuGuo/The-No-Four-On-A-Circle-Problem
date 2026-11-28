import NoFourOnACircleV3_3_HostGenericZeroBudget
import NoFourOnACircleV3_3_HostZeroReadouts

/-! # Vacancy and complete-record comparisons at every cutoff order -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines FirstSource FirstDirections PaperScale SquareReference PopulationTransfer TwoColourPopulation
open AxisVacancy HostFrozenLine BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def RecordComparison {c n host} (E : HostPopulation.Construction c n host) (ε : ℝ) : Prop :=
  ∀(d p : GridPoint),d∈dirs (R n) → ∀(x y : Option (HostFrozenLine.line n host d p)),
    (∀u,x=some u→y≠some u) →
    ((|HostFrozenLine.recordTable E d p x y-HostFrozenLine.density E.α E.β E.H x y/(n:ℚ)^HostFrozenLine.size x y|:ℚ):ℝ)≤
      ε/(n:ℝ)^HostFrozenLine.size x y

theorem vacancy_at {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (k : ℕ) (w : Window E) (rank : 2≤R n) (a : Axis) :
    |(vacancyMoment E a:ℝ)-(1-((HostTransfer.modelData E).model.occupancy a:ℝ))|≤sourceError n E.H k := by
  have h:=HostTransfer.vacancy_law E law rank a
  have eq : (HostTransfer.modelData E).model.heavy=MomentVacancy.heavyB (R n):=
    heavy_eq (HostTransfer.modelData E).model rfl
  unfold HostMergedRootLines.vacancyMoment
  rw [eq]
  change |((_:ℚ):ℝ)-(1-((HostTransfer.modelData E).occupancy a:ℝ))|≤_
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_one] using h.trans (envelope_two n k E.H w.width)

theorem records_at {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (k : ℕ) (w : Window E) (rank : 2≤R n) :
    RecordComparison E (7*sourceError n E.H k) := by
  have src : 0<sourceError n E.H k := by
    unfold sourceError
    positivity [show (0:ℝ)<n by exact_mod_cast E.positive]
  have env0 : 0≤envelope n E.H 2 := by unfold envelope;positivity
  have env : envelope n E.H 2<2*sourceError n E.H k :=
    (envelope_two n k E.H w.width).trans_lt (by linarith only [src])
  obtain ⟨δ,lower,upper⟩:=exists_rat_btwn env
  have δ0 : (0:ℚ)≤δ := by exact_mod_cast (env0.trans lower.le)
  have boundary : (E.H:ℝ)/(n:ℝ)≤sourceError n E.H k := by
    simpa only [pow_one] using polynomial_boundary n k 1 E.H E.positive w.width (by decide)
  intro d p hd x y distinct
  have h:=HostFrozenLine.frozen_law E law δ δ0 lower.le rank w.first.1 w.first.2 w.second.1 w.second.2 d p hd x y distinct
  have q : ((3*δ+E.H/(n:ℚ):ℚ):ℝ)≤7*sourceError n E.H k := by
    push_cast
    linarith only [upper,boundary]
  have hr:=(Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr q
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast] using
    hr.trans (div_le_div_of_nonneg_right q (by positivity))

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
