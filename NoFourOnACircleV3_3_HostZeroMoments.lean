import NoFourOnACircleV3_3_HostRealZeroRate
import NoFourOnACircleV3_3_HostFrozenLaw
import NoFourOnACircleV3_3_HostVacancyLaw
import NoFourOnACircleV3_3_HostPaperWindow

/-! # Simultaneous zeroth moments on every actual host -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstSource FirstDirections PaperScale SquareReference PopulationTransfer TwoColourPopulation
open AxisVacancy HostFrozenLine BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def vacancyMoment {c n host} (E : HostPopulation.Construction c n host) (a : Axis) : ℚ :=
  ∑j∈HostTransfer.atoms E,E.population.mass j*vacancy (HostTransfer.modelData E).model.heavy
    (HostTransfer.first E j) (HostTransfer.second E j) a

def vacancyComparison {c n host} (E : HostPopulation.Construction c n host) : Prop :=
  ∀a, |(vacancyMoment E a:ℝ)-(1-((HostTransfer.modelData E).model.occupancy a:ℝ))|≤(realWidth c n)^(-20:ℝ)

def recordComparison {c n host} (E : HostPopulation.Construction c n host) : Prop :=
  ∀(d p : GridPoint),d∈dirs (R n) → ∀(x y : Option (HostFrozenLine.line n host d p)),
    (∀u,x=some u→y≠some u) →
    ((|HostFrozenLine.recordTable E d p x y-HostFrozenLine.density E.α E.β E.H x y/(n:ℚ)^HostFrozenLine.size x y|:ℚ):ℝ)≤
      (realWidth c n)^(-20:ℝ)/(n:ℝ)^HostFrozenLine.size x y

theorem zero_comparisons {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (rank : 2≤R n)
    (δ : ℚ) (δ0 : 0≤δ) (env : envelope n E.H 2≤(δ:ℝ)) (boundary : E.H/(n:ℚ)≤δ)
    (small : 4*(δ:ℝ)≤(realWidth c n)^(-20:ℝ)) : vacancyComparison E ∧ recordComparison E := by
  constructor
  · intro a
    have h:=HostTransfer.vacancy_law E law rank a
    have eq : (HostTransfer.modelData E).model.heavy=MomentVacancy.heavyB (R n):=
      heavy_eq (HostTransfer.modelData E).model rfl
    unfold vacancyMoment
    rw [eq]
    change |((_:ℚ):ℝ)-(1-((HostTransfer.modelData E).occupancy a:ℝ))|≤_
    have bound:=h.trans (env.trans (show (δ:ℝ)≤(realWidth c n)^(-20:ℝ) by
      have non : (0:ℝ)≤δ:=by exact_mod_cast δ0
      linarith only [small,non]))
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_one] using bound
  · intro d p hd x y distinct
    have h:=HostFrozenLine.frozen_law E law δ δ0 env rank w.first.1 w.first.2 w.second.1 w.second.2 d p hd x y distinct
    have q : ((3*δ+E.H/(n:ℚ):ℚ):ℝ)≤(realWidth c n)^(-20:ℝ) := by
      have b : (E.H:ℝ)/(n:ℝ)≤(δ:ℝ):=by exact_mod_cast boundary
      push_cast
      linarith only [small,b]
    have hreal:=(Rat.cast_le (K:=ℝ)).mpr h
    push_cast at hreal q
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast] using hreal.trans (div_le_div_of_nonneg_right q (by positivity))

theorem all_axis_vacancy {c n host} (E : HostPopulation.Construction c n host) (v : vacancyComparison E) (a : Axis) :
    |(vacancyMoment E a:ℝ)-(1-((HostTransfer.modelData E).model.occupancy a:ℝ))|≤(realWidth c n)^(-20:ℝ) := v a

/-- The same physical source satisfies all vacancy and feasible-record zeroth moments. -/
theorem paper_host_zero_moments : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀host : Finset GridPoint,∃E : HostPopulation.Construction c n host,
      HostThird.NearUnit E ∧ MomentPaperWindow E ∧ HostPopulation.PatternLaw E ∧
      0<E.μ ∧ 68+4*truncationOrder n≤R n ∧ vacancyComparison E ∧ recordComparison E := by
  obtain ⟨c,cp,common⟩:=paper_host_window
  refine ⟨c,cp,?_⟩
  filter_upwards [common,HostFrozenLine.real_zero_rate cp] with n source rate
  intro host
  obtain ⟨E,near,w,law,mu,rank⟩:=source host
  obtain ⟨δ,non,env,boundary,small⟩:=rate host E w.width
  exact ⟨E,near,w,law,mu,rank,zero_comparisons E law w (by omega) δ non env boundary small⟩

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
