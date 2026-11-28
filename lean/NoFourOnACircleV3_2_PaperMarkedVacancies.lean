import NoFourOnACircleV3_2_MarkedSharedVacancy
import NoFourOnACircleV3_2_FixedMomentRate

namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open TwoColourPopulation MomentVacancy FirstDirections FirstSource PaperScale TwoAxisRoots
open AxisVacancy SecondGraph ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

/-- Only the geometric hypotheses on the specified labels and axes
occur in the statement delivered by the construction. -/
def MarkedVacancyLaw {c n} (E : Construction c n) :=
  ∀(slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ) (I Q : List Site) (A : Finset Axis),
    (∀a∈A,a=PaperPattern.Rejection.Pools.axis (point (direction (R n) (slot a))) (off a)) →
    I.Nodup → Q.Nodup → PaperCompatible n (R n) (markSet I) (markSet Q) →
    freeAxes n (R n) I Q A.toList → I.length+Q.length+2*A.card≤R n →
    (∀a∈A,∀g∈physicalBase n a,¬ends g⊆I.toFinset∪Q.toFinset) →
    let w:=chordWeight n E.H E.α E.β (fun a=>point (direction (R n) (slot a)))
    let L:=LocalProbeLoss.leading n E.H E.α E.β I Q
    |(n:ℝ)^(I.length+Q.length)*(vacancyMass E I Q A:ℝ)-
      ((L*(∏a∈A,(1-(∑g∈physicalBase n a,w a g))):ℚ):ℝ)| ≤ ∑S∈A.powerset,queryError E I Q S

/-- At every fixed original bandwidth, a single actual grid population
obeys all the marked multi-axis vacancy laws simultaneously. -/
theorem paper_marked_parameters {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∃E : Construction c n,PatternLaw E ∧ MarkedVacancyLaw E ∧
      (0≤E.α ∧ E.α≤1) ∧ (0≤E.β ∧ E.β≤1) ∧ 2*W E.H≤n := by
  have grow : ∀ᶠ n : ℕ in Filter.atTop,32≤(n:ℝ)^(1/100000:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0<(1/100000:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 32
  filter_upwards [two_layer_theorem cp,width_power cp 4 (by decide),grow,Filter.eventually_ge_atTop (32^2:ℕ)] with n law width big many
  obtain ⟨E,as',bs',_,_,pattern⟩:=law
  have np : (1:ℝ)≤n:=by exact_mod_cast E.positive
  have non:=zero_le_one.trans np
  have down : (n:ℝ)^(-(1/100000):ℝ)≤1/32 := by
    rw [Real.rpow_neg non];simpa only [one_div] using inv_anti₀ (by norm_num) big
  have zp:=Real.rpow_nonneg non (-(1/100000):ℝ)
  have aiR : 0≤(E.α:ℝ) ∧ (E.α:ℝ)≤1:=by constructor <;> linarith only [as'.1,as'.2,down,zp]
  have ai : 0≤E.α ∧ E.α≤1 :=by exact_mod_cast aiR
  have biR : 0≤(E.β:ℝ) ∧ (E.β:ℝ)≤1:=by constructor <;> linarith only [bs'.1,bs'.2,down,zp]
  have bi : 0≤E.β ∧ E.β≤1 :=by exact_mod_cast biR
  have H1 : (1:ℝ)≤E.H:=by exact_mod_cast (show (1:ℚ)≤E.H by linarith only [E.width])
  have H0 := zero_le_one.trans H1
  have sqrt : (n:ℝ)^(1/1000:ℝ)≤Real.sqrt n := by
    rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le np (by norm_num)
  have root32 : (32:ℝ)≤Real.sqrt n := (Real.le_sqrt (by norm_num) non).mpr (by exact_mod_cast many)
  have reach : (32:ℝ)*(n:ℝ)^(1/1000:ℝ)≤n :=
    (mul_le_mul (le_refl (32:ℝ)) sqrt (Real.rpow_nonneg non _) (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right root32 (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt non))
  have small : 2*W E.H≤n := by
    have scalar:=calc
      (2:ℝ)*(1+(E.H:ℝ))^4 ≤ 2*(2*(E.H:ℝ))^4 := by gcongr;linarith
      _ = 32*(E.H:ℝ)^4 := by ring
      _ ≤ 32*(n:ℝ)^(1/1000:ℝ) := mul_le_mul_of_nonneg_left (width E) (by norm_num)
      _ ≤ _ := reach
    exact_mod_cast scalar
  refine ⟨E,pattern,?_,ai,bi,small⟩
  intro slot off I Q A ax di dq ok fr dim clean
  have r1:=E.window.positiveR
  have rk:=E.window.rank
  have cut : (I.toFinset∪Q.toFinset).card+4≤(B n)^10001 := by
    have card := (Finset.card_union_le I.toFinset Q.toFinset).trans (Nat.add_le_add (List.toFinset_card_le I) (List.toFinset_card_le Q))
    have rsmall : R n+4≤B n:=by nlinarith [Nat.one_le_pow 2 (R n) r1]
    exact (by omega : (I.toFinset∪Q.toFinset).card+4≤B n).trans (Nat.le_self_pow (by decide : 10001≠0) _)
  exact fixed_mark_vacancies E pattern ai bi slot off I Q A ax di dq ok fr dim small cut clean

theorem paper_marked_vacancies {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∃E : Construction c n,PatternLaw E ∧ MarkedVacancyLaw E := by
  filter_upwards [paper_marked_parameters cp] with n h
  obtain ⟨E,law,vac,_⟩:=h
  exact ⟨E,law,vac⟩

end
end NoFourCircle.ThirdLayer.LocalProbeLoss
