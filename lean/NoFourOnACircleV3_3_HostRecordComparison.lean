import NoFourOnACircleV3_3_HostRecordCosts
import NoFourOnACircleV3_3_HostRegularRecords

/-! # Comparison of arbitrary families of complete line records

The main term is the product of independent complete-record masses. Every
remaining summand is explicitly indexed by a failed physical regularity test.
The regular part retains the entire scale of the prescribed marks. -/
namespace NoFourCircle.HostFrozenLine
open FirstSource TwoColourPopulation PaperScale HostRegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

def coefficient {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  ∏i,coeff (r i) (u i)

def trueEntry {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  E.prob (totalFirst (patternBlocks r u)) (totalSecond (patternBlocks r u))

def formalEntry {ι : Type*} [Fintype ι] {n host} (α β H : ℚ) (r : ι→Demand n host) (u : ∀i,Entry (r i)) :=
  ∏i,atom α β H (u i).1 (u i).2

def residual {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) :=
  ∑u : ∀i,Entry (r i),if regular r u then 0 else coefficient r u*(trueEntry E r u-formalEntry E.α E.β E.H r u)

theorem all_orders {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) : arity r u≤2*Fintype.card ι := by
  rw [dimension]
  have one i : size (u i).1 (u i).2≤2 := by cases (u i).1 <;> cases (u i).2 <;> simp [size]
  simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)

/-- Exact subtraction of all irregular choices, which can subsequently be
bounded on the true and the independent populations by separate witnesses. -/
theorem comparison {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (rank : 2*Fintype.card ι≤R n) (δ : ℚ) (dp : 0≤δ)
    (cap : envelope n E.H (2*Fintype.card ι)≤(δ:ℝ)) :
    |recordProb E r-(∏i,independent (r i) E.α E.β E.H)-residual E r| ≤
      δ*(4:ℚ)^(Fintype.card ι)/(n:ℚ)^prescribed r := by
  have eq : recordProb E r-(∏i,independent (r i) E.α E.β E.H)-residual E r=
      ∑u : ∀i,Entry (r i),if regular r u then coefficient r u*(trueEntry E r u-formalEntry E.α E.β E.H r u) else 0 := by
    rw [physical_product E r hd,independent_product r E.α E.β E.H E.width];unfold residual
    rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro u _;split_ifs <;> dsimp only [coefficient,trueEntry,formalEntry] <;> ring
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑u : ∀i,Entry (r i),δ*(|coefficient r u|/(n:ℚ)^(∑i,size (u i).1 (u i).2)) := by
      apply Finset.sum_le_sum;intro u _
      by_cases ok : regular r u
      · rw [if_pos ok,abs_mul,←dimension]
        have h:=regular_entry E law r hd u ok _ rank (all_orders r u) δ cap
        exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
      · rw [if_neg ok,abs_zero];positivity
    _ = δ*(∑u : ∀i,Entry (r i),|coefficient r u|/(n:ℚ)^(∑i,size (u i).1 (u i).2)) := Finset.mul_sum _ _ _ |>.symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left (full_cost r E.positive (fun i=>dirs_nonzero _ (hd i))) dp).trans_eq (by ring)

end
end NoFourCircle.HostFrozenLine
