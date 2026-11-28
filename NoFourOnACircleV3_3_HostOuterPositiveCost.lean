import NoFourOnACircleV3_3_HostMergedRootLines
import NoFourOnACircleV3_3_HostRecordCosts

/-! # Summing every complete positive line assignment with frozen labels -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PaperScale HostFrozenLine TwoColourPopulation MergedRootLines
noncomputable section
attribute [local instance] Classical.propDecidable

def retainsOption {ι : Type*} (x y : Option ι) : Prop := ∀u,x=some u→y=some u

def extendsRecord {r n host p q U V} (P F : @Table r n host p q U V) : Prop :=
  ∀i,retainsOption (P i).1 (F i).1 ∧ retainsOption (P i).2 (F i).2

private theorem keeps {ι : Type*} [DecidableEq ι] {x y : Option ι} (h : retainsOption x y) : |sign x y|=1 := by
  cases x with
  | none=>cases y <;> norm_num [sign]
  | some a=>rw [h a rfl];simp [sign]

theorem extension_unit {r n host p q U V} (P F : @Table r n host p q U V) (h : extendsRecord P F) :
    |coefficient (demands n host p q U V P) F|=1 := by
  rw [coefficient,Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [coeff,abs_mul]
  change |sign (P i).1 (F i).1| * |sign (P i).2 (F i).2|=1
  rw [keeps (h i).1,keeps (h i).2,mul_one]

/-- An outer sum over all observed or formal positive tables, with any
specified label entries retained. Additional unprescribed positive marks
are charged by n to their full multiplicity even on a formal diagonal. -/
theorem positive_table_cost {r n host p q U V} (nn : 0<n) (P : @Table r n host p q U V) (B : Finset (Table n host p q U V))
    (extend : ∀F∈B,extendsRecord P F) :
    (∑F∈B,1/(n:ℚ)^prescribed (demands n host p q U V F))≤
      4^(Fintype.card (Slots p q U V))/(n:ℚ)^prescribed (demands n host p q U V P) := by
  let D:=demands n host p q U V P
  have hs (F : Table n host p q U V) (hF : F∈B) : |∏i,coeff (D i) (F i)|=1 := extension_unit P F (extend F hF)
  have existn := full_cost D nn (fun k=>dirs_nonzero _ (demands_heavy n host p q U V P k))
  have same (F : Table n host p q U V) (hF : F∈B) : 1/(n:ℚ)^prescribed (demands n host p q U V F)=
      |∏i,coeff (D i) (F i)|/(n:ℚ)^(∑i,size (F i).1 (F i).2) := by rw [hs F hF];rfl
  rw [Finset.sum_congr rfl same]
  apply le_trans _ existn
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro F _
    exact @Finset.mem_univ _ ?_ F
  · intro F _ _
    exact div_nonneg (abs_nonneg _) (by positivity)

/-- Weight and any bounded residual coefficient may remain inside the
sum, including record-dependent signed contributions from both roots. -/
theorem weighted_table_cost {r n host p q U V} (nn : 0<n) (P : @Table r n host p q U V) (B : Finset (Table n host p q U V))
    (extend : ∀F∈B,extendsRecord P F) (G : Table n host p q U V→ℝ) (K : ℝ) (kp : 0≤K)
    (bound : ∀F∈B,|G F|≤K/(n:ℝ)^prescribed (demands n host p q U V F)) :
    |∑F∈B,G F|≤K*4^(Fintype.card (Slots p q U V))/(n:ℝ)^prescribed (demands n host p q U V P) := by
  have s:=(Rat.cast_le (K:=ℝ)).mpr (positive_table_cost nn P B extend)
  simp only [Rat.cast_sum,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one] at s
  have v:=mul_le_mul_of_nonneg_left s kp
  rw [Finset.mul_sum] at v
  apply (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum bound).trans ?_)
  simpa only [←mul_div_assoc,mul_one] using v

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
