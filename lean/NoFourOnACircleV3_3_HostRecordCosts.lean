import NoFourOnACircleV3_3_HostJointRecords

/-! # Absolute coefficient cost of the full independent expansion of line records -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

theorem one_cost {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (nn : 0<n) (N : Fintype.card ι≤n) (x : Option ι) :
    (∑u : Option ι,|sign x u|/(n:ℚ)^u.toList.length) ≤ 2/(n:ℚ)^x.toList.length := by
  have h : (0:ℚ)<n:=by exact_mod_cast nn
  cases x with
  | none =>
    simp only [Fintype.sum_option,sign,abs_one,abs_neg,Option.toList_none,List.length_nil,pow_zero,div_one,Option.toList_some,
      List.length_cons,Nat.zero_add,pow_one,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    have le : (Fintype.card ι:ℚ)≤n:=by exact_mod_cast N
    rw [mul_one_div];exact (show 1+(Fintype.card ι:ℚ)/n≤1+1 by gcongr;exact (div_le_one h).mpr le).trans_eq (by norm_num)
  | some x =>
    rw [Fintype.sum_option]
    simp [sign]
    rw [Finset.sum_eq_single x]
    · simpa using div_le_div_of_nonneg_right (by norm_num : (1:ℚ)≤2) h.le
    · intro y _ ne;simp [ne.symm]
    · simp

theorem local_cost {n host} (r : Demand n host) (nn : 0<n) (hd : (r.d).x≠0 ∨ (r.d).y≠0) :
    (∑u : Entry r,|coeff r u|/(n:ℚ)^size u.1 u.2)≤4/(n:ℚ)^size r.first r.second := by
  have len : Fintype.card (line n host r.d r.p)≤n:=by
    rw [line_card]
    exact (HostKernel.line_length_le n host r.d r.p).trans (line_choice_count r.p r.d hd)
  let cost := fun (x y : Option (line n host r.d r.p))=>|sign x y|/(n:ℚ)^y.toList.length
  have one (x) : (∑y,cost x y)≤2/(n:ℚ)^x.toList.length := one_cost n nn len x
  have a0 : (0:ℚ)≤(∑y,cost r.second y):=Finset.sum_nonneg (fun _ _=>div_nonneg (abs_nonneg _) (by positivity))
  rw [Fintype.sum_prod_type]
  have each (u v : Option (line n host r.d r.p)) : |coeff r (u,v)|/(n:ℚ)^size u v=cost r.first u*cost r.second v := by
    rw [coeff,abs_mul,size,pow_add,div_mul_div_comm]
  simp_rw [each,←Finset.mul_sum,←Finset.sum_mul]
  apply (mul_le_mul (one _) (one _) a0 (by positivity)).trans_eq
  rw [size,pow_add,div_mul_div_comm];norm_num

def prescribed {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) := ∑i,size (r i).first (r i).second

/-- Summing the Section 3 cylinder error over all signed coordinate choices
retains the full n^{-s} normalization of the prescribed marks. -/
theorem full_cost {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (nn : 0<n) (hd : ∀i,(r i).d.x≠0 ∨ (r i).d.y≠0) :
    (∑u : ∀i,Entry (r i), |∏i,coeff (r i) (u i)|/(n:ℚ)^(∑i,size (u i).1 (u i).2)) ≤
      (4:ℚ)^(Fintype.card ι)/(n:ℚ)^prescribed r := by
  have one (u : ∀i,Entry (r i)) : |∏i,coeff (r i) (u i)|/(n:ℚ)^(∑i,size (u i).1 (u i).2) =
      ∏i,|coeff (r i) (u i)|/(n:ℚ)^size (u i).1 (u i).2 := by
    rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Finset.abs_prod]
  simp_rw [one];rw [←Fintype.prod_sum (f:=fun i (v : Entry (r i))=>|coeff (r i) v|/(n:ℚ)^size v.1 v.2)]
  apply (Finset.prod_le_prod (fun i _=>Finset.sum_nonneg (fun _ _=>div_nonneg (abs_nonneg _) (by positivity))) (fun i _=>local_cost (r i) nn (hd i))).trans_eq
  simp [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,prescribed]

end
end NoFourCircle.HostFrozenLine
