import NoFourOnACircleV3_3_ArithmeticFactorizations
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # A five-variable Rankin bound for the diameter count

The finite tail estimate is proved from five convergent p-series. No circle or
cyclic-quadrilateral counting estimate is assumed.
-/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

/-- A finite collection of tuples is bounded by the product of the full
nonnegative one-dimensional series, without assuming any independence. -/
theorem finite_product_sum_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ → ℝ) (positive : ∀i n,0≤f i n) (summable : ∀i,Summable (f i))
    (T : Finset (ι → ℕ)) :
    (∑v∈T,∏i,f i (v i)) ≤ ∏i,∑'m,f i m := by
  classical
  let S (i : ι) := T.image (fun v => v i)
  have cover : T ⊆ Fintype.piFinset S := by
    intro v hv
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ hv)
  calc
    _ ≤ ∑v∈Fintype.piFinset S,∏i,f i (v i) :=
      Finset.sum_le_sum_of_subset_of_nonneg cover (fun v _ _ => Finset.prod_nonneg (fun i _ => positive i _))
    _ = ∏i,∑m∈S i,f i m := (Finset.prod_univ_sum S f).symm
    _ ≤ _ := Finset.prod_le_prod (fun i _ => Finset.sum_nonneg (fun m _ => positive i m))
      (fun i _ => Summable.sum_le_tsum (S i) (fun m _ => positive i m) (summable i))

private def rankinDegree : Fin 5 → ℕ := ![1,1,1,3,1]
private def rankinBase (ε : ℝ) : Fin 5 → ℝ := ![-2,-2,-2,-4,ε/2-2]
private def rankinTail (ε : ℝ) (i : Fin 5) : ℝ := (rankinDegree i:ℝ)*(1-ε)+rankinBase ε i

private theorem tail_summable {ε : ℝ} (ep : 0<ε) (i : Fin 5) :
    Summable (fun m : ℕ => (m:ℝ)^(rankinTail ε i)) := by
  apply Real.summable_nat_rpow.mpr
  fin_cases i <;> norm_num [rankinTail,rankinDegree,rankinBase] <;> linarith only [ep]

private theorem rankin_scale (v : Fin 5 → ℕ) :
    (∏i:Fin 5,(v i:ℝ)^(rankinDegree i)) =
      ((v 0*v 1*v 2:ℕ):ℝ)*(v 3:ℝ)^3*(v 4:ℝ) := by
  norm_num [rankinDegree,Fin.prod_univ_succ]
  rw [show (Fin.succ (2:Fin 4))=(3:Fin 5) by decide,
    show ((Fin.succ (2:Fin 3)).succ)=(4:Fin 5) by decide]
  ring

private theorem rankin_weight (ε : ℝ) (v : Fin 5 → ℕ) (positive : ∀i,0<v i) :
    (∏i:Fin 5,(v i:ℝ)^(rankinBase ε i)) =
      (v 4:ℝ)^(ε/2)/(((v 0*v 1*v 2:ℕ):ℝ)^2*(v 3:ℝ)^4*(v 4:ℝ)^2) := by
  have vp (i : Fin 5) : (0:ℝ)<v i := by exact_mod_cast positive i
  have neg2 (i : Fin 5) : (v i:ℝ)^(-2:ℝ)=1/(v i:ℝ)^2 := by
    rw [Real.rpow_neg (vp i).le]
    norm_num
  have neg4 : (v 3:ℝ)^(-4:ℝ)=1/(v 3:ℝ)^4 := by
    rw [Real.rpow_neg (vp 3).le]
    norm_num
  have last : (v 4:ℝ)^(ε/2-2)=(v 4:ℝ)^(ε/2)/(v 4:ℝ)^2 := by
    rw [Real.rpow_sub (vp 4)]
    norm_num
  simp only [Fin.prod_univ_succ,rankinBase,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.prod_univ_zero,mul_one]
  simp only [←mul_assoc]
  change (v 0:ℝ)^(-2:ℝ)*(v 1:ℝ)^(-2:ℝ)*(v 2:ℝ)^(-2:ℝ)*(v 3:ℝ)^(-4:ℝ)*
    (v 4:ℝ)^(ε/2-2) = _
  rw [neg2,neg2,neg2,neg4,last]
  push_cast
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev,one_mul]
  ring

private theorem rankin_factor (ε : ℝ) (v : Fin 5 → ℕ) (positive : ∀i,0<v i) :
    (∏i:Fin 5,(v i:ℝ)^(rankinDegree i))^(1-ε) *
        (∏i:Fin 5,(v i:ℝ)^(rankinBase ε i)) =
      ∏i:Fin 5,(v i:ℝ)^(rankinTail ε i) := by
  rw [←Real.finset_prod_rpow (s:=Finset.univ) (f:=fun i:Fin 5 => (v i:ℝ)^(rankinDegree i))
    (fun i _ => pow_nonneg (Nat.cast_nonneg _) _) (1-ε),←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have vp : (0:ℝ)<v i := by exact_mod_cast positive i
  rw [←Real.rpow_natCast_mul vp.le,←Real.rpow_add vp]
  rfl

private theorem rankin_pointwise {ε D : ℝ} (_ep : 0<ε) (e1 : ε<1) (dp : 0<D)
    (v : Fin 5 → ℕ) (positive : ∀i,0<v i)
    (large : D≤8*((v 0*v 1*v 2:ℕ):ℝ)*(v 3:ℝ)^3*(v 4:ℝ)) :
    (v 4:ℝ)^(ε/2)/(((v 0*v 1*v 2:ℕ):ℝ)^2*(v 3:ℝ)^4*(v 4:ℝ)^2) ≤
      (8:ℝ)^(1-ε)*D^(-1+ε)*(∏i:Fin 5,(v i:ℝ)^(rankinTail ε i)) := by
  let U : ℝ := ∏i:Fin 5,(v i:ℝ)^(rankinDegree i)
  let w : ℝ := ∏i:Fin 5,(v i:ℝ)^(rankinBase ε i)
  have U0 : 0≤U := Finset.prod_nonneg (fun i _ => pow_nonneg (Nat.cast_nonneg _) _)
  have w0 : 0≤w := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have scale : D≤8*U := by dsimp only [U];rw [rankin_scale];nlinarith only [large]
  have power := Real.rpow_le_rpow dp.le scale (by linarith only [e1] : 0≤1-ε)
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤8) U0] at power
  have bound := mul_le_mul_of_nonneg_right power w0
  have factor := rankin_factor ε v positive
  change U^(1-ε)*w=∏i:Fin 5,(v i:ℝ)^(rankinTail ε i) at factor
  have inverse : (D^(1-ε))⁻¹=D^(-1+ε) := by
    rw [←Real.rpow_neg dp.le]
    congr 1
    ring
  have divided : w≤((8:ℝ)^(1-ε)*(∏i:Fin 5,(v i:ℝ)^(rankinTail ε i)))/D^(1-ε) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos dp _)).mpr
    calc
      _ = D^(1-ε)*w := mul_comm _ _
      _ ≤ ((8:ℝ)^(1-ε)*U^(1-ε))*w := bound
      _ = _ := by rw [mul_assoc,factor]
  dsimp only [w] at divided
  rw [rankin_weight ε v positive] at divided
  exact divided.trans_eq (by rw [div_eq_mul_inv,inverse];ring)

/-- Rankin's trick for the five actual scale parameters (c₁,c₂,c₃,e,n).
The constant depends only on ε, uniformly over every finite collection of
positive tuples in the indicated tail. -/
theorem rankin_five_tail {ε : ℝ} (ep : 0<ε) (e1 : ε<1) :
    ∃C : ℝ,0<C ∧ ∀D : ℝ,1≤D → ∀T : Finset (Fin 5 → ℕ),
      (∀v∈T,∀i,0<v i) →
      (∀v∈T,D≤8*((v 0*v 1*v 2:ℕ):ℝ)*(v 3:ℝ)^3*(v 4:ℝ)) →
      (∑v∈T,(v 4:ℝ)^(ε/2)/(((v 0*v 1*v 2:ℕ):ℝ)^2*(v 3:ℝ)^4*(v 4:ℝ)^2)) ≤
        C*D^(-1+ε) := by
  let K : ℝ := ∏i:Fin 5,∑'m:ℕ,(m:ℝ)^(rankinTail ε i)
  let C : ℝ := |(8:ℝ)^(1-ε)*K|+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro D d1 T positive large
  have dp : 0<D := zero_lt_one.trans_le d1
  have finite := finite_product_sum_le (fun i:Fin 5 => fun m:ℕ => (m:ℝ)^(rankinTail ε i))
    (fun _ m => Real.rpow_nonneg (Nat.cast_nonneg m) _) (tail_summable ep) T
  have point := Finset.sum_le_sum (s:=T) (fun v hv => rankin_pointwise ep e1 dp v (positive v hv) (large v hv))
  rw [←Finset.mul_sum] at point
  apply point.trans
  have Kbound := mul_le_mul_of_nonneg_left finite
    (mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤8) (1-ε)) (Real.rpow_nonneg dp.le (-1+ε)))
  apply Kbound.trans
  have reserve : (8:ℝ)^(1-ε)*K≤C := (le_abs_self _).trans (by dsimp [C];linarith only [le_refl (|(8:ℝ)^(1-ε)*K|)])
  exact (by simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_right reserve (Real.rpow_nonneg dp.le (-1+ε)))

end
end NoFourCircle.Arithmetic
