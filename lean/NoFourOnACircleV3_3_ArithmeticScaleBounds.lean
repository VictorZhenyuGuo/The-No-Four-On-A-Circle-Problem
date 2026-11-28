import NoFourOnACircleV3_3_ArithmeticGaussianSeries
import Mathlib.Data.Nat.Sqrt

/-! # Removing a common Gaussian factor without radius rounding losses -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

/-- An integer radius safely above the quotient norm budget. -/
def quotientRadius (R z : ℕ) : ℕ := Nat.sqrt (R^2/z)+1

theorem quotientRadius_pos (R z : ℕ) : 0<quotientRadius R z := Nat.succ_pos _

theorem quotientRadius_covers (R z n : ℕ) (zp : 0<z) (bound : z*n≤R^2) :
    n≤(quotientRadius R z)^2 := by
  have h : n≤R^2/z := (Nat.le_div_iff_mul_le zp).mpr (by nlinarith only [bound])
  exact h.trans (by simpa only [quotientRadius,Nat.succ_eq_add_one] using (Nat.lt_succ_sqrt' (R^2/z)).le)

/-- The rounding radius costs at most a factor four in squared scale. -/
theorem quotientRadius_square_bound (R z : ℕ) (zp : 0<z) (bound : z≤R^2) :
    (quotientRadius R z)^2*z≤4*R^2 := by
  have q1 : 1≤R^2/z := (Nat.le_div_iff_mul_le zp).mpr (by simpa using bound)
  have k1 : 1≤Nat.sqrt (R^2/z) := (Nat.le_sqrt').mpr (by simpa using q1)
  have h := Nat.sqrt_le' (R^2/z)
  have square : (quotientRadius R z)^2≤4*(R^2/z) := by
    dsimp only [quotientRadius]
    nlinarith only [h,k1,sq_nonneg ((Nat.sqrt (R^2/z):ℤ)-1)]
  have times := Nat.mul_le_mul_right z square
  have division := Nat.div_mul_le_self (R^2) z
  nlinarith only [times,division]

theorem quotientRadius_rpow_bound (R z : ℕ) (zp : 0<z) (bound : z≤R^2)
    (a : ℝ) (an : 0≤a) :
    (quotientRadius R z:ℝ)^a≤(2:ℝ)^a*(R:ℝ)^a*(z:ℝ)^(-a/2) := by
  have zr : (0:ℝ)<z := by exact_mod_cast zp
  have square : (quotientRadius R z:ℝ)^2≤4*(R:ℝ)^2/(z:ℝ) := by
    apply (le_div_iff₀ zr).mpr
    exact_mod_cast quotientRadius_square_bound R z zp bound
  have raw := Real.rpow_le_rpow (sq_nonneg (quotientRadius R z:ℝ)) square (by linarith : 0≤a/2)
  have left : ((quotientRadius R z:ℝ)^2)^(a/2)=(quotientRadius R z:ℝ)^a := by
    rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    congr 1
    norm_num
    ring
  have right : (4*(R:ℝ)^2/(z:ℝ))^(a/2)=(2:ℝ)^a*(R:ℝ)^a*(z:ℝ)^(-a/2) := by
    rw [div_eq_mul_inv,Real.mul_rpow (by positivity : (0:ℝ)≤4*(R:ℝ)^2) (by positivity),
      Real.mul_rpow (by norm_num : (0:ℝ)≤4) (sq_nonneg _),
      Real.inv_rpow zr.le,←Real.rpow_neg zr.le]
    have rr : ((R:ℝ)^2)^(a/2)=(R:ℝ)^a := by
      rw [←Real.rpow_natCast_mul (Nat.cast_nonneg _)]
      congr 1
      norm_num
      ring
    have tw : (4:ℝ)^(a/2)=(2:ℝ)^a := by
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
      congr 1
      norm_num
      ring
    rw [rr,tw]
    congr 2
    ring
  simpa only [left,right] using raw

/-- Any primitive radius bound of exponent greater than two survives
summation over all possible nonzero common Gaussian factors. -/
theorem gaussian_quotient_radius_sum (a : ℝ) (ap : 2<a) :
    ∃ C : ℝ,0<C ∧ ∀ R : ℕ,∀ G : Finset GaussianInt,
      (∀ z∈G,z≠0 ∧ gaussianNorm z≤R^2) →
      (∑ z∈G,(quotientRadius R (gaussianNorm z):ℝ)^a)≤C*(R:ℝ)^a := by
  obtain ⟨K,kp,series⟩ := gaussian_norm_negative_power_sum (a/2) (by linarith)
  refine ⟨(2:ℝ)^a*K,by positivity,fun R G bounds => ?_⟩
  have raw := series G (fun z hz => (bounds z hz).1)
  calc
    _ ≤ ∑ z∈G,((2:ℝ)^a*(R:ℝ)^a)*(gaussianNorm z:ℝ)^(-a/2) := Finset.sum_le_sum (by
      intro z hz
      exact quotientRadius_rpow_bound R (gaussianNorm z)
        (Nat.pos_of_ne_zero ((gaussianNorm_eq_zero z).not.mpr (bounds z hz).1))
        (bounds z hz).2 a (by linarith))
    _ = ((2:ℝ)^a*(R:ℝ)^a)*(∑ z∈G,(gaussianNorm z:ℝ)^(-(a/2))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [neg_div]
    _ ≤ ((2:ℝ)^a*(R:ℝ)^a)*K := mul_le_mul_of_nonneg_left raw (by positivity)
    _ = ((2:ℝ)^a*K)*(R:ℝ)^a := by ring

end
end NoFourCircle.Arithmetic
