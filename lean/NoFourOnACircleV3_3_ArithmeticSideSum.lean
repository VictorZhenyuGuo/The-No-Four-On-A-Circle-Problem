import NoFourOnACircleV3_3_ArithmeticSideParameters
import NoFourOnACircleV3_3_ArithmeticRankin
import NoFourOnACircleV3_3_ArithmeticLogarithms

/-! # Weighted finite parameter sums for the HK side factors -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

/-- Any fixed-dimensional positive harmonic box has subpower mass. -/
theorem harmonic_box_subpower (k : ℕ) (kp : 0 < k) (ε : ℝ) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ T : Finset (Fin k → ℕ),
      (∀ v ∈ T, ∀ i, 0 < v i ∧ v i ≤ N) →
      (∑ v ∈ T, 1/(∏ i, (v i:ℝ))) ≤ C*(N:ℝ)^ε := by
  let η := ε/k
  have kp' : (0:ℝ) < k := by exact_mod_cast kp
  have hp : 0 < η := div_pos ep kp'
  let f := fun n : ℕ => (n:ℝ)^(-1-η)
  have nn (n) : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have summable : Summable f := Real.summable_nat_rpow.mpr (by dsimp only [η]; linarith only [hp])
  let B := (∑' n, f n)^k
  have bn : 0 ≤ B := pow_nonneg (tsum_nonneg nn) _
  refine ⟨B+1,by linarith,fun N n1 T bounds => ?_⟩
  have np : (0:ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one n1
  have localBound (n : ℕ) (pos : 0 < n) (size : n ≤ N) :
      1/(n:ℝ) ≤ (N:ℝ)^η*f n := by
    have pn : (0:ℝ) < n := by exact_mod_cast pos
    have eq : 1/(n:ℝ) = (n:ℝ)^η*f n := by
      dsimp only [f]
      rw [←Real.rpow_add pn]
      norm_num [Real.rpow_neg_one]
    rw [eq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow pn.le (by exact_mod_cast size) hp.le) (nn n)
  have weight (v) (hv : v ∈ T) : 1/(∏ i, (v i:ℝ)) ≤ (N:ℝ)^ε*∏ i, f (v i) := by
    calc
      _ = ∏ i, 1/(v i:ℝ) := by simp only [one_div,Finset.prod_inv_distrib]
      _ ≤ ∏ i, ((N:ℝ)^η*f (v i)) := Finset.prod_le_prod
        (fun i _ => by positivity) (fun i _ => localBound _ (bounds v hv i).1 (bounds v hv i).2)
      _ = (N:ℝ)^ε*∏ i, f (v i) := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        congr 1
        rw [←Real.rpow_mul_natCast np.le]
        congr 1
        exact div_mul_cancel₀ ε kp'.ne'
  have raw := finite_product_sum_le (fun _ : Fin k => f) (fun _ => nn) (fun _ => summable) T
  have raw' : (∑ v∈T,∏ i,f (v i)) ≤ B := by simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using raw
  calc
    _ ≤ ∑ v∈T,(N:ℝ)^ε*∏ i,f (v i) := Finset.sum_le_sum weight
    _ = (N:ℝ)^ε*(∑ v∈T,∏ i,f (v i)) := by rw [Finset.mul_sum]
    _ ≤ (N:ℝ)^ε*B := mul_le_mul_of_nonneg_left raw' (Real.rpow_nonneg np.le _)
    _ ≤ _ := by nlinarith only [Real.rpow_nonneg np.le ε]

end
end NoFourCircle.Arithmetic
