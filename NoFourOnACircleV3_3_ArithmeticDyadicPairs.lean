import NoFourOnACircleV3_3_ArithmeticCongruence
import Mathlib.Data.Nat.Log

/-! # Product bounds for primitive Gaussian pairs -/
namespace NoFourCircle.Arithmetic
noncomputable section

/-- Dyadic decomposition converts the uniform polydisc bound into a
product-of-norms bound. The logarithmic factor is completely explicit. -/
theorem primitive_gaussian_product_count (S : Finset GaussianPair) (m : GaussianInt)
    (mn : m≠0) (P : ℕ)
    (primitive : ∀ z∈S,IsCoprime z.1 z.2)
    (modulus : ∀ z∈S,∀ w∈S,m∣gaussianDet z w)
    (positive : ∀ z∈S,z.1≠0 ∧ z.2≠0)
    (product : ∀ z∈S,gaussianNorm z.1*gaussianNorm z.2≤P) :
    S.card*gaussianNorm m≤(P.log2+1)*(4*gaussianNorm m+93312*P) := by
  classical
  let shell := fun z : GaussianPair => (gaussianNorm z.1).log2
  let J := S.image shell
  have shells : J⊆Finset.range (P.log2+1) := by
    intro j hj
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hj
    have yp : 0<gaussianNorm z.2 := Nat.pos_of_ne_zero
      ((gaussianNorm_eq_zero z.2).not.mpr (positive z hz).2)
    have xP : gaussianNorm z.1≤P := (Nat.le_mul_of_pos_right _ yp).trans (product z hz)
    have logs : (gaussianNorm z.1).log2≤P.log2 := by
      simp only [Nat.log2_eq_log_two]
      exact Nat.log_mono_right xP
    exact Finset.mem_range.mpr (by dsimp [shell];omega)
  have each (j : ℕ) : (S.filter (fun z => shell z=j)).card*gaussianNorm m≤
      4*gaussianNorm m+93312*P := by
    let T := S.filter (fun z => shell z=j)
    have xy : 2^(j+1)*(P/2^j)≤2*P := by
      have h := Nat.div_mul_le_self P (2^j)
      rw [pow_succ]
      nlinarith only [h]
    have xb : ∀ z∈T,gaussianNorm z.1≤2^(j+1) := by
        intro z hz
        have hs := Finset.mem_filter.mp hz
        have xp : gaussianNorm z.1≠0 := (gaussianNorm_eq_zero z.1).not.mpr (positive z hs.1).1
        have index : (gaussianNorm z.1).log2=j := hs.2
        have h := (Nat.log2_lt xp).mp (show (gaussianNorm z.1).log2<j+1 by omega)
        exact h.le
    have yb : ∀ z∈T,gaussianNorm z.2≤P/2^j := by
        intro z hz
        have hs := Finset.mem_filter.mp hz
        have xp : gaussianNorm z.1≠0 := (gaussianNorm_eq_zero z.1).not.mpr (positive z hs.1).1
        have index : (gaussianNorm z.1).log2=j := hs.2
        have low : 2^j≤gaussianNorm z.1 := by simpa only [index] using Nat.log2_self_le xp
        apply (Nat.le_div_iff_mul_le (by positivity : 0<2^j)).mpr
        have h := Nat.mul_le_mul_right (gaussianNorm z.2) low
        nlinarith only [h,product z hs.1]
    have bound := primitive_gaussian_pair_count T
      (fun z hz => primitive z (Finset.mem_filter.mp hz).1) m mn
      (fun z hz w hw => modulus z (Finset.mem_filter.mp hz).1 w (Finset.mem_filter.mp hw).1)
      (2^(j+1)) (P/2^j) (fun z hz => ⟨xb z hz,yb z hz⟩)
    change T.card*gaussianNorm m≤_
    nlinarith only [bound,xy]
  have cards := Finset.card_eq_sum_card_image shell S
  have jcard : J.card≤P.log2+1 := by simpa using Finset.card_le_card shells
  calc
    S.card*gaussianNorm m = ∑ j∈J,(S.filter (fun z => shell z=j)).card*gaussianNorm m := by
      rw [cards,Finset.sum_mul]
    _ ≤ ∑ _j∈J,(4*gaussianNorm m+93312*P) := Finset.sum_le_sum (fun j _ => each j)
    _ = J.card*(4*gaussianNorm m+93312*P) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ jcard

/-- A weighted product constraint preserves the same logarithmic factor
and avoids introducing a floor into subsequent arithmetic sums. -/
theorem primitive_gaussian_weighted_product_count
    (S : Finset GaussianPair) (m : GaussianInt) (mn : m≠0) (W R : ℕ) (wp : 0<W)
    (primitive : ∀ z∈S,IsCoprime z.1 z.2)
    (modulus : ∀ z∈S,∀ w∈S,m∣gaussianDet z w)
    (positive : ∀ z∈S,z.1≠0 ∧ z.2≠0)
    (product : ∀ z∈S,W*(gaussianNorm z.1*gaussianNorm z.2)≤R) :
    S.card*gaussianNorm m*W≤(R.log2+1)*(4*gaussianNorm m*W+93312*R) := by
  have prod (z : GaussianPair) (hz : z∈S) : gaussianNorm z.1*gaussianNorm z.2≤R/W := by
    apply (Nat.le_div_iff_mul_le wp).mpr
    simpa only [mul_comm] using product z hz
  have base := primitive_gaussian_product_count S m mn (R/W) primitive modulus positive prod
  have logbound : (R/W).log2≤R.log2 := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.div_le_self R W)
  have multiplied := Nat.mul_le_mul_right W base
  have rwbound : R/W*W≤R := Nat.div_mul_le_self R W
  calc
    S.card*gaussianNorm m*W ≤ ((R/W).log2+1)*(4*gaussianNorm m+93312*(R/W))*W := multiplied
    _ = ((R/W).log2+1)*(4*gaussianNorm m*W+93312*(R/W*W)) := by ring
    _ ≤ (R.log2+1)*(4*gaussianNorm m*W+93312*R) :=
      Nat.mul_le_mul (Nat.add_le_add_right logbound 1)
        (Nat.add_le_add_left (Nat.mul_le_mul_left 93312 rwbound) _)

end
end NoFourCircle.Arithmetic
