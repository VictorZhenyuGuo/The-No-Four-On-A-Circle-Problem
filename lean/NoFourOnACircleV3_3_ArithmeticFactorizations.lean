import NoFourOnACircleV3_3_ArithmeticDivisors
import Mathlib.Data.Fintype.BigOperators

/-! # Counting tuples of divisors and multiplicative decompositions

These bounds supply the subpower multiplicity estimate for any fixed number
of integer factors. They do not assert a bound on cyclic quadrilaterals.
-/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

/-- All ordered decompositions into `k` nonzero factors. -/
def factorizations (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => n.divisors).filter fun f => ∏ i, f i = n

/-- Each coordinate of a nonzero product is a divisor of that product. -/
theorem mem_factorizations {k n : ℕ} (hn : n ≠ 0) (f : Fin k → ℕ) :
    f ∈ factorizations k n ↔ ∏ i, f i = n := by
  classical
  simp only [factorizations,Finset.mem_filter,Fintype.mem_piFinset]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun i => Nat.mem_divisors.mpr ⟨?_,hn⟩,h⟩
    rw [← h]
    exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)

/-- Ignoring the product constraint gives an elementary upper bound. -/
theorem factorizations_card_le (k n : ℕ) :
    (factorizations k n).card ≤ n.divisors.card ^ k := by
  classical
  calc
    _ ≤ (Fintype.piFinset fun _ : Fin k => n.divisors).card := Finset.card_filter_le _ _
    _ = _ := Fintype.card_piFinset_const _ _

/-- Any fixed power of the divisor count still has subpower growth. -/
theorem divisor_card_pow_subpower (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ^ k ≤ C * (n : ℝ) ^ ε := by
  by_cases kz : k = 0
  · subst k
    refine ⟨1,by norm_num,fun n hn => ?_⟩
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    simpa using Real.one_le_rpow n1 hε.le
  · have kp : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero kz
    obtain ⟨C,cp,bound⟩ := divisor_card_subpower (ε / k) (div_pos hε kp)
    refine ⟨C ^ k,pow_pos cp _,fun n hn => ?_⟩
    have h := pow_le_pow_left₀ (Nat.cast_nonneg n.divisors.card) (bound n hn) k
    rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),div_mul_cancel₀ _ (ne_of_gt kp)] at h
    exact h

/-- Ordered multiplicative decompositions into any fixed number of factors
are uniformly bounded by every positive power. -/
theorem factorizations_card_subpower (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      ((factorizations k n).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C,cp,bound⟩ := divisor_card_pow_subpower k ε hε
  refine ⟨C,cp,fun n hn => ?_⟩
  have h : ((factorizations k n).card : ℝ) ≤ (n.divisors.card : ℝ) ^ k := by
    exact_mod_cast factorizations_card_le k n
  exact h.trans (bound n hn)

end
end NoFourCircle.Arithmetic
