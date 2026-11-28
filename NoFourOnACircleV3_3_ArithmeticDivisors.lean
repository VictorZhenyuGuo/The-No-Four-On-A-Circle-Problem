import NoFourOnACircleV3_1_Asymptotics
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Subpower bounds for the divisor function

This file proves the elementary arithmetic estimate used when counting
factorizations in the cyclic-quadrilateral argument. No counting estimate
for cyclic quadrilaterals is assumed here.
-/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
open Filter
noncomputable section

/-- Encode a divisor by its prime exponents, each bounded by the corresponding
exponent in the integer being divided. -/
theorem divisor_card_le_factorization_product (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  classical
  let P := {p : ℕ // p ∈ n.primeFactors}
  let D := {d : ℕ // d ∈ n.divisors}
  have dz (d : D) : d.val ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors d.property)
  have de (d : D) : d.val.factorization ≤ n.factorization :=
    (Nat.factorization_le_iff_dvd (dz d) hn).mpr (Nat.mem_divisors.mp d.property).1
  let encode : D → (p : P) → Fin (n.factorization p.val + 1) :=
    fun d p => ⟨d.val.factorization p.val, Nat.lt_succ_of_le (de d p.val)⟩
  have injective : Function.Injective encode := by
    intro d e h
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (dz d) (dz e)
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact congrArg Fin.val (congrFun h ⟨p,hp⟩)
    · have np : n.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using hp
      have dd := de d p
      have ee := de e p
      rw [np] at dd ee
      omega
  have h := Fintype.card_le_of_injective encode injective
  simp only [D, P, Fintype.card_coe, Fintype.card_pi, Fintype.card_fin] at h
  have prodEq : (∏ p : {p : ℕ // p ∈ n.primeFactors},
      (n.factorization p.val + 1)) = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Finset.prod_coe_sort n.primeFactors (fun p => n.factorization p + 1)
  exact prodEq ▸ h

/-- An explicit bound for a linear factor by any geometric progression of
ratio greater than one. -/
theorem linear_le_geometric (b : ℝ) (hb : 1 < b) (k : ℕ) :
    (k : ℝ) + 1 ≤ (b / (b - 1)) * b ^ k := by
  have bp : 0 < b := lt_trans zero_lt_one hb
  have dp : 0 < b - 1 := sub_pos.mpr hb
  have cid : (b / (b - 1)) * (b - 1) = b := div_mul_cancel₀ _ (ne_of_gt dp)
  have c1 : 1 ≤ b / (b - 1) := (le_div_iff₀ dp).mpr (by linarith)
  induction k with
  | zero => simpa using c1
  | succ k ih =>
    have p1 : 1 ≤ b ^ k := one_le_pow₀ hb.le
    have step : 1 ≤ (b / (b - 1)) * b ^ k * (b - 1) := by
      calc
        1 ≤ b * b ^ k := one_le_mul_of_one_le_of_one_le hb.le p1
        _ = _ := by linear_combination -(b ^ k) * cid
    rw [Nat.cast_succ,pow_succ]
    nlinarith only [ih,step]

/-- The divisor function grows more slowly than every positive power, in a
uniform form valid for every nonzero natural number. -/
theorem divisor_card_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  classical
  let b : ℝ := (2 : ℝ) ^ ε
  have b1 : 1 < b := Real.one_lt_rpow (by norm_num) hε
  let C : ℝ := b / (b - 1)
  have cp : 0 < C := div_pos (lt_trans zero_lt_one b1) (sub_pos.mpr b1)
  have c1 : 1 ≤ C := (le_div_iff₀ (sub_pos.mpr b1)).mpr (by linarith)
  have grow := ((tendsto_rpow_atTop hε).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2 : ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp grow
  refine ⟨C ^ N, pow_pos cp _, ?_⟩
  intro n hn
  let S := n.primeFactors
  let weight : ℕ → ℝ := fun p => if p < N then C else 1
  have localBound (p : ℕ) (hp : p ∈ S) :
      ((n.factorization p : ℕ) + 1 : ℝ) ≤
        weight p * ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have pp : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have powerEq : ((p : ℝ) ^ (n.factorization p)) ^ ε =
        ((p : ℝ) ^ ε) ^ (n.factorization p) := by
      rw [← Real.rpow_natCast_mul pp, mul_comm, Real.rpow_mul_natCast pp]
    rw [powerEq]
    by_cases small : p < N
    · simp only [weight,if_pos small]
      exact (linear_le_geometric b b1 _).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity : 0 ≤ b)
            (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) p2 hε.le) _) cp.le)
    · simp only [weight,if_neg small,one_mul]
      have large : (2 : ℝ) ≤ (p : ℝ) ^ ε := hN p (Nat.le_of_not_gt small)
      calc
        (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ (n.factorization p) := by
          exact_mod_cast Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n := n.factorization p)))
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) large _
  have smallCount : (S.filter (fun p => p < N)).card ≤ N := by
    calc
      _ ≤ (Finset.range N).card := Finset.card_le_card (by
        intro p hp;exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = _ := Finset.card_range _
  have weights : (∏ p ∈ S, weight p) ≤ C ^ N := by
    simp only [weight,Finset.prod_ite,Finset.prod_const,one_pow,mul_one]
    exact pow_le_pow_right₀ c1 smallCount
  have factors : ∏ p ∈ S, (((p : ℝ) ^ (n.factorization p)) ^ ε) = (n : ℝ) ^ ε := by
    rw [Real.finset_prod_rpow S (fun p => (p : ℝ) ^ (n.factorization p))
      (fun p _ => pow_nonneg (Nat.cast_nonneg _) _) ε]
    congr 1
    exact_mod_cast Nat.factorization_prod_pow_eq_self hn
  have prodBound := Finset.prod_le_prod
    (fun p (_ : p ∈ S) => by positivity : ∀ p ∈ S, 0 ≤ ((n.factorization p : ℕ) + 1 : ℝ)) localBound
  rw [Finset.prod_mul_distrib,factors] at prodBound
  have start : (n.divisors.card : ℝ) ≤ ∏ p ∈ S, ((n.factorization p : ℕ) + 1 : ℝ) := by
    exact_mod_cast divisor_card_le_factorization_product n hn
  exact start.trans (prodBound.trans (mul_le_mul_of_nonneg_right weights (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

end
end NoFourCircle.Arithmetic
