import NoFourOnACircleV3_3_ArithmeticDivisors
import Mathlib.Data.Nat.Log

/-! # Absorbing the number of dyadic intervals into a positive power -/
namespace NoFourCircle.Arithmetic
noncomputable section

theorem log2_add_one_subpower (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,n≠0→(n.log2+1:ℝ)≤C*(n:ℝ)^ε := by
  let b : ℝ := (2:ℝ)^ε
  have b1 : 1<b := Real.one_lt_rpow (by norm_num) ep
  have cp : 0<b/(b-1) := div_pos (lt_trans zero_lt_one b1) (sub_pos.mpr b1)
  refine ⟨b/(b-1),cp,?_⟩
  intro n nn
  have low : (2:ℝ)^n.log2≤n := by exact_mod_cast Nat.log2_self_le nn
  have eq : b^n.log2=((2:ℝ)^n.log2)^ε := by
    dsimp [b]
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  exact (linear_le_geometric b b1 n.log2).trans (by
    rw [eq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) low ep.le) cp.le)

end
end NoFourCircle.Arithmetic
