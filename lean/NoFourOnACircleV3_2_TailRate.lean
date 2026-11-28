import NoFourOnACircleV3_2_ExponentialTail

namespace NoFourCircle.SecondGraph
open FirstLineGraph PaperScale Filter Real

theorem exp_le_reciprocal : ∀ᶠ n : ℕ in atTop, Real.exp (-(n:ℝ)^(4/5:ℝ))≤1/(n:ℝ) := by
  have grow : ∀ᶠ n : ℕ in atTop, 3≤(n:ℝ)^(2/5:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0<(2/5:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [grow,eventually_ge_atTop (1:ℕ)] with n h hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have l:=Real.log_le_rpow_div np.le (by norm_num : 0<(2/5:ℝ))
  have b:=mul_le_mul_of_nonneg_left h (Real.rpow_nonneg np.le (2/5:ℝ))
  rw [←Real.rpow_add np,show (2/5:ℝ)+2/5=4/5 by norm_num] at b
  have a : Real.log n≤(n:ℝ)^(4/5:ℝ) := by linarith only [l,b,Real.rpow_nonneg np.le (2/5)]
  simpa only [Real.exp_neg,Real.exp_log np,one_div] using Real.exp_le_exp.mpr (neg_le_neg a)

theorem thinning_reciprocal : ∀ᶠ n : ℕ in atTop, ∀(old : Finset (Site n)) (H σ : ℚ) (hp : 2<H),
    0≤σ → σ≤1 → (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ) → (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ) →
    failMass old H σ hp≤1/(n:ℚ) := by
  filter_upwards [thinning_exponential,exp_le_reciprocal] with n oldTail est
  intro old H σ hp nn h1 scales cut
  apply (Rat.cast_le (K:=ℝ)).mp
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using (oldTail old H σ hp nn h1 scales cut).trans est

end NoFourCircle.SecondGraph
