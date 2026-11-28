import NoFourOnACircleV3_3_ArithmeticFourSets
import NoFourOnACircleV3_2_WeakAsymmetricBudget

/-! # A proved power saving for the actual square asymmetric family

The generic cutoff estimate is retained upstream. This first explicit
endpoint uses exponent 19/4, sufficient for the deletion argument.
It does not assert the sharper published exponent 134/29.
-/
namespace NoFourCircle.Arithmetic
noncomputable section
open ThirdLayer.TwoAxisRoots SquareDeletion Filter

theorem square_asymmetric_count :
    ∃ K : ℝ,0<K ∧ ∀ n : ℕ,1≤n→
      ((asymmetric n).card:ℝ)≤K*(n:ℝ)^(19/4:ℝ) := by
  obtain ⟨C,cp,cb⟩ := asymmetric_four_set_bound
  refine ⟨C*(2:ℝ)^(11/4:ℝ),by positivity,?_⟩
  intro n hn
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have subset : ((asymmetric n).card:ℝ)≤(asymmetricFour (grid n)).card := by
    exact_mod_cast Finset.card_le_card (square_subset_asymmetricFour n)
  have diameter : diameterAtMost (grid n) (2*n:ℕ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using board_diameter n
  have raw:=cb (2*n) (grid n) diameter
  have card : ((grid n).card:ℝ)≤(n:ℝ)^2 := by exact_mod_cast grid_card n
  calc
    ((asymmetric n).card:ℝ)≤C*(grid n).card*((2*n:ℕ):ℝ)^(11/4:ℝ) := subset.trans raw
    _≤C*(n:ℝ)^2*((2*n:ℕ):ℝ)^(11/4:ℝ) := by gcongr
    _=(C*(2:ℝ)^(11/4:ℝ))*(n:ℝ)^(19/4:ℝ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num) np.le,←Real.rpow_two,
        show (19/4:ℝ)=2+11/4 by norm_num,Real.rpow_add np]
      ring

/-- The former external square-counting hypothesis is now a theorem about
the concrete finite family used by the construction. -/
theorem square_power_saving : SquareDeletion.squarePowerSaving := by
  obtain ⟨K,kp,kb⟩ := square_asymmetric_count
  refine ⟨1/4,by norm_num,K,kp.le,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  convert kb n hn using 1
  norm_num

end
end NoFourCircle.Arithmetic
