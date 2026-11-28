import NoFourOnACircleV3_2_SquareTheorem

/-! # A numerical coefficient for the eventual square deficit -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer.ThirdSpread JointPattern Filter
noncomputable section

set_option exponentiation.threshold 4000 in
set_option maxRecDepth 12000 in
theorem rate_constant_le : rateConstant≤(2:ℝ)^2161:=by
  have r : (200000:ℚ)*(12801+deleteCap)≤(2:ℚ)^2161:=by
    norm_num [deleteCap,ordinaryCap,mixedCap,rootCap,rowBudget,ThirdGraph.coarseQuartetCap]
  have h:=(Rat.cast_le (K:=ℝ)).mpr r
  push_cast at h
  simpa only [rateConstant,Rat.cast_add,Rat.cast_ofNat] using h

/-- One fully numerical coefficient, valid for all sufficiently large n. -/
theorem explicit_square_deficit (counting : squarePowerSaving) : ∀ᶠ n : ℕ in atTop,
    5*(n:ℝ)/2-(2:ℝ)^2161*n/Real.log n≤F n ∧ F n≤(5*n-3)/2:=by
  filter_upwards [power_saving_square_rate counting,eventually_ge_atTop 2] with n h hn
  have ln : 0≤Real.log n:=Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have d:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right rate_constant_le (Nat.cast_nonneg n)) ln
  exact ⟨(sub_le_sub_left d _).trans h.1,h.2⟩

end
end NoFourCircle.SquareDeletion
