import NoFourOnACircleV3_3_ArithmeticSharpFourSets
import NoFourOnACircleV3_3_ArithmeticAnchorCard

/-! # The published diameter estimate, proved for actual lattice four-sets -/
namespace NoFourCircle.Arithmetic
noncomputable section
open ThirdLayer SquareDeletion

/-- Huxley--Konyagin's optimized counting argument in diameter form:
the exponent is exactly 4 + 18/29 + ε, and no counting proposition is
assumed. All sets and the asymmetric predicate are the original ones. -/
theorem diameter_estimate : SquareDeletion.diameterEstimate := by
  intro ε ep
  obtain ⟨C,cp,cb⟩ := asymmetric_four_set_sharp_bound ε ep
  let a : ℝ := 4+18/29+ε
  have ap : 0<a := by dsimp [a];linarith
  refine ⟨9*C*(2:ℝ)^a,by positivity,?_⟩
  intro D dp A diameter
  let R:=⌈D⌉₊
  have dr : 0<D := lt_of_lt_of_le zero_lt_one dp
  have low : D≤R := Nat.le_ceil _
  have high : (R:ℝ)≤2*D := by
    have h:=Nat.ceil_lt_add_one dr.le
    change (R:ℝ)<_ at h
    linarith only [h,dp]
  have rp : 1≤R := by exact_mod_cast dp.trans low
  have rpos : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have diamR : diameterAtMost A R := by
    intro p hp q hq
    exact (diameter p hp q hq).trans (pow_le_pow_left₀ dr.le low 2)
  have card : (A.card:ℝ)≤9*(R:ℝ)^2 := by exact_mod_cast lattice_diameter_card A R rp diamR
  have raw:=cb R A diamR
  calc
    ((asymmetricFour A).card:ℝ)≤C*A.card*(R:ℝ)^(76/29+ε) := raw
    _≤C*(9*(R:ℝ)^2)*(R:ℝ)^(76/29+ε) := by gcongr
    _=(9*C)*(R:ℝ)^a := by
      have ex : a=2+(76/29+ε) := by dsimp [a];ring
      have pow : (R:ℝ)^a=(R:ℝ)^2*(R:ℝ)^(76/29+ε) := by
        rw [ex,Real.rpow_add rpos,Real.rpow_two]
      rw [pow]
      ring
    _≤(9*C)*(2*D)^a := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) high ap.le) (by positivity)
    _=(9*C*(2:ℝ)^a)*D^(4+18/29+ε) := by
      rw [Real.mul_rpow (by norm_num) dr.le]
      dsimp only [a]
      ring

end
end NoFourCircle.Arithmetic
