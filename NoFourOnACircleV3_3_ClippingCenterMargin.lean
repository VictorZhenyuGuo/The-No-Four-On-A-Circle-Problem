import NoFourOnACircleV3_2_CenterGap
import NoFourOnACircleV3_2_SamplerScalars

namespace NoFourCircle.ClippingCenterMargin
open NoFourCircle Filter
open NoFourCircle.FirstDirections NoFourCircle.FirstSource NoFourCircle.SecondGraph
open NoFourCircle.OldHistoryClipping NoFourCircle.PaperScale

/-- Literal numerical chain added to the corrected paper; H denotes Hhat. -/
theorem paper_normalized_center_margin : ∀ᶠ n : ℕ in atTop,
    ∀ H σ : ℚ, 2<H → σ≤1 →
      (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ) → (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ) →
      ∀ i : Role (R n),
        330*(1+((heavy (R n)).card:ℝ))*(H:ℝ)^5/(n:ℝ) ≤
          (σ:ℝ)/(8*(R n:ℝ)^2) ∧
        (σ:ℝ)/(8*(R n:ℝ)^2) ≤ (σ:ℝ)*pairedTheta (R n) i/2 := by
  filter_upwards [center_gap,eventually_window,eventually_ge_atTop (1:ℕ)] with n gap win hn
  intro H σ hp s1 sl dl i
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have sp : 0≤(σ:ℝ) := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans sl
  have rp : (0:ℝ)<R n := by exact_mod_cast (show 0<R n from win.positiveR)
  have raw := (Rat.cast_le (K:=ℝ)).mpr (gap H σ hp s1 sl dl)
  have len : (dirs (R n)).length=(heavy (R n)).card := by simp [dirs,inventory]
  have realgap : 330*(1+((heavy (R n)).card:ℝ))*(H:ℝ)^5 ≤
      (n:ℝ)*(σ:ℝ)/(8*(R n:ℝ)^2) := by
    simpa only [centerError,len,Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,
      Rat.cast_one,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_div] using raw
  constructor
  · apply (div_le_iff₀ np).mpr
    simpa only [div_mul_eq_mul_div,mul_comm (σ:ℝ) (n:ℝ)] using realgap
  · have lower := (type_range win.positiveR i).1
    have paid := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lower sp)
      (show (0:ℝ)≤2 by norm_num)
    convert paid using 1; field_simp; ring

end NoFourCircle.ClippingCenterMargin
