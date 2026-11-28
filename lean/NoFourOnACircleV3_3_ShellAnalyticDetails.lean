import NoFourOnACircleV3_3_PaperConstants
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace NoFourCircle.CollinearShell
open scoped Interval
noncomputable section
set_option maxHeartbeats 1000000

/-- The literal polynomial integral used to identify the shell coefficient. -/
theorem shell_polynomial_integral :
    (∫ x : ℝ in (0:ℝ)..1, x^2*(1-x)*(2-x))=(7/60:ℝ) := by
  let F : ℝ→ℝ := fun x => (2/3:ℝ)*x^3-(3/4:ℝ)*x^4+(1/5:ℝ)*x^5
  have derivative (x : ℝ) : HasDerivAt F (x^2*(1-x)*(2-x)) x := by
    convert (((hasDerivAt_pow 3 x).const_mul (2/3:ℝ)).sub
      ((hasDerivAt_pow 4 x).const_mul (3/4:ℝ))).add
      ((hasDerivAt_pow 5 x).const_mul (1/5:ℝ)) using 1
    dsimp [F]
    ring
  have integrable : IntervalIntegrable (fun x : ℝ=>x^2*(1-x)*(2-x)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>derivative x) integrable
  norm_num [F] at integral
  exact integral

theorem log2_le_two_log (m : ℕ) (mp : 0<m) : (m.log2:ℝ)≤2*Real.log m := by
  have realpos : (0:ℝ)<m := by exact_mod_cast mp
  have power : (2:ℝ)^m.log2≤m := by
    exact_mod_cast (Nat.le_log2 mp.ne').mp (Nat.le_refl m.log2)
  have lg := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^m.log2) power
  rw [Real.log_pow] at lg
  have half : (1/2:ℝ)≤Real.log 2 := by
    have q := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at q
    exact q
  have scaled := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg m.log2 : (0:ℝ)≤m.log2)
  nlinarith only [lg,scaled]

/-- Natural-log version of the actual finite shell-error bound. -/
theorem summed_shell_error_natural (n R : ℕ) (rp : 0<R) (rn : R≤n) :
    0≤(overHeights (shellGap60 n) R (n-R):ℝ) ∧
    (overHeights (shellGap60 n) R (n-R):ℝ)≤
      90*(n:ℝ)^4*Real.log (Real.exp 1*(n:ℝ)/(R:ℝ)) := by
  have finite := summed_shell_error n R rp rn
  have rpos : (0:ℝ)<R := by exact_mod_cast rp
  have npos : (0:ℝ)<n := by exact_mod_cast (rp.trans_le rn)
  have mp : 0<n/R := Nat.div_pos rn rp
  have cap := log2_le_two_log (n/R) mp
  have mpos : (0:ℝ)<(n/R:ℕ) := by exact_mod_cast mp
  have comparison : ((n/R:ℕ):ℝ)≤(n:ℝ)/(R:ℝ) := Nat.cast_div_le
  have logcap := Real.log_le_log mpos comparison
  have lognon : 0≤Real.log ((n:ℝ)/(R:ℝ)) :=
    Real.log_nonneg ((le_div_iff₀ rpos).mpr (by simpa using (show (R:ℝ)≤n by exact_mod_cast rn)))
  have coefficient : ((n/R).log2:ℝ)+1 ≤ 2*(1+Real.log ((n:ℝ)/(R:ℝ))) := by
    linarith only [cap,logcap]
  have bound := (Rat.cast_le (K:=ℝ)).mpr finite.2
  push_cast at bound
  have scaled := mul_le_mul_of_nonneg_right coefficient (show 0≤45*(n:ℝ)^4 by positivity)
  have logarithm : Real.log (Real.exp 1*(n:ℝ)/(R:ℝ))=1+Real.log ((n:ℝ)/(R:ℝ)) := by
    rw [mul_div_assoc,Real.log_mul (Real.exp_ne_zero _) (div_ne_zero npos.ne' rpos.ne'),Real.log_exp]
  refine ⟨by exact_mod_cast finite.1,?_⟩
  rw [logarithm]
  nlinarith only [bound,scaled]

end
end NoFourCircle.CollinearShell
