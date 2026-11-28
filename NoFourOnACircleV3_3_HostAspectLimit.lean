import NoFourOnACircleV3_3_HostConsequences
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The fixed-aspect-ratio phase transition, including the floor -/
namespace NoFourCircle.PaperStatements
open Filter
open scoped Topology
noncomputable section

/-- The literal fixed-aspect limit in the rectangular-grid theorem. -/
theorem rectangle_aspect_limit (t : ℝ) (positive : 0<t) (bounded : t≤1) :
    Tendsto (fun n : ℕ=>(rectF n ⌊t*n⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 (min (3*t) (1+3*t/2))) := by
  let a (n : ℕ):=⌊t*(n:ℝ)⌋₊
  let L (n : ℕ):=min (3*((a n:ℝ)/n)) (1+3*((a n:ℝ)/n)/2)
  have grow : Tendsto a atTop atTop:=tendsto_nat_floor_mul_atTop t positive
  have ratio : Tendsto (fun n : ℕ=>(a n:ℝ)/n) atTop (𝓝 t):=
    (tendsto_nat_floor_mul_div_atTop positive.le).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have leading : Tendsto L atTop (𝓝 (min (3*t) (1+3*t/2))) :=
    (ratio.const_mul 3).min (tendsto_const_nhds.add ((ratio.const_mul 3).div_const 2))
  obtain ⟨C,cp,N,rate⟩:=rectangle_asymptotic
  have loggrow : Tendsto (fun n : ℕ=>Real.log (a n:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow)
  have error : Tendsto (fun n : ℕ=>C/Real.log (a n:ℝ)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp loggrow).const_mul C
  have lower:=leading.sub error
  simp only [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower leading
  · filter_upwards [grow.eventually_ge_atTop (max N 2),eventually_ge_atTop (1:ℕ)] with n size np
    have aN : N≤a n:=(le_max_left N 2).trans size
    have a2 : 2≤a n:=(le_max_right N 2).trans size
    have nr : (0:ℝ)<n:=by exact_mod_cast np
    have acap : a n≤n := by
      have h:=(Nat.floor_le (mul_nonneg positive.le nr.le)).trans (mul_le_of_le_one_left nr.le bounded)
      exact_mod_cast h
    have lp : 0<Real.log (a n:ℝ):=Real.log_pos (by exact_mod_cast (show 1<a n by omega))
    have norm : rectangleLeading n (a n)/(n:ℝ)=L n := by
      unfold rectangleLeading L
      rw [←min_div_div_right nr.le]
      congr 1 <;> field_simp
    have h:=div_le_div_of_nonneg_right (rate (a n) aN n acap).1 nr.le
    rw [sub_div,norm] at h
    have pay : C*(a n:ℝ)/Real.log (a n:ℝ)/(n:ℝ)≤C/Real.log (a n:ℝ) := by
      apply (div_le_iff₀ nr).mpr
      apply (div_le_iff₀ lp).mpr
      have b:=mul_le_mul_of_nonneg_left (show (a n:ℝ)≤n by exact_mod_cast acap) cp.le
      calc
        _ ≤ C*n:=b
        _ = _:=by field_simp
    change L n-C/Real.log (a n:ℝ)≤(rectF n (a n):ℝ)/n
    linarith only [h,pay]
  · filter_upwards [grow.eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n size np
    have nr : (0:ℝ)<n:=by exact_mod_cast np
    have acap : a n≤n := by
      have h:=(Nat.floor_le (mul_nonneg positive.le nr.le)).trans (mul_le_of_le_one_left nr.le bounded)
      exact_mod_cast h
    have norm : rectangleLeading n (a n)/(n:ℝ)=L n := by
      unfold rectangleLeading L
      rw [←min_div_div_right nr.le]
      congr 1 <;> field_simp
    exact (div_le_div_of_nonneg_right (rate (a n) size n acap).2 nr.le).trans_eq norm

/-- Below the transition t=2/3 the row-capacity term determines the limit. -/
theorem rectangle_aspect_limit_low (t : ℝ) (positive : 0<t) (low : t≤2/3) :
    Tendsto (fun n : ℕ=>(rectF n ⌊t*n⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 (3*t)) := by
  have h:=rectangle_aspect_limit t positive (by linarith)
  rwa [min_eq_left (by linarith : 3*t≤1+3*t/2)] at h

/-- Above the transition the horizontal chord bound determines the limit. -/
theorem rectangle_aspect_limit_high (t : ℝ) (high : 2/3≤t) (bounded : t≤1) :
    Tendsto (fun n : ℕ=>(rectF n ⌊t*n⌋₊:ℝ)/(n:ℝ)) atTop (𝓝 (1+3*t/2)) := by
  have h:=rectangle_aspect_limit t (by linarith) bounded
  rwa [min_eq_right (by linarith : 1+3*t/2≤3*t)] at h

end
end NoFourCircle.PaperStatements
