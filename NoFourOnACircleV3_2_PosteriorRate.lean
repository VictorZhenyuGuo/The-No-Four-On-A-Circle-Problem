import NoFourOnACircleV3_2_ClippingRate
import NoFourOnACircleV3_2_GeometricRate
import NoFourOnACircleV3_2_NormalizedPattern
/-! # Scalar errors after normalization on the manuscript's parameter window -/
namespace NoFourCircle.PaperPattern
open OldHistoryClipping

/-- Cost of all three clipping families per direction, including variance
under the one additional compulsory point. Uniform in the queried sites. -/
theorem clipping_budget_real (n H m r i q s e V : ℝ)
    (nn : 1≤n) (hp : 2<H) (rp : 0<r) (mp : 0≤m) (ip : 0 ≤ i) (qp : 0≤q)
    (em : 0≤e ∧ e≤n^(-(1/2):ℝ)) (slack : n^(-(1/20):ℝ)≤s)
    (v0 : 8≤V) (rv : r≤V) (hv : H≤V) (mt : m≤100*r^2) (iv : i+2≤V) (qv : q≤V) :
    3*m*q*(27000*(1+m)^2*(144*H^5*(1+(i+1))^5)^2*(e*n^2+n)/(n*s/(8*r^2))^2)
      ≤ n^(-(2/5):ℝ)*V^60 := by
  let fac := 27000*(1+m)^2*(144*H^5*(1+(i+1))^5)^2
  let θ := 1/(4*r^2)
  have vp : 0≤V := by linarith
  have h0 : 0≤H := by linarith
  have np : 0<n := by linarith
  have tp : 0<θ := by dsimp [θ];positivity
  have f0 : 0≤fac := by dsimp [fac];positivity
  have denom : n*(n^(-(1/20):ℝ))*θ/2≤n*s/(8*r^2) := by
    dsimp only [θ]
    rw [show n*n^(-(1/20):ℝ)*(1/(4*r^2))/2=n*n^(-(1/20):ℝ)/(8*r^2) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left slack np.le) (by positivity)
  have low : 0<n*(n^(-(1/20):ℝ))*θ/2 := by positivity
  have core:=clipping_exponent n fac θ e nn f0 tp em.2
  have shift:=div_le_div_of_nonneg_left (show 0≤fac*(e*n^2+n) by positivity [em.1]) (sq_pos_of_pos low)
    (pow_le_pow_left₀ low.le denom 2)
  have h:=mul_le_mul_of_nonneg_left (shift.trans core) (show 0≤3*m*q by positivity)
  have mV:=mt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp.le rv 2) (by norm_num))
  have one : 1≤V^2 := one_le_pow₀ (by linarith)
  have mx : 1+m≤101*V^2 := by linarith
  have ix : 1+(i+1)≤V := by linarith
  let C : ℝ := 3*100*128*27000*101^2*144^2
  have poly : 3*m*q*(8*fac/θ^2) ≤ C*V^31 := by
    rw [show 3*m*q*(8*fac/θ^2)=3*m*q*128*r^4*27000*(1+m)^2*(144*H^5*(1+(i+1))^5)^2 by dsimp [fac,θ];field_simp;ring]
    calc
      _ ≤ 3*(100*V^2)*V*128*V^4*27000*(101*V^2)^2*(144*V^5*V^5)^2 := by gcongr
      _ = _ := by dsimp [C];ring
  have const : C≤V^29 := (show C≤(8:ℝ)^29 by dsimp [C];norm_num).trans (pow_le_pow_left₀ (by norm_num) v0 _)
  have full := poly.trans (mul_le_mul_of_nonneg_right const (pow_nonneg vp 31))
  have eq : V^29*V^31=V^60 := by rw [←pow_add]
  rw [eq] at full
  change 3*m*q*(fac*(e*n^2+n)/(n*s/(8*r^2))^2)≤_
  exact h.trans ((show 3*m*q*(8*fac/θ^2*n^(-(2/5):ℝ))=n^(-(2/5):ℝ)*(3*m*q*(8*fac/θ^2)) by ring).le.trans
    (mul_le_mul_of_nonneg_left full (Real.rpow_nonneg np.le _)))

end NoFourCircle.PaperPattern
