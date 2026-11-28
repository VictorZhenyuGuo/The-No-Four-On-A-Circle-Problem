import NoFourOnACircleV3_2_NormalizedPattern
import NoFourOnACircleV3_2_GeometricRate
namespace NoFourCircle.PaperPattern

theorem reciprocal_rate {n : ℝ} (nn : 1≤n) :
    1/n≤n^(-(2/5):ℝ) ∧ n^(-(1/2):ℝ)≤n^(-(2/5):ℝ) := by
  constructor
  · rw [one_div,←Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le nn;norm_num
  · apply Real.rpow_le_rpow_of_exponent_le nn;norm_num

theorem geometry_budget_real (n r i q V : ℝ) (nn : 1≤n) (rp : 0≤r) (ip : 0 ≤ i) (qp : 0≤q)
    (v0 : 8≤V) (rv : r≤V) (iv : i≤V) (qv : q≤V) :
    2*((26244*3^40:ℝ)*r^6/n^2 + (2*q+2*q^2*(2*i+81*r^3))/n)≤n^(-(2/5):ℝ)*V^45 := by
  let C:ℝ:=26244*3^40
  have np : 0<n := by linarith
  have V1 : 1≤V := by linarith
  have V0 : 0≤V := by linarith
  have c0 : 0≤C := by dsimp [C];positivity
  have sq : 1/n^2≤1/n := one_div_le_one_div_of_le np (by nlinarith [mul_nonneg (sub_nonneg.mpr nn) np.le])
  have rr :=pow_le_pow_left₀ rp rv 6
  have a : C*r^6/n^2 ≤ C*V^6*(1/n) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left rr c0) sq (by positivity) (by positivity)
  have v13 := le_self_pow₀ V1 (by decide : (3:ℕ)≠0)
  have v16 := le_self_pow₀ V1 (by decide : (6:ℕ)≠0)
  have v56 := pow_le_pow_right₀ V1 (by decide : 5≤6)
  have b1 : 2*i+81*r^3≤83*V^3 := by linarith only [iv,v13,pow_le_pow_left₀ rp rv 3]
  have b2 : 2*q+2*q^2*(2*i+81*r^3) ≤ 168*V^6 := by
    have z:=mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ qp qv 2) (by norm_num : (0:ℝ)≤2)) b1
      (by positivity : 0≤2*i+81*r^3) (by positivity)
    linarith only [z,qv,v16,v56]
  have b:=div_le_div_of_nonneg_right b2 np.le
  have K : 2*(C+168)≤V^39 := (show (2:ℝ)*(C+168)≤8^39 by dsimp [C];norm_num).trans (pow_le_pow_left₀ (by norm_num) v0 _)
  have first : 2*(C*r^6/n^2+(2*q+2*q^2*(2*i+81*r^3))/n) ≤ 2*(C+168)*V^6*(1/n) := by
    rw [div_eq_mul_one_div (168*V^6)] at b
    linarith only [a,b]
  refine first.trans ?_
  have z:=mul_le_mul (mul_le_mul_of_nonneg_right K (pow_nonneg V0 6)) (reciprocal_rate nn).1 (by positivity) (by positivity)
  rw [←pow_add] at z
  exact z.trans_eq (mul_comm ..)

theorem kernel_budget_real (n H r m q cap ε μ V : ℝ) (nn : 1≤n) (h0 : 0≤H) (r0 : 0≤r)
    (m0 : 0≤m) (_q0 : 0≤q) (c0 : 0≤cap) (mp : 0≤μ) (mu : n*μ≤1)
    (ep : ε≤n^(-(1/2):ℝ)) (v0 : 8≤V) (rv : r≤V) (hv : H≤V) (qv : q≤V)
    (mt : m≤100*r^2) (ct : cap≤5*r+100) :
    ε+4*q*(3*(cap*(m+1+1))+1)*H*μ ≤ n^(-(2/5):ℝ)*V^20 := by
  have np : 0<n := by linarith
  have pos : 0≤V := by linarith
  have one : 1≤V := by linarith
  have sq := pow_le_pow_left₀ r0 rv 2
  have sq1 : 1≤V^2 := one_le_pow₀ one
  have md : m+1+1≤102*V^2 := by linarith only [sq,mt,sq1]
  have cd : cap≤105*V := by linarith only [ct,rv,one]
  have rc:=mul_le_mul cd md (by linarith : 0≤m+1+1) (by positivity)
  have cube : 1≤V^3 := one_le_pow₀ one
  have x : 3*(cap*(m+1+1))+1 ≤ 32131*V^3 := by linarith only [rc,cube]
  have z : 4*q*(3*(cap*(m+1+1))+1)*H≤128524*V^5 := by
    calc
      _ ≤ 4*V*(32131*V^3)*V := by gcongr
      _ = _ := by ring
  have zero := (reciprocal_rate nn).1
  have me : μ≤n^(-(2/5):ℝ) := ((le_div_iff₀ np).mpr (show μ*n≤1 by linarith)).trans zero
  have loss := mul_le_mul z me mp (by positivity)
  have base := ep.trans (reciprocal_rate nn).2
  have e0 : 0≤n^(-(2/5):ℝ) := Real.rpow_nonneg np.le _
  have C := (show (128525:ℝ)≤8^15 by norm_num).trans (pow_le_pow_left₀ (by norm_num) v0 _)
  have fav := mul_le_mul_of_nonneg_right (one_le_pow₀ one (n:=5)) e0
  have e:= mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C (pow_nonneg pos 5)) e0
  rw [←pow_add] at e
  linarith only [loss,base,fav,e]

end NoFourCircle.PaperPattern
