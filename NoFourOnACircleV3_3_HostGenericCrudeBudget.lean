import NoFourOnACircleV3_3_HostGenericWindow

/-! # A finite, order-zero budget for the large-order branch -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem source_zero_bound (n : ℕ) (np : 1≤n) (H : ℝ) (hh : 100≤H) :
    sourceError n H 0≤H^40000 := by
  have h0 : 0<H:=by linarith
  have h1 : 1≤H:=by linarith
  have v0 : 0<(H+2)*2:=by positivity
  have powBound : (n:ℝ)^(-(2/5):ℝ)≤1:=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast np) (by norm_num)
  have inner : (H+2)*2≤H^2:=by nlinarith only [hh,sq_nonneg (H-2)]
  have identity : Real.exp (20000*Real.log ((H+2)*2))=((H+2)*2)^20000 := by
    simpa only [Nat.cast_ofNat,Real.exp_log v0] using Real.exp_nat_mul (Real.log ((H+2)*2)) 20000
  unfold sourceError
  norm_num only [Nat.cast_zero,zero_add,zero_add,mul_one]
  rw [identity]
  apply (mul_le_mul_of_nonneg_right powBound (pow_nonneg v0.le 20000)).trans
  rw [one_mul]
  exact (pow_le_pow_left₀ v0.le inner 20000).trans_eq (by rw [←pow_mul])

theorem crude_budget (n : ℕ) (np : 1≤n) (H : ℝ) (hh : 100≤H) :
    34*sourceError n H 0+20000*H^2000+10*H^2600/n≤H^50000 := by
  have h0 : 0≤H:=by linarith
  have h1 : 1≤H:=by linarith
  have n1 : (1:ℝ)≤n:=by exact_mod_cast np
  have s:=source_zero_bound n np H hh
  have two : H^2000≤H^40000:=pow_le_pow_right₀ h1 (by decide)
  have three : H^2600≤H^40000:=pow_le_pow_right₀ h1 (by decide)
  have divide : 10*H^2600/(n:ℝ)≤10*H^2600:=div_le_self (by positivity) n1
  have constant : (20044:ℝ)≤H^3:=by
    have cub:=(pow_le_pow_left₀ (by norm_num : (0:ℝ)≤100) hh 3)
    norm_num only at cub
    linarith only [cub]
  have payment:=mul_le_mul_of_nonneg_right constant (pow_nonneg h0 40000)
  have bound : 34*sourceError n H 0+20000*H^2000+10*H^2600/n≤H^40003:=by
    rw [←pow_add] at payment
    have raw : 34*sourceError n H 0+20000*H^2000+10*H^2600/n≤20044*H^40000:=by
      linarith only [s,two,three,divide]
    exact raw.trans payment
  exact bound.trans (pow_le_pow_right₀ h1 (by decide))

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
