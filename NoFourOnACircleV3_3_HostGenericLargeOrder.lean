import NoFourOnACircleV3_3_HostGenericWindow

/-! # The naturally trivial large-order range of the moment error -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open Filter PaperScale Real
noncomputable section
set_option maxHeartbeats 900000

/-- The literal two-term form of the manuscript error, with universal constants. -/
def momentError (n : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  (n:ℝ)^(-(2/5):ℝ)*exp (20001*((k:ℝ)+1)*log ((H+2)*((k:ℝ)+2)))+
    20001*H^(2000:ℝ)*256^k/(k.factorial:ℝ)

theorem source_le_momentError (n : ℕ) (H : ℝ) (k : ℕ) (hh : 100≤H) :
    sourceError n H k≤momentError n H k := by
  have hp : 0≤H:=by linarith
  have lg : 0≤log ((H+2)*((k:ℝ)+2)) := by
    apply Real.log_nonneg
    nlinarith only [hh,Nat.cast_nonneg (α:=ℝ) k]
  have p:=mul_le_mul_of_nonneg_right
    (show 20000*((k:ℝ)+1)≤20001*((k:ℝ)+1) by nlinarith only [Nat.cast_nonneg (α:=ℝ) k]) lg
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr p)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans (le_add_of_nonneg_right (by positivity))

/-- Beyond the range needed by the complete-table expansion, the first displayed
error already pays any fixed polynomial moment cap. The constants in the error
are unchanged; only the eventual threshold depends on the polynomial degree. -/
theorem large_order_source (n P k : ℕ) (H : ℝ) (np : 1≤n) (hr : P+136≤R n)
    (lh : 64≤log H) (hp : 0<H) (large : ¬68+4*k≤R n) :
    H^P≤sourceError n H k := by
  have r136 : 136≤R n:=by omega
  have small : R n≤8*k:=by omega
  have rpos : (1:ℝ)≤R n:=by exact_mod_cast (show 1≤R n by omega)
  have pk : (P:ℝ)≤R n:=by exact_mod_cast (show P≤R n by omega)
  have rk : (R n:ℝ)≤8*(k:ℝ):=by exact_mod_cast small
  have coeff : (P:ℝ)+1250*(R n:ℝ)≤20000*((k:ℝ)+1):=by nlinarith only [pk,rk,Nat.cast_nonneg (α:=ℝ) k]
  have floor : log (n:ℝ)<100000*((R n:ℝ)+1) := by
    have h:=Nat.lt_floor_add_one (log (n:ℝ)/100000)
    change log (n:ℝ)/100000<(R n:ℝ)+1 at h
    linarith only [h]
  have pay:=mul_le_mul_of_nonneg_left lh (show 0≤1250*(R n:ℝ) by positivity)
  have logpay : 2*log (n:ℝ)/5≤1250*(R n:ℝ)*log H := by
    nlinarith only [pay,floor,rpos]
  have kernel : log H≤log ((H+2)*((k:ℝ)+2)) := by
    apply Real.log_le_log hp
    have kp : (0:ℝ)≤k:=Nat.cast_nonneg k
    nlinarith only [hp,kp,mul_nonneg hp.le kp]
  have a:=mul_le_mul_of_nonneg_right coeff (by linarith only [lh] : 0≤log H)
  have b:=mul_le_mul_of_nonneg_left kernel (show 0≤20000*((k:ℝ)+1) by positivity)
  have powers : H^P=exp ((P:ℝ)*log H) := by
    rw [Real.exp_nat_mul,Real.exp_log hp]
  rw [powers]
  unfold sourceError
  rw [Real.rpow_def_of_pos (by exact_mod_cast np : (0:ℝ)<n),←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [a,b,logpay]

theorem eventual_large_order (P : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀H : ℝ,(R n:ℝ)≤H→∀k,¬68+4*k≤R n→H^P≤sourceError n H k := by
  have grow : Tendsto (fun n : ℕ=>(R n:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_nat_floor_atTop.comp
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  filter_upwards [grow.eventually_ge_atTop (max (P+136:ℝ) (exp 64)),eventually_ge_atTop 1] with n hn np
  intro H above k large
  have hr : P+136≤R n:=by exact_mod_cast (le_max_left (P+136:ℝ) (exp 64)).trans hn
  have hH : exp 64≤H:=((le_max_right ..).trans hn).trans above
  have hp : 0<H:=(Real.exp_pos _).trans_le hH
  have lg : 64≤log H:=by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hH
  exact large_order_source n P k H np hr lg hp large

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
