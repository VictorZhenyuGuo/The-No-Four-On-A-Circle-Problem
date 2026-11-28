import NoFourOnACircleV3_3_HostGenericWindow
import NoFourOnACircleV3_2_OuterFactorBudget

/-! # Elementary source-error bounds, independent of the chosen cutoff -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open PopulationTransfer
noncomputable section

theorem source_nonnegative (n : ℕ) (H : ℝ) (k : ℕ) : 0≤sourceError n H k := by
  unfold sourceError
  positivity

theorem polynomial_boundary (n k q : ℕ) (H : ℝ) (hn : 1≤n) (hh : 100≤H)
    (hq : q≤20000) : H^q/(n:ℝ)≤sourceError n H k := by
  let V:=(H+2)*((k:ℝ)+2)
  have h0 : 0<H:=by linarith only [hh]
  have h1 : 1≤H:=by linarith only [hh]
  have kv : 0≤(k:ℝ):=Nat.cast_nonneg _
  have hv : H≤V:=by dsimp [V];nlinarith only [hh,kv,mul_nonneg h0.le kv]
  have vp : 0<V:=h0.trans_le hv
  have logH:=Real.log_le_log h0 hv
  have logV:=Real.log_nonneg (h1.trans hv)
  have coeff : (q:ℝ)≤20000*((k:ℝ)+1):=by
    have qr : (q:ℝ)≤20000:=by exact_mod_cast hq
    nlinarith only [qr,kv]
  have expo : H^q≤Real.exp (20000*((k:ℝ)+1)*Real.log V):=by
    rw [←Real.exp_log h0,←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left logH (Nat.cast_nonneg q)).trans
      (mul_le_mul_of_nonneg_right coeff logV)
  have nr : (1:ℝ)≤n:=by exact_mod_cast hn
  have recip:=(PaperPattern.reciprocal_rate nr).1
  calc
    H^q/(n:ℝ) = (1/(n:ℝ))*H^q:=by ring
    _ ≤ (n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log V):=
      mul_le_mul recip expo (pow_nonneg h0.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = sourceError n H k:=rfl

theorem envelope_two (n k : ℕ) (H : ℝ) (hh : 100≤H) :
    envelope n H 2≤sourceError n H k := by
  let V:=(H+2)*((k:ℝ)+2)
  have hp : 0<H:=by linarith only [hh]
  have kp : 0≤(k:ℝ):=Nat.cast_nonneg _
  have v2 : 2*(H+2)≤V:=by dsimp [V];nlinarith only [hh,kp,mul_nonneg (by linarith only [hh] : 0≤H+2) kp]
  have vp : 0<V:=by linarith only [v2,hh]
  have vl : 1≤V:=by linarith only [v2,hh]
  have sq : (H+2)*4≤V*V:=by nlinarith only [v2,hh,sq_nonneg (V-2*(H+2))]
  have logs:=Real.log_le_log (by positivity : 0<(H+2)*4) sq
  rw [Real.log_mul vp.ne' vp.ne'] at logs
  have log0:=Real.log_nonneg vl
  have co : 396≤20000*((k:ℝ)+1):=by linarith only [kp]
  have cap:=mul_le_mul_of_nonneg_right co log0
  unfold envelope sourceError
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply Real.exp_le_exp.mpr
  norm_num only [Nat.cast_ofNat] at ⊢
  change 198*Real.log ((H+2)*4)≤20000*((k:ℝ)+1)*Real.log V
  nlinarith only [logs,cap]

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
