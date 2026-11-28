import NoFourOnACircleV3_3_PrescribedBandwidthSource
import NoFourOnACircleV3_3_HostGenericSquareTransfer

/-! Elementary physical-moment windows uniformly in a prescribed bandwidth. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter FirstSource FirstDirections RootTestGeometry RootTestVariance
open PaperScale BandwidthImplementation HostTransfer
noncomputable section
set_option maxHeartbeats 1000000

/-- No moment estimate or asymptotic error is a premise of these windows. -/
theorem elementary_windows : ∀ᶠ n : ℕ in atTop,
    ∀{c : ℝ}{host : Finset GridPoint}(E : HostPopulation.Construction c n host),
    HostThird.NearUnit E → (E.H:ℝ)≤(n:ℝ)^(1/1000:ℝ) →
    ThirdLayer.HostGenericTransfer.Window E ∧
      (0<(HostAxisMass.allowed n host).length → HostThird.LoadWindow (modelData E)) := by
  have grow {a : ℝ} (ha : 0<a) (b : ℝ) :=
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop b
  have logs:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 10000000
  filter_upwards [grow (by norm_num : 0<(1/100000:ℝ)) 32,
    grow (by norm_num : 0<(9/10:ℝ)) 4,
    grow (by norm_num : 0<(249/250:ℝ)) 32,logs,eventually_ge_atTop (10:ℕ)] with n big four power logbig large
  intro c host E near H1
  obtain ⟨aw,bw⟩:=near
  have np : (1:ℝ)≤n:=by exact_mod_cast E.positive
  have nn:=zero_lt_one.trans_le np
  let u:=(n:ℝ)^(-(1/100000):ℝ)
  have u0 : 0≤u:=Real.rpow_nonneg nn.le _
  have upper : u≤1/32 := by
    dsimp [u];rw [Real.rpow_neg nn.le];simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<32) big
  have ai : 0≤E.α ∧ E.α≤1 := by
    have a : 0≤(E.α:ℝ) ∧ (E.α:ℝ)≤1:=by constructor <;> linarith only [aw.1,aw.2,upper,u0]
    exact_mod_cast a
  have bi : 0≤E.β ∧ E.β≤1 := by
    have b : 0≤(E.β:ℝ) ∧ (E.β:ℝ)≤1:=by constructor <;> linarith only [bw.1,bw.2,upper,u0]
    exact_mod_cast b
  have ht : 0≤(E.H:ℝ):=by exact_mod_cast (show 0≤E.H by linarith only [E.width])
  have low : 4*(E.H:ℝ)≤(n:ℝ)*u := by
    calc
      _ ≤ (n:ℝ)^(9/10:ℝ)*(n:ℝ)^(1/1000:ℝ) := mul_le_mul four H1 ht (Real.rpow_nonneg nn.le _)
      _ = (n:ℝ)^((9/10:ℝ)+1/1000) := (Real.rpow_add nn ..).symm
      _ ≤ (n:ℝ)^((1:ℝ)+ -(1/100000:ℝ)) :=Real.rpow_le_rpow_of_exponent_le np (by norm_num)
      _ = (n:ℝ)*u :=by rw [Real.rpow_add nn,Real.rpow_one]
  have trial:=HostThird.table_probability (modelData E) E.window E.positive E.width ai bi u0 aw.2 low
  have r100 : 100≤R n:=by
    change 10000000≤Real.log (n:ℝ) at logbig
    apply Nat.le_floor
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [logbig]
  have wide : (100:ℝ)≤E.H:=(by exact_mod_cast r100 : (100:ℝ)≤R n).trans E.bandwidth.1
  have H4 : (E.H:ℝ)^4≤(n:ℝ)^(1/250:ℝ):=by
    have h:=pow_le_pow_left₀ ht H1 4
    rw [←Real.rpow_mul_natCast nn.le] at h
    norm_num at h
    exact h
  have cap : 32*(E.H:ℝ)^4≤(n:ℝ):=by
    calc
      _≤(n:ℝ)^(249/250:ℝ)*(n:ℝ)^(1/250:ℝ):=mul_le_mul power H4 (pow_nonneg ht _) (Real.rpow_nonneg nn.le _)
      _=(n:ℝ):=by rw [←Real.rpow_add nn];norm_num
  have small : 2*SecondGraph.W E.H≤n:=by
    have lim : (2:ℝ)*(1+(E.H:ℝ))^4≤(n:ℝ):=by
      calc
        _≤2*(2*(E.H:ℝ))^4:=by gcongr;linarith only [wide]
        _=32*(E.H:ℝ)^4:=by ring
        _≤_:=cap
    exact_mod_cast lim
  refine ⟨⟨ai,bi,trial,wide,small⟩,?_⟩
  intro positive
  refine ⟨E.window,large,?_,E.width,ai,bi,fun a=>(trial a).2⟩
  exact div_pos (by exact_mod_cast positive) (sq_pos_of_pos (by exact_mod_cast E.positive))

end
end NoFourCircle.PrescribedBandwidth
