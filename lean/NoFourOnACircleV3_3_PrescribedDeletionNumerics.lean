import NoFourOnACircleV3_3_PrescribedThirdNumerics
import NoFourOnACircleV3_3_HostFiniteDeletion

/-! Uniform small source errors and arithmetic deletion for prescribed bandwidths. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter Real PaperScale BandwidthImplementation ThirdGraph RootTestGeometry
open ThirdLayer.HostMergedRootLines TwoColourPopulation FirstSource FrozenLine SquareDeletion
open ThirdLayer.PopulationTransfer
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

theorem zero_rate {H : ℕ→ℝ} (ad : Admissible H) : ∀ᶠ n : ℕ in atTop,∀{c host} (E : HostPopulation.Construction c n host), realWidth c n=H n →
    (100:ℝ)≤E.H → ∃δ : ℚ,0≤δ ∧ envelope n E.H 2≤(δ:ℝ) ∧ E.H/(n:ℚ)≤δ ∧
      4*(δ:ℝ)≤(realWidth c n)^(-20:ℝ) := by
  have grow:=((tendsto_rpow_atTop (by norm_num : 0<(399/1000:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 4
  filter_upwards [ad.power_bound 832 (1/1000) (by norm_num),grow] with n wid large
  intro c host E eqH hh
  let G:=realWidth c n
  let T:=⌈G⌉₊
  have x0 : 0<(E.H:ℝ) := by linarith only [hh]
  have g100 : (100:ℝ)≤G :=hh.trans E.bandwidth.2
  have g0 : 0<G:=by linarith only [g100]
  have gt : G≤(T:ℝ) := Nat.le_ceil G
  have t100 := g100.trans gt
  have tx : (E.H:ℝ)≤(T:ℝ):=E.bandwidth.2.trans gt
  have t2 : (T:ℝ)≤G^2:=by
    have f:=Nat.ceil_lt_add_one g0.le
    change (T:ℝ)<G+1 at f
    nlinarith only [f,g100,sq_nonneg (G-1)]
  have pw : (T:ℝ)^416≤(n:ℝ)^(1/1000:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg T) t2 416).trans
    rw [←pow_mul]
    simpa only [G,eqH] using wid
  have rn : (1:ℝ)≤n := by exact_mod_cast E.positive
  have tpos : (0:ℚ)<T:=by exact_mod_cast (show 0<(T:ℝ) by linarith only [t100])
  have hn : (0:ℚ)<n := by exact_mod_cast E.positive
  have hq : E.H≤(T:ℚ):=by exact_mod_cast tx
  have R:=frozen_scalar_choice n (T:ℚ) rn (by exact_mod_cast t100) (by exact_mod_cast pw) large
  let δ : ℚ :=1/(4*(T:ℚ)^20)
  refine ⟨δ,by dsimp [δ];positivity,?_,(div_le_div_of_nonneg_right hq hn.le).trans R.2,?_⟩
  · apply le_trans _ R.1
    unfold envelope
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (add_le_add tx le_rfl) (by positivity))
  · have e : 4*(δ:ℝ)=1/(T:ℝ)^20:=by dsimp [δ];push_cast;field_simp
    rw [e,Real.rpow_neg g0.le,show (20:ℝ)=(20:ℕ) by norm_num,Real.rpow_natCast,one_div]
    exact inv_anti₀ (pow_pos g0 _) (pow_le_pow_left₀ g0.le gt 20)


theorem asymmetric_budget {H : ℕ→ℝ} (ad : Admissible H) (K : ℚ) (k0 : 0≤K) :
    ∀ᶠ n : ℕ in atTop,∀{c host},∀E : HostPopulation.Construction c n host, realWidth c n=H n →
      ((asymmetric n).card:ℚ)*K*E.H^16/(n:ℚ)^4≤n/(R n:ℚ):=by
  obtain ⟨δ,dp,C,c0,cnt⟩:=Arithmetic.square_power_saving
  have half : 0<δ/2:=by linarith only [dp]
  have grow:=((tendsto_rpow_atTop half).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C*(K:ℝ))
  filter_upwards [cnt,actual_power ad 17 (δ/2) half,grow] with n count width large
  intro c host E eqH
  have n0:(0:ℝ)<n:=by exact_mod_cast E.positive
  have r0:(0:ℚ)<R n:=by exact_mod_cast E.window.positiveR
  have h0:(0:ℝ)≤E.H:=by exact_mod_cast (by linarith only [E.width] : (0:ℚ)≤E.H)
  have kp:(0:ℝ)≤K:=by exact_mod_cast k0
  have a:((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^16*(R n:ℝ)≤((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^17:=by
    rw [pow_succ];nlinarith only [mul_le_mul_of_nonneg_left E.bandwidth.1 (show 0≤((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^16 by positivity)]
  have b:=mul_le_mul (mul_le_mul_of_nonneg_right count kp) (width E eqH) (pow_nonneg h0 17) (by positivity)
  have z:=mul_le_mul_of_nonneg_right (show C*(K:ℝ)≤(n:ℝ)^(δ/2) from large) (show 0≤(n:ℝ)^(5-δ)*(n:ℝ)^(δ/2) by positivity)
  have exp: (n:ℝ)^(δ/2)*((n:ℝ)^(5-δ)*(n:ℝ)^(δ/2))=(n:ℝ)^5:=by
    rw [←Real.rpow_add n0,←Real.rpow_add n0,show δ/2+(5-δ+δ/2)=(5:ℝ) by ring]
    norm_num
  rw [exp] at z
  have total:((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^16*(R n:ℝ)≤(n:ℝ)^5:=by nlinarith only [a,b,z]
  have qr:((asymmetric n).card:ℚ)*K*E.H^16*(R n:ℚ)≤(n:ℚ)^5:=by exact_mod_cast total
  apply (le_div_iff₀ r0).mpr
  rw [div_mul_eq_mul_div];apply (div_le_iff₀ (pow_pos (by exact_mod_cast E.positive : (0:ℚ)<n) 4)).mpr
  exact qr.trans_eq (by ring)


end
end NoFourCircle.PrescribedBandwidth
