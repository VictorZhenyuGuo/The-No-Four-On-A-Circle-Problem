import NoFourOnACircleV3_3_HostUnionGeometry
import NoFourOnACircleV3_3_ArithmeticSquareCounting
import NoFourOnACircleV3_2_WeakAsymmetricBudget

/-! # Unconditional asymmetric deletion budget, uniform over every host -/
namespace NoFourCircle.HostDeletion
open SquareDeletion Filter PaperScale BandwidthImplementation TwoColourPopulation
noncomputable section
/-- A fixed power of the actual bandwidth fits under every positive power of n. -/
theorem bandwidth_subpower {c : ℝ} (cp : 0<c) (m : ℕ) (mp : 0<m) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀{host : Finset GridPoint},∀E : HostPopulation.Construction c n host,(E.H:ℝ)^m≤(n:ℝ)^ε:=by
  let u:=(m:ℝ)*c/(1000*ε)
  have m0 : 0<(m:ℝ):=by exact_mod_cast mp
  have up : 0<u:=by dsimp only [u];positivity
  filter_upwards [width_range up] with n bound
  intro host E
  have h0 : (0:ℝ)≤E.H:=by exact_mod_cast (by linarith only [E.width] : (0:ℚ)≤E.H)
  have positive : 0≤realWidth u n:=(Real.exp_pos _).le
  have factor:=Real.rpow_le_rpow positive bound.2 (show 0≤1000*ε by positivity)
  have wid : (realWidth c n)^m=(realWidth u n)^(1000*ε):=by
    unfold realWidth;rw [←Real.exp_nat_mul,←Real.exp_mul]
    congr 1;dsimp only [u];field_simp
  have powId : ((n:ℝ)^(1/1000:ℝ))^(1000*ε)=(n:ℝ)^ε:=by
    rw [←Real.rpow_mul (Nat.cast_nonneg n)];congr 1;ring
  exact (pow_le_pow_left₀ h0 E.bandwidth.2 m).trans (wid ▸factor.trans_eq powId)

theorem weak_asymmetric_budget {c : ℝ} (cp : 0<c) (K : ℚ) (k0 : 0≤K) :
    ∀ᶠ n : ℕ in atTop,∀{host : Finset GridPoint},∀E : HostPopulation.Construction c n host,
      ((asymmetric n).card:ℚ)*K*E.H^16/(n:ℚ)^4≤n/(R n:ℚ):=by
  obtain ⟨δ,dp,C,c0,cnt⟩:=Arithmetic.square_power_saving
  have half : 0<δ/2:=by linarith only [dp]
  have grow:=((tendsto_rpow_atTop half).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C*(K:ℝ))
  filter_upwards [cnt,bandwidth_subpower cp 17 (by decide) (δ/2) half,grow] with n count width large
  intro host E
  have n0:(0:ℝ)<n:=by exact_mod_cast E.positive
  have r0:(0:ℚ)<R n:=by exact_mod_cast E.window.positiveR
  have h0:(0:ℝ)≤E.H:=by exact_mod_cast (by linarith only [E.width] : (0:ℚ)≤E.H)
  have kp:(0:ℝ)≤K:=by exact_mod_cast k0
  have a:((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^16*(R n:ℝ)≤((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^17:=by
    rw [pow_succ];nlinarith only [mul_le_mul_of_nonneg_left E.bandwidth.1 (show 0≤((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^16 by positivity)]
  have b:=mul_le_mul (mul_le_mul_of_nonneg_right count kp) (width E) (pow_nonneg h0 17) (by positivity)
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
end NoFourCircle.HostDeletion
