import NoFourOnACircleV3_2_DiameterCounting
import NoFourOnACircleV3_2_UnionGeometry

/-! # Any fixed power saving for asymmetric four-sets in the square suffices -/
namespace NoFourCircle.SquareDeletion
open Filter PaperScale BandwidthImplementation TwoColourPopulation
noncomputable section

/-- The square-specific geometric hypothesis accepts any positive saving. -/
def squarePowerSaving : Prop :=
  ∃δ : ℝ,0<δ ∧ ∃K : ℝ,0≤K ∧ ∀ᶠ n : ℕ in atTop,
    ((asymmetric n).card:ℝ)≤K*(n:ℝ)^(5-δ)

/-- A fixed power of the actual bandwidth fits under every positive power of n. -/
theorem bandwidth_subpower {c : ℝ} (cp : 0<c) (m : ℕ) (mp : 0<m) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀E : Construction c n,(E.H:ℝ)^m≤(n:ℝ)^ε:=by
  let u:=(m:ℝ)*c/(1000*ε)
  have m0 : 0<(m:ℝ):=by exact_mod_cast mp
  have up : 0<u:=by dsimp only [u];positivity
  filter_upwards [width_range up] with n bound
  intro E
  have h0 : (0:ℝ)≤E.H:=by exact_mod_cast (by linarith only [E.width] : (0:ℚ)≤E.H)
  have positive : 0≤realWidth u n:=(Real.exp_pos _).le
  have factor:=Real.rpow_le_rpow positive bound.2 (show 0≤1000*ε by positivity)
  have wid : (realWidth c n)^m=(realWidth u n)^(1000*ε):=by
    unfold realWidth;rw [←Real.exp_nat_mul,←Real.exp_mul]
    congr 1;dsimp only [u];field_simp
  have powId : ((n:ℝ)^(1/1000:ℝ))^(1000*ε)=(n:ℝ)^ε:=by
    rw [←Real.rpow_mul (Nat.cast_nonneg n)];congr 1;ring
  exact (pow_le_pow_left₀ h0 E.bandwidth.2 m).trans (wid ▸factor.trans_eq powId)

theorem weak_asymmetric_budget (law : squarePowerSaving) {c : ℝ} (cp : 0<c) (K : ℚ) (k0 : 0≤K) :
    ∀ᶠ n : ℕ in atTop,∀E : Construction c n,
      ((asymmetric n).card:ℚ)*K*E.H^16/(n:ℚ)^4≤n/(R n:ℚ):=by
  obtain ⟨δ,dp,C,c0,cnt⟩:=law
  have half : 0<δ/2:=by linarith only [dp]
  have grow:=((tendsto_rpow_atTop half).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C*(K:ℝ))
  filter_upwards [cnt,bandwidth_subpower cp 17 (by decide) (δ/2) half,grow] with n count width large
  intro E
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

theorem square_saving_of_diameter (law : diameterEstimate) : squarePowerSaving:=by
  obtain ⟨C,cp,count⟩:=square_count_of_diameter law (4/87) (by norm_num)
  refine ⟨1/3,by norm_num,C,cp.le,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n pos
  have h:=count n (by omega)
  norm_num at h ⊢;exact h

end
end NoFourCircle.SquareDeletion
