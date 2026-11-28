import NoFourOnACircleV3_2_DiameterCounting
import NoFourOnACircleV3_2_UnionGeometry

/-! # The diameter-count budget for the concrete lattice four-sets -/
namespace NoFourCircle.SquareDeletion
open Filter ThirdGraph TwoColourPopulation PaperScale BandwidthImplementation
noncomputable section

/-- The publication's exponent with ε=4/87 is exactly 14/3. All constants
in the four-site probability are absorbed uniformly over the physical
bandwidths of the construction. -/
theorem asymmetric_budget (law:diameterEstimate) {c:ℝ} (cp:0<c) (K:ℚ) (k0:0≤K) :
    ∀ᶠ n:ℕ in atTop,∀E:Construction c n,
      ((asymmetric n).card:ℚ)*K*E.H^16/(n:ℚ)^4≤n/(R n:ℚ):=by
  obtain ⟨C,c0,cnt⟩:=square_count_of_diameter law (4/87) (by norm_num)
  have grow:=((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (C*(K:ℝ))
  filter_upwards [width_range cp,grow] with n wid large
  intro E
  have np:0<n:=E.positive
  have n0:(0:ℝ)<n:=by exact_mod_cast np
  have n1:(1:ℝ)≤n:=by exact_mod_cast np
  have r0:(0:ℚ)<R n:=by exact_mod_cast E.window.positiveR
  have h0:(0:ℝ)≤E.H:=by exact_mod_cast (by linarith only [E.width] : (0:ℚ)≤E.H)
  have hL:(E.H:ℝ)≤(n:ℝ)^(1/1000:ℝ):=E.bandwidth.2.trans wid.2
  have h17:(E.H:ℝ)^17≤(n:ℝ)^(1/6:ℝ):=by
    apply (pow_le_pow_left₀ h0 hL 17).trans
    rw [←Real.rpow_natCast,←Real.rpow_mul n0.le]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
  have count:=cnt n np;norm_num at count
  have k':(0:ℝ)≤K:=by exact_mod_cast k0
  have a:((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^16*(R n:ℝ)≤((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^17:=by
    rw [pow_succ];nlinarith only [mul_le_mul_of_nonneg_left E.bandwidth.1 (show 0≤((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^16 by positivity)]
  have b:=mul_le_mul (mul_le_mul_of_nonneg_right count k') h17 (pow_nonneg h0 17) (by positivity)
  have z:=mul_le_mul_of_nonneg_right (show C*(K:ℝ)≤(n:ℝ)^(1/6:ℝ) from large) (show 0≤(n:ℝ)^(14/3:ℝ)*(n:ℝ)^(1/6:ℝ) by positivity)
  have exp: (n:ℝ)^(1/6:ℝ)*((n:ℝ)^(14/3:ℝ)*(n:ℝ)^(1/6:ℝ))=(n:ℝ)^5:=by
    rw [←Real.rpow_add n0,←Real.rpow_add n0];norm_num
  rw [exp] at z
  have total:((asymmetric n).card:ℝ)*(K:ℝ)*(E.H:ℝ)^16*(R n:ℝ)≤(n:ℝ)^5:=by nlinarith only [a,b,z]
  have qr:((asymmetric n).card:ℚ)*K*E.H^16*(R n:ℚ)≤(n:ℚ)^5:=by exact_mod_cast total
  apply (le_div_iff₀ r0).mpr
  rw [div_mul_eq_mul_div];apply (div_le_iff₀ (pow_pos (by exact_mod_cast np : (0:ℚ)<n) 4)).mpr
  exact qr.trans_eq (by ring)

end
end NoFourCircle.SquareDeletion
