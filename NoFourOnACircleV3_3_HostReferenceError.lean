import NoFourOnACircleV3_3_HostPaperWindow
import NoFourOnACircleV3_2_FrozenDiscrepancy
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open SquareReference PopulationTransfer BandwidthImplementation
noncomputable section
theorem frozen_ref_error {c n host} (E : HostPopulation.Construction c n host) (hh : (100:ℝ)≤E.H) (k : ℕ) :
    2*(((E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial):ℚ):ℝ))≤
    20000*(realWidth c n)^(2000:ℝ)*256^k/(k.factorial:ℝ) := by
  have hhq : (100:ℚ)≤E.H := by exact_mod_cast hh
  have rc : 0≤referenceCap E.H := by unfold referenceCap; positivity [E.width]
  have cap : referenceCap E.H≤E.H^528:=(by linarith only [rc] : referenceCap E.H≤2*referenceCap E.H).trans
    (referenceCap_power (by linarith only [hhq]))
  have h0 : 0≤E.H:=by linarith only [hhq]
  have hin : 1≤E.H:=by linarith only [hhq]
  have cmp : E.H*(referenceCap E.H)^2≤E.H^2000:=by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rc cap 2) h0).trans
    rw [←pow_mul,←pow_succ']
    exact pow_le_pow_right₀ hin (by decide)
  have cast : (((E.H*(referenceCap E.H)^2:ℚ):ℝ))≤(realWidth c n)^2000 :=
    (show ((E.H*referenceCap E.H^2:ℚ):ℝ)≤(E.H:ℝ)^2000 by exact_mod_cast cmp).trans
      (pow_le_pow_left₀ (by exact_mod_cast h0) E.bandwidth.2 2000)
  have base : 0≤((E.H*referenceCap E.H^2:ℚ):ℝ):=by exact_mod_cast mul_nonneg h0 (sq_nonneg _)
  have all:=mul_le_mul (by norm_num : (2:ℝ)≤20000) cast base (by norm_num)
  rw [show (2000:ℝ)=(2000:ℕ) by norm_num,Real.rpow_natCast]
  have scale:=mul_le_mul_of_nonneg_right all (by positivity : 0≤(256:ℝ)^k/(k.factorial:ℝ))
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,mul_assoc,mul_div_assoc] using scale

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
