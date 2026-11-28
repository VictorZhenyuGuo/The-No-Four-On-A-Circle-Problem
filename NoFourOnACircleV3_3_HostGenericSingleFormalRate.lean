import NoFourOnACircleV3_3_HostGenericReferenceError
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open SquareReference PopulationTransfer BandwidthImplementation
noncomputable section
set_option exponentiation.threshold 1024
theorem single_formal_rate {c n host} (E : HostPopulation.Construction c n host) (hh : (100:ℝ)≤E.H) (k : ℕ) :
    2*((2*E.H*referenceCap E.H*((256:ℚ)^k/k.factorial):ℚ):ℝ)≤20000*(E.H:ℝ)^(2000:ℝ)*256^k/(k.factorial:ℝ) := by
  have hhq : (100:ℚ)≤E.H:=by exact_mod_cast hh
  have hl : (1:ℚ)≤E.H:=by linarith only [hhq]
  have rh : 2≤referenceCap E.H := by
    unfold referenceCap
    have one : 1≤(9*E.H^2)^5:=by apply one_le_pow₀;nlinarith only [one_le_pow₀ hl (n:=2)]
    have base : (2:ℚ)≤2^512:=by norm_num
    exact base.trans (le_mul_of_one_le_right (by positivity) one)
  have rc:=zero_le_one.trans ((by norm_num : (1:ℚ)≤2).trans rh)
  have t : 2*E.H*referenceCap E.H≤E.H*referenceCap E.H^2 := by
    have q:=mul_le_mul_of_nonneg_right rh (mul_nonneg (zero_le_one.trans hl) rc)
    nlinarith only [q]
  have z:=mul_le_mul_of_nonneg_right t (by positivity : (0:ℚ)≤256^k/k.factorial)
  exact (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr z) (by norm_num)).trans (frozen_ref_error E hh k)

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
