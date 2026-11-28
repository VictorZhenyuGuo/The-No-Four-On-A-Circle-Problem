import NoFourOnACircleV3_2_ResourceRepresentatives
import NoFourOnACircleV3_2_ThirdLoads
import NoFourOnACircleV3_2_ReflectionDomain
import NoFourOnACircleV3_2_MomentDiscrepancies

/-! # All private resources always fit their fractional capacity at the paper bandwidth -/
namespace NoFourCircle.ThirdGraph
open Filter FirstDirections FirstLineGraph SecondGraph PaperScale TwoColourPopulation ThirdLayer
open ThirdLayer.MergedRootLines ThirdLayer.SquareReference BandwidthImplementation
noncomputable section
set_option exponentiation.threshold 12000

theorem paper_power_room {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,∀E : Construction c n,
    (100:ℝ)≤E.H → E.H^2600≤(n:ℚ):=by
  filter_upwards [eventual_omissions cp] with n om
  intro E hh
  have q:=om E hh
  have one : (1:ℝ)≤realWidth c n:=(by linarith only [hh] : (1:ℝ)≤E.H).trans E.bandwidth.2
  have small : (realWidth c n)^(-21:ℝ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos one (by norm_num)
  have np : (0:ℝ)<n:=by exact_mod_cast E.positive
  have u:=(div_le_one np).mp (q.trans small)
  have hp : (0:ℝ)≤(E.H:ℝ)^2600:=pow_nonneg (by linarith only [hh]) _
  exact_mod_cast (show (E.H:ℝ)^2600≤n by linarith only [u,hp])

theorem private_fits {c n} (E : Construction c n) (w : MomentPaperWindow E) (room : E.H^2600≤(n:ℚ))
    (i : Role (R n)) : (2:ℚ)^512*(9*E.H)^4≤(n:ℚ)*coeff (R n) i:=by
  have r0 : (0:ℚ)<R n:=by exact_mod_cast E.window.positiveR
  have rH : (R n:ℚ)≤E.H:=by exact_mod_cast E.bandwidth.1
  have hh : (100:ℚ)≤E.H:=by exact_mod_cast w.width
  have h1 : 1≤E.H:=by linarith only [hh]
  have h0:=zero_le_one.trans h1
  have t0 := (type_range E.window.positiveR i).1
  rw [←coeff_cast] at t0
  have t : 1/(2*(R n:ℚ))^2≤coeff (R n) i:=by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact t0
  apply le_trans _ (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg n))
  rw [mul_one_div,le_div_iff₀ (sq_pos_of_pos (by positivity))]
  have constant : (2:ℚ)^512*9^4*4≤E.H^100:=(by norm_num : (2:ℚ)^512*9^4*4≤100^100).trans (pow_le_pow_left₀ (by norm_num) hh _)
  calc
    (2:ℚ)^512*(9*E.H)^4*(2*(R n:ℚ))^2≤(2:ℚ)^512*(9*E.H)^4*(2*E.H)^2:=by gcongr
    _=((2:ℚ)^512*9^4*4)*E.H^6:=by ring
    _≤E.H^100*E.H^6:=mul_le_mul_of_nonneg_right constant (pow_nonneg h0 _)
    _=E.H^106:=by rw [←pow_add]
    _≤E.H^2600:=pow_le_pow_right₀ h1 (by decide)
    _≤n:=room

end
end NoFourCircle.ThirdGraph
