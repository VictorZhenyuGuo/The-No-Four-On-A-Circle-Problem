import NoFourOnACircleV3_2_ThirdUnionSpread
import NoFourOnACircleV3_2_ThirdSizeRate
import NoFourOnACircleV3_2_ResourceExcess
namespace NoFourCircle.ThirdGraph
open TwoColourPopulation PaperScale ThirdLayer.ThirdSpread ThirdLayer.MergedRootLines
noncomputable section
set_option maxHeartbeats 550000
set_option exponentiation.threshold 10001

theorem basic_costs {c n} (E : Construction c n) :
    let r:ℚ:=R n
    1≤r ∧ r≤E.H ∧ r≤(B n:ℚ) ∧ (1-15/r≤factor n E.σ) ∧
    tolerance E≤1/r ∧ 0≤tolerance E := by
  let r:ℚ:=R n
  have r1:1≤r:=by dsimp [r];exact_mod_cast E.window.positiveR
  have rp:0<r:=zero_lt_one.trans_le r1
  have rh:r≤E.H:=by exact_mod_cast E.bandwidth.1
  have rank:100*r^2≤(B n:ℚ):=by dsimp [r];exact_mod_cast E.window.rank
  have rb:r≤(B n:ℚ):=by nlinarith only [rank,mul_nonneg rp.le (sub_nonneg.mpr r1),rp.le]
  have b1:1<(B n:ℚ):=by exact_mod_cast (show 1<B n by have :=E.window.base;omega)
  have rn : (0:ℝ)<R n:=by exact_mod_cast E.window.positiveR
  have np : (1:ℝ)≤n:=by exact_mod_cast E.positive
  have real : (E.σ:ℝ)≤2/(R n:ℝ):=by
    apply E.slack.2.1.trans
    rw [Real.rpow_neg (by positivity),div_eq_mul_inv];apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply inv_anti₀ rn
    dsimp [r] at rb
    exact ((by exact_mod_cast (show R n≤B n by exact_mod_cast rb) : (R n:ℝ)≤B n).trans E.window.lower).trans (Real.rpow_le_rpow_of_exponent_le np (by norm_num))
  have sig : E.σ≤2/r:=by apply (Rat.cast_le (K:=ℝ)).mp;simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,r] using real
  have ie : NibbleScale.scale (B n) (-51000)≤1/r:=by
    apply le_trans _ (one_div_le_one_div_of_le rp rb)
    rw [one_div,←zpow_neg_one]
    exact zpow_le_zpow_right₀ b1.le (by norm_num)
  have third:=div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤12) rp rb
  have small:1-15/r≤factor n E.σ:=by
    apply le_trans _ (le_max_right ..)
    simp only [div_eq_mul_inv] at sig ie third ⊢
    linarith only [sig,ie,third]
  have tp : 1≤E.H:=r1.trans rh
  have powH : r≤E.H^20:=rh.trans (by simpa only [pow_one] using pow_le_pow_right₀ tp (by decide : 1≤20))
  exact ⟨r1,rh,rb,small,one_div_le_one_div_of_le rp powH,by dsimp [tolerance];positivity⟩

end
end NoFourCircle.ThirdGraph
