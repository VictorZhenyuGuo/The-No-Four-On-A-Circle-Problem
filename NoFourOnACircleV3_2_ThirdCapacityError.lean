import NoFourOnACircleV3_2_ThirdUnionSpread
import NoFourOnACircleV3_2_ThirdParameters
import NoFourOnACircleV3_2_ResourceExcess
namespace NoFourCircle.ThirdGraph
open TwoColourPopulation PaperScale ThirdLayer.ThirdSpread ThirdLayer.MergedRootLines
noncomputable section
set_option maxHeartbeats 550000
set_option exponentiation.threshold 10001

theorem bounded_costs {c n} (E : Construction c n) (room : E.H^2600≤(n:ℚ)) :
    let r:ℚ:=R n;let N:ℚ:=n;let H:=E.H
    32*H/N≤32/r ∧ 1800*r^3*(1/H^4+rootError E)≤12600/r ∧
      weightBound H*(1/N+(13122:ℚ)*r^6*3^40*(4*(2*SecondGraph.W H)^80)/N^2)≤2/r := by
  let r:ℚ:=R n;let N:ℚ:=n;let H:=E.H
  have r1 : 1≤r:=by dsimp [r];exact_mod_cast E.window.positiveR
  have rh : r≤H:=by exact_mod_cast E.bandwidth.1
  have h2 : (2:ℚ)≤H:=E.width.le
  have h1 : (1:ℚ)≤H:=r1.trans rh
  have p : 0<r:=zero_lt_one.trans_le r1
  have hp : 0<H:=zero_lt_one.trans_le h1
  have np : 0<N:=by dsimp [N];exact_mod_cast (show 0<n from E.positive)
  have grow (k : ℕ) (small : k≤2600) : H^k≤N:=(pow_le_pow_right₀ h1 small).trans room
  have r2 : H*r≤N:=(mul_le_mul_of_nonneg_left rh hp.le).trans (by simpa [sq] using grow 2 (by decide))
  have r4 : r^4≤H^4:=pow_le_pow_left₀ p.le rh 4
  have den : 0<H^4:=pow_pos hp _
  have error : 1/H^4+rootError E≤7/H^4:=by
    dsimp [rootError,H];have le:=pow_le_pow_right₀ h1 (show 4≤10 by decide)
    have q:=div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤6) den le
    change 6/E.H^10≤6/E.H^4 at q;simp only [div_eq_mul_inv] at q ⊢;linarith only [q]
  have w : weightBound H≤H^530:=by
    have hC : ((2:ℚ)^512*9^4)≤H^526:=by
      have a : (2:ℚ)^512≤H^512:=pow_le_pow_left₀ (by norm_num) h2 _
      have b : (9:ℚ)^4≤H^14:=(by norm_num : (9:ℚ)^4≤2^14).trans (pow_le_pow_left₀ (by norm_num) h2 _)
      exact (mul_le_mul a b (by norm_num) (pow_nonneg hp.le _)).trans_eq (by rw [←pow_add])
    calc
      _=(2^512*9^4)*H^4:=by change 2^512*(9*H)^4=(2^512*9^4)*H^4; rw [mul_pow,mul_assoc]
      _≤H^526*H^4:=mul_le_mul_of_nonneg_right hC (pow_nonneg hp.le _)
      _=_:=by rw [←pow_add]
  have f : 2*SecondGraph.W H≤H^9:=by
    have k : (1+H)^4≤(2*H)^4:=pow_le_pow_left₀ (by positivity) (by linarith) _
    have five : (32:ℚ)≤H^5:=(by norm_num : (32:ℚ)≤2^5).trans (pow_le_pow_left₀ (by norm_num) h2 _)
    rw [mul_pow] at k
    calc
      _≤32*H^4:=by dsimp only [SecondGraph.W];linarith only [k]
      _≤H^5*H^4:=mul_le_mul_of_nonneg_right five (pow_nonneg hp.le _)
      _=_:=by rw [←pow_add]
  have k : ((13122:ℚ)*3^40*4)≤H^80:=(by norm_num : (13122:ℚ)*3^40*4≤2^80).trans (pow_le_pow_left₀ (by norm_num) h2 _)
  have wp : 0≤weightBound H:=by unfold weightBound;positivity
  have fp : 0≤2*SecondGraph.W H:=by unfold SecondGraph.W;positivity
  let A:ℚ:=(13122:ℚ)*r^6*3^40*(4*(2*SecondGraph.W H)^80)
  have coarse : weightBound H*((13122:ℚ)*r^6*3^40*(4*(2*SecondGraph.W H)^80))*r≤N^2:=by
    have a : (2*SecondGraph.W H)^80≤H^720:=by simpa only [←pow_mul] using pow_le_pow_left₀ fp f 80
    calc
      _=((13122:ℚ)*3^40*4)*weightBound H*r^6*(2*SecondGraph.W H)^80*r := by ac_rfl
      _≤H^80*H^530*H^6*H^720*H:=by
        apply mul_le_mul _ rh p.le (by positivity)
        apply mul_le_mul _ a (pow_nonneg fp _) (by positivity)
        apply mul_le_mul _ (pow_le_pow_left₀ p.le rh 6) (pow_nonneg p.le _) (by positivity)
        exact mul_le_mul k w wp (pow_nonneg hp.le _)
      _=H^1337:=by rw [←pow_add H 80 530,←pow_add H (80+530) 6,←pow_add H (80+530+6) 720,←pow_succ H (80+530+6+720)]
      _≤N:=grow _ (by decide)
      _≤N^2:=by simpa only [pow_one] using pow_le_pow_right₀ (show 1≤N by dsimp [N];exact_mod_cast E.positive) (by decide : 1≤2)
  have wn : weightBound H*r≤N:=by
    calc
      _≤H^530*H:=mul_le_mul w rh p.le (pow_nonneg hp.le _)
      _=H^531:=by rw [←pow_succ H 530]
      _≤N:=grow _ (by decide)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact (div_le_div_iff₀ np p).mpr (by linarith only [r2])
  · apply (mul_le_mul_of_nonneg_left error (by positivity : 0≤1800*r^3)).trans
    apply (le_div_iff₀ p).mpr
    change 1800*r^3*(7/H^4)*r≤12600
    rw [mul_assoc (1800*r^3) (7/H^4) r,div_mul_eq_mul_div,←mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    have id : 1800*r^3*(7*r)=12600*r^4:=by ring
    rw [id];exact mul_le_mul_of_nonneg_left r4 (by norm_num)
  · change weightBound H*(1/N+A/N^2)≤2/r
    have left : weightBound H/N≤1/r:=(div_le_div_iff₀ np p).mpr (by simpa only [one_mul] using wn)
    have right : weightBound H*A/N^2≤1/r:=(div_le_div_iff₀ (pow_pos np _) p).mpr (by simpa only [one_mul] using coarse)
    rw [mul_add,mul_one_div,←mul_div_assoc]
    calc
      _≤1/r+1/r:=add_le_add left right
      _=2/r:=by ring

end
end NoFourCircle.ThirdGraph
