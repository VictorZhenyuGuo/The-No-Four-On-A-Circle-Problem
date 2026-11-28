import NoFourOnACircleV3_2_WeakAsymmetricBudget
import NoFourOnACircleV3_2_ThirdSizeTheorem

/-! # Quantitative small terms at the actual third-layer bandwidth -/
namespace NoFourCircle.ThirdGraph
open Filter TwoColourPopulation PaperScale ThirdLayer.ThirdSpread ThirdLayer.MergedRootLines BandwidthImplementation
noncomputable section

theorem bandwidth_seventh {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,∀E : Construction c n,E.H^7≤(B n:ℚ):=by
  have grow := (tendsto_rpow_atTop (show (0:ℝ)<1/200000 by norm_num)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [SquareDeletion.bandwidth_subpower cp 7 (by decide) (1/200000) (by norm_num),grow.eventually_ge_atTop 2] with n bound large
  intro E
  have hn : (1:ℝ)≤n:=by exact_mod_cast E.positive
  let t:=(n:ℝ)^(1/200000:ℝ)
  have t0 : 0≤t:=Real.rpow_nonneg (by positivity) _
  have tt : t^2=x n:=by dsimp only [t,x];rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg n)];norm_num
  change 2≤t at large
  have b:=E.window.upper
  rw [←tt] at b
  have le:t≤(B n:ℝ):=by nlinarith only [b,mul_nonneg t0 (sub_nonneg.mpr large)]
  exact_mod_cast (bound E).trans le

theorem fine_sampling_factor {c n} (E : Construction c n) (room : E.H^7≤(B n:ℚ)) :
    1-15/E.H^7≤factor n E.σ:=by
  let H:=E.H
  have h1 : 1≤H:=by dsimp [H];linarith only [E.width]
  have hp:=zero_lt_one.trans_le h1
  have h7:=pow_pos hp 7
  have bp:(1:ℚ)<B n:=by exact_mod_cast (show 1<B n by have:=E.window.base;omega)
  have castroom:(H:ℝ)^7≤(B n:ℝ):=by exact_mod_cast room
  have Hr:(0:ℝ)<(H:ℝ)^7:=by exact_mod_cast h7
  have n1:(1:ℝ)≤n:=by exact_mod_cast E.positive
  have sig:(E.σ:ℝ)≤2/(H:ℝ)^7:=by
    apply E.slack.2.1.trans
    rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ Hr (castroom.trans (E.window.lower.trans (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num))))) (by norm_num)
  have s : E.σ≤2/H^7:=by exact_mod_cast sig
  have er : NibbleScale.scale (B n) (-51000)≤1/H^7:=by
    apply le_trans _ (one_div_le_one_div_of_le h7 room)
    rw [one_div,←zpow_neg_one];exact zpow_le_zpow_right₀ bp.le (by norm_num)
  have last:=div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤12) h7 room
  apply le_trans _ (le_max_right _ _ : 1-E.σ-NibbleScale.scale (B n) (-51000)-12/(B n:ℚ)≤factor n E.σ)
  dsimp only [H] at s er last;simp only [div_eq_mul_inv] at s er last ⊢;linarith only [s,er,last]

theorem fine_raw_costs {c n} (E : Construction c n) (room : E.H^2600≤(n:ℚ)) :
    let H:=E.H;let N:ℚ:=n;let r:ℚ:=R n
    32*H/N≤32/H^7 ∧ 1800*r^3*(2/N+rootError E)≤14400/H^7 ∧
      weightBound H*(1/N+rejectionCost n H)≤2/H^7:=by
  intro H N r
  have r1:1≤r:=by dsimp [r];exact_mod_cast E.window.positiveR
  have rh:r≤H:=by exact_mod_cast E.bandwidth.1
  have h2:(2:ℚ)≤H:=E.width.le
  have h1:1≤H:=r1.trans rh
  have hp:=zero_lt_one.trans_le h1
  have p:=zero_lt_one.trans_le r1
  have np:0<N:=by dsimp [N];exact_mod_cast (show 0<n from E.positive)
  have grow (k : ℕ) (small : k≤2600) : H^k≤N:=(pow_le_pow_right₀ h1 small).trans room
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
  have large : A*weightBound H*H^7≤N^2:=by
    have a : (2*SecondGraph.W H)^80≤H^720:=by simpa only [←pow_mul] using pow_le_pow_left₀ fp f 80
    calc
      _=((13122:ℚ)*3^40*4)*weightBound H*r^6*(2*SecondGraph.W H)^80*H^7:=by dsimp only [A];ac_rfl
      _≤H^80*H^530*H^6*H^720*H^7:=by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp.le _)
        apply mul_le_mul _ a (pow_nonneg fp _) (by positivity)
        apply mul_le_mul _ (pow_le_pow_left₀ p.le rh 6) (pow_nonneg p.le _) (by positivity)
        exact mul_le_mul k w wp (pow_nonneg hp.le _)
      _=H^1343:=by simp only [←pow_add]
      _≤N:=grow _ (by decide)
      _≤N^2:=by
        have hN : 1≤N:=by dsimp [N];exact_mod_cast E.positive
        simpa only [pow_one] using pow_le_pow_right₀ hN (by decide : 1≤2)
  have cost : weightBound H*H^7≤N:=by
    apply (mul_le_mul_of_nonneg_right w (pow_nonneg hp.le _)).trans
    rw [←pow_add];exact grow _ (by decide)
  have ep:=div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤2) (pow_pos hp 10) (grow 10 (by decide))
  have sum : 2/N+rootError E≤8/H^10:=by unfold rootError;change 2/N+6/H^10≤8/H^10;simp only [div_eq_mul_inv] at ep ⊢;linarith only [ep]
  have sz:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le rh 3) (div_nonneg (by norm_num : (0:ℚ)≤8) (pow_nonneg hp.le 10))
  refine ⟨?_,?_,?_⟩
  · apply (div_le_div_iff₀ np (pow_pos hp 7)).mpr
    have a:=grow 8 (by decide);rw [pow_succ] at a
    linarith only [mul_le_mul_of_nonneg_left a (by norm_num : (0:ℚ)≤32)]
  · apply (mul_le_mul_of_nonneg_left sum (by positivity : (0:ℚ)≤1800*r^3)).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left sz (by norm_num : (0:ℚ)≤1800)).trans_eq
    field_simp;ring
  · change weightBound H*(1/N+A/N^2)≤2/H^7
    have left : weightBound H/N≤1/H^7:=(div_le_div_iff₀ np (pow_pos hp 7)).mpr (by simpa only [one_mul] using cost)
    have right : weightBound H*A/N^2≤1/H^7:=(div_le_div_iff₀ (pow_pos np 2) (pow_pos hp 7)).mpr (by simpa only [mul_comm (weightBound H) A,one_mul] using large)
    rw [mul_add,mul_one_div,←mul_div_assoc]
    calc
      _≤1/H^7+1/H^7:=add_le_add left right
      _=2/H^7:=by ring

end
end NoFourCircle.ThirdGraph
