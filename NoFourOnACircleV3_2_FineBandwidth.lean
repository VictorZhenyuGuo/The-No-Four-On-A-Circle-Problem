import NoFourOnACircleV3_2_ExperimentRates

/-! # Recovering the manuscript's real bandwidth from the integer half-bandwidth -/
namespace NoFourCircle.BandwidthImplementation
open Filter PaperScale TwoColourPopulation
noncomputable section

theorem floor_reciprocal {c n} (E : Construction c n) :
    1/(E.H:ℝ)≤1/realWidth c n+1/(n:ℝ):=by
  let G:=realWidth c n
  let j:=⌊(n:ℝ)/G⌋₊
  have hn : (0:ℝ)<n:=by exact_mod_cast (show 0<n from E.positive)
  have hp : 0<(E.H:ℝ):=by exact_mod_cast (show 0<E.H by linarith only [E.width])
  have gp:0<G:=Real.exp_pos _
  have flo:=E.floors n (le_refl _)
  change ((n:ℚ)/E.H).floor.toNat=j at flo
  have a:((n:ℚ)/E.H).floor<(j:ℤ)+1:=by omega
  have b:=(Rat.floor_lt_iff.mp a)
  have br : (n:ℝ)/E.H < (j:ℝ)+1:=by exact_mod_cast b
  have l : (j:ℝ)≤(n:ℝ)/G:=Nat.floor_le (div_nonneg hn.le gp.le)
  change 1/(E.H:ℝ)≤1/G+1/(n:ℝ)
  apply (le_of_mul_le_mul_right (a:= (n:ℝ)) ?_ hn)
  calc
    _=(n:ℝ)/E.H:=by ring
    _≤(n:ℝ)/G+1:=by linarith only [br,l]
    _=_:=by field_simp

theorem real_seventh {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,(realWidth c n)^7≤(n:ℝ):=by
  have up : 0<7*c:=by linarith only [cp]
  filter_upwards [width_range up,eventually_ge_atTop (1:ℕ)] with n bound pos
  have cast : (1:ℝ)≤n:=by exact_mod_cast pos
  calc
    _=realWidth (7*c) n:=by unfold realWidth;rw [←Real.exp_nat_mul];congr 1;ring
    _≤_:=bound.2
    _≤(n:ℝ) :=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le cast (show (1/1000:ℝ)≤1 by norm_num)

theorem real_width_tends {c : ℝ} (cp : 0<c) : Tendsto (realWidth c) atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  have big:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (100000*b)
  filter_upwards [big,width_range cp] with n large bound
  have fl : Real.log (n:ℝ)/100000<(R n:ℝ)+1:=Nat.lt_floor_add_one _
  change 100000*b≤Real.log (n:ℝ) at large
  linarith only [large,fl,bound.1]

theorem seventh_is_lower_order {c : ℝ} (cp : 0<c) (K ε : ℝ) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop,K/(realWidth c n)^7≤ε/realWidth c n:=by
  filter_upwards [(real_width_tends cp).eventually_ge_atTop (max 1 (K/ε))] with n bound
  let G:=realWidth c n
  have gp : 0<G:=Real.exp_pos _
  have g1 : 1≤G:=(le_max_left ..).trans bound
  have kn : K≤G*ε:=(div_le_iff₀ ep).mp ((le_max_right ..).trans bound)
  have g6 : G≤G^6:=by simpa only [pow_one] using pow_le_pow_right₀ g1 (by decide : 1≤6)
  change K/G^7≤ε/G
  apply (div_le_div_iff₀ (pow_pos gp 7) gp).mpr
  calc
    _≤(G^6*ε)*G:=mul_le_mul_of_nonneg_right (kn.trans (mul_le_mul_of_nonneg_right g6 ep.le)) gp.le
    _=_:=by ring

theorem transfer_seventh_cost {c n} (E : Construction c n) (growth : (realWidth c n)^7≤(n:ℝ)) (K : ℝ) (kp : 0≤K) :
    43/(12*(E.H:ℝ))+K/(E.H:ℝ)^7≤43/(12*realWidth c n)+(4+128*K)/(realWidth c n)^7:=by
  let G:=realWidth c n
  have h1 : (1:ℝ)≤E.H:=by exact_mod_cast (show 1≤E.H by linarith only [E.width])
  have g1 : (1:ℝ)≤G:=h1.trans E.bandwidth.2
  have gp:=zero_lt_one.trans_le g1
  have Hpos:=zero_lt_one.trans_le h1
  have gp7:=pow_pos gp 7
  have low : G≤(n:ℝ):=(by simpa only [pow_one] using pow_le_pow_right₀ g1 (by decide : 1≤7) : G≤G^7).trans growth
  have recip:=floor_reciprocal E
  change 1/(E.H:ℝ)≤1/G+1/(n:ℝ) at recip
  have rec' : 1/(E.H:ℝ)≤2/G:=by
    have h:=one_div_le_one_div_of_le gp low
    simp only [div_eq_mul_inv] at h recip ⊢;linarith only [h,recip]
  have powrec:=pow_le_pow_left₀ (one_div_nonneg.mpr Hpos.le) rec' 7
  rw [one_div_pow,div_pow] at powrec
  have nrec:=one_div_le_one_div_of_le gp7 growth
  have h:=mul_le_mul_of_nonneg_left recip (by norm_num : (0:ℝ)≤43/12)
  have b:=mul_le_mul_of_nonneg_left nrec (by norm_num : (0:ℝ)≤43/12)
  have d:=mul_le_mul_of_nonneg_left powrec kp
  have g0:=inv_nonneg.mpr gp7.le
  change 43/(12*(E.H:ℝ))+K/(E.H:ℝ)^7≤43/(12*G)+(4+128*K)/G^7
  simp only [div_eq_mul_inv,mul_inv_rev] at h b d ⊢
  norm_num at h b d ⊢
  linarith only [h,b,d,g0]

end
end NoFourCircle.BandwidthImplementation
