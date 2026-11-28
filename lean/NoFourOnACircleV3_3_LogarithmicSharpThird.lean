import NoFourOnACircleV3_3_LogarithmicThreeLayer
import NoFourOnACircleV3_3_HostSquareSharpMassSize

/-! The sharp 43/12 third-layer correction on an actual logarithmic source. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter Real PaperScale BandwidthImplementation FirstSource ThirdGraph TwoColourPopulation
open ThirdLayer.HostGenericTransfer ThirdLayer.HostMergedRootLines ThirdLayer.PopulationTransfer
noncomputable section
set_option maxHeartbeats 1000000

theorem transfer_sharp_cost {c n host} (E : HostPopulation.Construction c n host) (growth : (realWidth c n)^7≤(n:ℝ)) (K : ℝ) (kp : 0≤K) :
    43/(12*(E.H:ℝ))+K/(E.H:ℝ)^7≤43/(12*realWidth c n)+(4+128*K)/(realWidth c n)^7:=by
  let G:=realWidth c n
  have h1 : (1:ℝ)≤E.H:=by exact_mod_cast (show 1≤E.H by linarith only [E.width])
  have g1 : (1:ℝ)≤G:=h1.trans E.bandwidth.2
  have gp:=zero_lt_one.trans_le g1
  have Hpos:=zero_lt_one.trans_le h1
  have gp7:=pow_pos gp 7
  have low : G≤(n:ℝ):=(by simpa only [pow_one] using pow_le_pow_right₀ g1 (by decide : 1≤7) : G≤G^7).trans growth
  have recip:=implemented_reciprocal E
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


/-- Proposition third at the actual prescribed H=log n, with an explicit
smaller-order remainder and the same sample's proved deletion budget. -/
theorem logarithmic_sharp_third : ∀ᶠ n : ℕ in atTop,
    ∃c : ℝ,0<c ∧ realWidth c n=log (n:ℝ) ∧
      ∃S : ThreeLayerSample c n (squareHost n),
        (n:ℝ)*(1/2-43/(12*log (n:ℝ))-3699204/(log (n:ℝ))^7)≤
          (HostThird.thirdMean S.source S.load S.degrees:ℝ) := by
  filter_upwards [logarithmic_three_layer,HostSquareSharpMass.third_size,
    power_room logarithmic_admissible,seventh logarithmic_admissible,
    logarithmic_admissible.power_bound 7 1 (by norm_num),eventually_ge_atTop (1:ℕ)]
    with n give sharp room seventh realroom positive
  obtain ⟨c,cp,eq,src⟩:=give
  have inside : ∀p∈squareHost n,p∈squarePoints n := fun p hp=>List.mem_toFinset.mp hp
  have nonempty : 0<(HostAxisMass.allowed n (squareHost n)).length := by
    rw [square_allowed,show (squarePoints n).length=n*n from length_rectanglePoints n n]
    exact Nat.mul_pos positive positive
  obtain ⟨S⟩:=src (squareHost n) inside nonempty
  have third:=sharp S.source S.load S.degrees S.comparison
    (by exact_mod_cast S.window.width) (room S.source eq) (seventh S.source eq)
  have cost:=transfer_sharp_cost S.source
    (by simpa only [eq,Real.rpow_one] using realroom) 28900 (by norm_num)
  rw [eq] at cost
  norm_num only [show (4:ℝ)+128*28900=3699204 by norm_num] at cost
  have q:=(Rat.cast_le (K:=ℝ)).mpr third
  push_cast at q
  refine ⟨c,cp,eq,S,?_⟩
  have bound:=mul_le_mul_of_nonneg_left
    (show (1/2:ℝ)-43/(12*log (n:ℝ))-3699204/(log (n:ℝ))^7≤
      1/2-43/(12*(S.source.H:ℝ))-28900/(S.source.H:ℝ)^7 by linarith only [cost])
    (Nat.cast_nonneg (α:=ℝ) n)
  exact bound.trans q

/-- The displayed sharp third-layer remainder is literally smaller order
than the leading reciprocal-logarithmic correction. -/
theorem logarithmic_sharp_third_remainder :
    Asymptotics.IsLittleO atTop
      (fun n : ℕ => (3699204:ℝ)/(log (n:ℝ))^7)
      (fun n : ℕ => 1/log (n:ℝ)) := by
  have limit : Tendsto (fun n : ℕ => 1/log (n:ℝ)) atTop (nhds 0) := by
    simpa only [one_div] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have small := (Asymptotics.isLittleO_pow_id (𝕜:=ℝ) (n:=7) (by decide)).comp_tendsto limit
  simpa only [Function.comp_apply,one_div_pow,mul_one_div] using small.const_mul_left (3699204:ℝ)

end
end NoFourCircle.PrescribedBandwidth
