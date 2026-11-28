import NoFourOnACircleV3_2_PaperScale

/-! Explicit asymptotic wrappers for the unnamed execution estimates in
Section 2. The time, slack and scale are the actual rounded nibble parameters. -/
namespace NoFourCircle.ExecutionAsymptotics
open Filter Real PaperScale NibbleSchedule
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

def reciprocal (n : ℕ) : ℝ := 1/(B n:ℝ)
def slack (n : ℕ) : ℝ := (reciprocal n)^5000
def rounds (n : ℕ) : ℝ := (numberOfRounds (B n):ℝ)

theorem reciprocal_cast (n : ℕ) : ((1/(B n:ℚ):ℚ):ℝ)=reciprocal n := by
  simp [reciprocal]
theorem slack_cast (n : ℕ) : (((1/(B n:ℚ):ℚ)^5000:ℚ):ℝ)=slack n := by
  simp [slack,reciprocal]

theorem base_tendsto : Tendsto (fun n : ℕ=>(B n:ℝ)) atTop atTop := by
  have grow : Tendsto x atTop atTop:=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100000)).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [grow.eventually_ge_atTop (b+1)] with n hn
  have bound : x n<(B n:ℝ)+1:=Nat.lt_floor_add_one (x n)
  linarith only [hn,bound]

theorem rounds_le (n : ℕ) : rounds n≤(B n:ℝ)^4 := by
  have bound : numberOfRounds (B n)≤(B n)^4:=by
    unfold numberOfRounds
    calc
      _≤(B n)^3*(B n):=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _=(B n)^4:=by ring
  unfold rounds
  exact_mod_cast bound

theorem time_slack_ratio : Tendsto (fun n=>rounds n*slack n/reciprocal n) atTop (𝓝 0) := by
  have limit:= (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<4995)).comp base_tendsto
  apply squeeze_zero' (g:=fun n=>(B n:ℝ)^(-(4995:ℝ)))
  · exact Eventually.of_forall (fun n=>by unfold rounds slack reciprocal;positivity)
  · filter_upwards [base_tendsto.eventually_gt_atTop 0] with n bp
    have bound:=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (rounds_le n) (show 0≤slack n by unfold slack;positivity))
      (show 0≤reciprocal n by unfold reciprocal;positivity)
    apply bound.trans_eq
    unfold slack reciprocal
    rw [Real.rpow_neg bp.le,show (4995:ℝ)=(4995:ℕ) by norm_num,Real.rpow_natCast]
    field_simp
  · exact limit

/-- The literal T*eta=o(b) assertion; T is numberOfRounds(B(n)). -/
theorem time_slack_littleO : (fun n=>rounds n*slack n)=o[atTop] reciprocal := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr time_slack_ratio
  filter_upwards [base_tendsto.eventually_gt_atTop 0] with n bp
  intro zero
  have positive : 0<reciprocal n:=by unfold reciprocal;positivity
  exact False.elim (positive.ne' zero)

def overlapEnvelope (n : ℕ) : ℝ := (B n:ℝ)^(-(72345:ℝ))

theorem overlap_envelope_ratio : Tendsto (fun n=>overlapEnvelope n/slack n) atTop (𝓝 0) := by
  have limit:=(tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<67345)).comp base_tendsto
  apply limit.congr'
  filter_upwards [base_tendsto.eventually_gt_atTop 0] with n bp
  dsimp only [Function.comp_def]
  unfold overlapEnvelope slack reciprocal
  rw [Real.rpow_neg bp.le,Real.rpow_neg bp.le,
    show (67345:ℝ)=(67345:ℕ) by norm_num,show (72345:ℝ)=(72345:ℕ) by norm_num,
    Real.rpow_natCast,Real.rpow_natCast]
  field_simp

theorem overlap_envelope_littleO : overlapEnvelope=o[atTop] slack := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr overlap_envelope_ratio
  filter_upwards [base_tendsto.eventually_gt_atTop 0] with n bp
  intro zero
  have positive : 0<slack n:=by unfold slack reciprocal;positivity
  exact False.elim (positive.ne' zero)

/-- Applies to any sequence of actual histories/rounds satisfying the uniform
numerical envelope; the estimate does not require a fixed round. -/
theorem overlap_charge_littleO (charge : ℕ→ℝ)
    (bound : ∀ᶠ n in atTop,0≤charge n ∧ charge n≤overlapEnvelope n) :
    charge=o[atTop] slack := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
  · apply squeeze_zero'
    · filter_upwards [bound] with n h
      exact div_nonneg h.1 (by unfold slack;positivity)
    · filter_upwards [bound] with n h
      exact div_le_div_of_nonneg_right h.2 (by unfold slack;positivity)
    · exact overlap_envelope_ratio
  · filter_upwards [base_tendsto.eventually_gt_atTop 0] with n bp
    intro zero
    have positive : 0<slack n:=by unfold slack reciprocal;positivity
    exact False.elim (positive.ne' zero)

/-- The exact p*r²*C envelope used in the actual round certificate. -/
theorem overlap_charge_bound {n : ℕ} (bp : 0<(B n:ℝ)) (p r C : ℝ)
    (rp : 0≤r) (cp : 0≤C) (prob : p≤(B n:ℝ)^(-(97348:ℝ)))
    (rank : r≤B n) (codegree : C≤(B n:ℝ)^25001) :
    p*r^2*C≤overlapEnvelope n := by
  have first := mul_le_mul_of_nonneg_right prob (sq_nonneg r)
  have second := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp rank 2)
    (Real.rpow_nonneg bp.le (-(97348:ℝ)))
  have left := mul_le_mul_of_nonneg_right (first.trans second) cp
  have right := mul_le_mul_of_nonneg_left codegree
    (show 0≤(B n:ℝ)^(-(97348:ℝ))*(B n:ℝ)^2 by positivity)
  apply (left.trans right).trans_eq
  unfold overlapEnvelope
  rw [Real.rpow_neg bp.le,Real.rpow_neg bp.le,
    show (97348:ℝ)=(97348:ℕ) by norm_num,show (72345:ℝ)=(72345:ℕ) by norm_num,
    Real.rpow_natCast,Real.rpow_natCast]
  field_simp

/-- Uniformity permits choosing an arbitrary legal history and round at each n. -/
theorem round_overlap_littleO (p r C : ℕ→ℝ)
    (bounds : ∀ᶠ n in atTop,0≤p n ∧ 0≤r n ∧ 0≤C n ∧
      p n≤(B n:ℝ)^(-(97348:ℝ)) ∧ r n≤B n ∧ C n≤(B n:ℝ)^25001) :
    (fun n=>p n*(r n)^2*C n)=o[atTop] slack := by
  apply overlap_charge_littleO
  filter_upwards [bounds,base_tendsto.eventually_gt_atTop 0] with n h bp
  exact ⟨mul_nonneg (mul_nonneg h.1 (sq_nonneg _)) h.2.2.1,
    overlap_charge_bound bp (p n) (r n) (C n) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩

def accumulatedCheckEnvelope (n : ℕ) : ℝ := rounds n*exp (-(n:ℝ)^(1/5:ℝ))

theorem check_loss_every_power_ratio (k : ℕ) :
    Tendsto (fun n=>accumulatedCheckEnvelope n*(B n:ℝ)^k) atTop (𝓝 0) := by
  have root : Tendsto (fun n : ℕ=>(n:ℝ)^(1/5:ℝ)) atTop atTop:=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).comp tendsto_natCast_atTop_atTop
  have limit:=(tendsto_pow_mul_exp_neg_atTop_nhds_zero (5*(k+4))).comp root
  have power (n : ℕ) : ((n:ℝ)^(1/5:ℝ))^(5*(k+4))=(n:ℝ)^(k+4) := by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    have eq : (1/5:ℝ)*(5*(k+4):ℕ)=(k+4:ℕ):=by push_cast;ring
    rw [eq,Real.rpow_natCast]
  have last : Tendsto (fun n : ℕ=>(n:ℝ)^(k+4)*exp (-(n:ℝ)^(1/5:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,power] using limit
  apply squeeze_zero' (g:=fun n : ℕ=>(n:ℝ)^(k+4)*exp (-(n:ℝ)^(1/5:ℝ)))
  · exact Eventually.of_forall (fun n=>by unfold accumulatedCheckEnvelope rounds;positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have base : (B n:ℝ)≤n:=by
      apply (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/100000))).trans
      simpa only [x,Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn : (1:ℝ)≤n) (by norm_num : (1/100000:ℝ)≤1)
    have bound : rounds n*(B n:ℝ)^k≤(n:ℝ)^(k+4):=by
      calc
        _≤(B n:ℝ)^4*(B n:ℝ)^k:=mul_le_mul_of_nonneg_right (rounds_le n) (by positivity)
        _=(B n:ℝ)^(k+4):=by rw [←pow_add];congr 1;omega
        _≤(n:ℝ)^(k+4):=pow_le_pow_left₀ (Nat.cast_nonneg _) base _
    have h:=mul_le_mul_of_nonneg_right bound (exp_pos (-(n:ℝ)^(1/5:ℝ))).le
    unfold accumulatedCheckEnvelope
    nlinarith only [h]
  · exact last

/-- For every fixed power, all T actual degree checks together have smaller
than that power's error. This is a bound on their union, requiring no independence. -/
theorem check_loss_every_power (k : ℕ) :
    accumulatedCheckEnvelope=o[atTop] (fun n=>(B n:ℝ)^(-(k:ℝ))) := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
  · apply (check_loss_every_power_ratio k).congr'
    filter_upwards [base_tendsto.eventually_gt_atTop 0] with n bp
    rw [Real.rpow_neg bp.le,Real.rpow_natCast,div_inv_eq_mul]
  · filter_upwards [base_tendsto.eventually_gt_atTop 0] with n bp
    intro zero
    exact False.elim ((Real.rpow_pos_of_pos bp (-(k:ℝ))).ne' zero)

end
end NoFourCircle.ExecutionAsymptotics
