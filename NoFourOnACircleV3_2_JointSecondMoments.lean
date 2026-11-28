import NoFourOnACircleV3_2_FrozenDiscrepancy

/-! # The full two-root cutoff on the same physical population for axes and frozen lines -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstDirections PaperScale PopulationTransfer BandwidthImplementation
noncomputable section

/-- Reading both labels of each selected ordinary line, before expanding
the positive obstruction, is also within the original logarithmic rank. -/
theorem complete_table_rank : ∀ᶠ n : ℕ in atTop,68+4*truncationOrder n≤R n := by
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [lg.eventually_ge_atTop 1000000000000,(Real.tendsto_log_atTop.comp lg).eventually_ge_atTop 1] with n big logbig
  let L:=Real.log (n:ℝ)
  let k:=truncationOrder n
  change (1000000000000:ℝ)≤L at big
  change 1≤Real.log L at logbig
  have lp : 0≤L:=by linarith only [big]
  have pos : 0<Real.log L:=zero_lt_one.trans_le logbig
  have z:=(Nat.floor_le (Real.sqrt_nonneg (L/Real.log L)))
  change (k:ℝ)≤Real.sqrt (L/Real.log L) at z
  have sq:=(pow_le_pow_left₀ (Nat.cast_nonneg _) z 2).trans_eq (Real.sq_sqrt (div_nonneg lp pos.le))
  have sk:=sq.trans (div_le_self lp logbig)
  have upper : 1000000*(k:ℝ)≤L:=by nlinarith only [sk,big,sq_nonneg ((k:ℝ)-1000000)]
  change 68+4*k≤⌊L/100000⌋₊
  apply Nat.le_floor
  push_cast
  linarith only [upper,big]

def axisCutoffComparison {c n} (E : Construction c n) : Prop :=
  ∀(d : Direction) (a : Axis), let k:=truncationOrder n
  |(axisMoment E a:ℝ)-(formalMoment E d a:ℝ)|≤
    |pinnedCut E d a k-independentCut E d a k|+
    |pinnedNext E d a k-independentNext E d a k|+(realWidth c n)^(-20:ℝ)

def lineCutoffComparison {c n} (E : Construction c n) : Prop :=
  ∀b∈(model E).dirs,∀x F,supportedRecord ((grid n).filter (fun y=>aligned b x y=true)) F →
    let k:=truncationOrder n
    |(frozenMoment E b x F:ℝ)-(frozenPrediction E b x F:ℝ)|≤
      |frozenPinned E b x F k false-frozenIndependent E b x F k false|+
      |frozenPinned E b x F k true-frozenIndependent E b x F k true|+
      (realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F

/-- The same c and the same two-layer sampler work for all physical
resources and all complete line records, including the two-root diagonal. -/
theorem paper_joint_second_moments : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃E : Construction c n,
    PatternLaw E ∧ 68+4*truncationOrder n≤R n ∧ axisCutoffComparison E ∧ lineCutoffComparison E := by
  obtain ⟨c,cp,rate⟩:=ExponentialBandwidth.paper_bandwidth 20000 2000 256 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c,cp,?_⟩
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rate 68,paper_square_trials cp,lg.eventually_ge_atTop 10000000,complete_table_rank] with n data give big dim
  let k:=truncationOrder n
  let G:=realWidth c n
  change 1≤k ∧ 68+3*k≤R n ∧ _+_≤G^(-20:ℝ) at data
  obtain ⟨E,law,α,β,trial,_⟩:=give
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  refine ⟨E,law,dim,?_,?_⟩
  · intro d a
    apply (axis_discrepancy_at E law α β trial k data.2.1 hh d a).trans
    apply add_le_add le_rfl;apply le_trans _ data.2.2
    have one : 1≤G:=by have u:=E.bandwidth.2;change (E.H:ℝ)≤G at u;linarith only [hh,u]
    have et:=Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1056:ℝ)≤2000)
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left et (by norm_num : (0:ℝ)≤20000)) (by positivity)) (by positivity)
  · intro b hb x F hF
    apply (frozen_discrepancy_at E law α β trial k data.2.1 hh b hb x F hF).trans
    exact add_le_add le_rfl (div_le_div_of_nonneg_right data.2.2 (by positivity))

end
end NoFourCircle.ThirdLayer.SquareReference
