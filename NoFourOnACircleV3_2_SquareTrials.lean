import NoFourOnACircleV3_2_AxisOmissions
import NoFourOnACircleV3_2_FixedMomentRate

/-! # Valid reference trials and the two physical diagonal losses -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale
open FirstSource FirstDirections MomentVacancy LocalProbeLoss BandwidthImplementation
open scoped BigOperators
noncomputable section

/-- The intensity slack in the actual construction absorbs the positive
special-axis boundary term, so all entries define genuine Bernoulli trials. -/
theorem table_probability {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    {u : ℝ} (up : 0≤u) (gap : (E.α:ℝ)≤1-2*u) (small : 3*(E.H:ℝ)≤(n:ℝ)*u)
    (a : Axis) : 0≤(model E).occupancy a ∧ (model E).occupancy a≤1 := by
  by_cases hit : (physicalBase n a).Nonempty
  · obtain ⟨i,s,rfl⟩:=represented hit
    have lim:=occupancy_bound E i s α β
    refine ⟨lim.1,lim.2.trans ?_⟩
    apply (Rat.cast_le (K:=ℝ)).mp
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,Rat.cast_ofNat]
    have np : (0:ℝ)<n:=by exact_mod_cast E.positive
    have ratio := (div_le_iff₀ np).mpr (small.trans_eq (mul_comm ..))
    have ab : (E.α:ℝ)*(E.β:ℝ)≤(E.α:ℝ) := by exact_mod_cast mul_le_of_le_one_right α.1 β.2
    have ab1 : (E.α:ℝ)*(E.β:ℝ)≤1 :=ab.trans (by exact_mod_cast α.2)
    have non : 0≤3*(E.H:ℝ)/(n:ℝ) := by positivity [E.width]
    have p:=mul_le_of_le_one_left non ab1
    linarith only [p,ratio,ab,gap,up]
  · have ax : (model E).occupancy a=0 := by
      change (∑g∈physicalBase n a,_)=0
      rw [Finset.not_nonempty_iff_eq_empty.mp hit,Finset.sum_empty]
    rw [ax];norm_num

/-- Intensities on the same two-colour probability space as the moment estimates. -/
def NearUnit {c n} (E : Construction c n) : Prop :=
  (1-12*(n:ℝ)^(-(1/100000):ℝ)≤(E.α:ℝ) ∧ (E.α:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ)) ∧
  (1-16*(n:ℝ)^(-(1/100000):ℝ)≤(E.β:ℝ) ∧ (E.β:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ))

theorem paper_square_trials_near_unit {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∃ E : Construction c n,NearUnit E ∧ PatternLaw E ∧ 0<E.μ ∧ (0≤E.α ∧ E.α≤1) ∧ (0≤E.β ∧ E.β≤1) ∧
    (∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1) ∧
    (∀a,(omittedMass E a:ℝ)≤(n:ℝ)^(-(9/10):ℝ)) := by
  have grow {a : ℝ} (ha : 0<a) (b : ℝ) := ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop b
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [two_layer_theorem cp,width_power cp 1 (by decide),width_power cp 2600 (by decide),
    grow (by norm_num : 0<(1/100000:ℝ)) 32,grow (by norm_num : 0<(9/10:ℝ)) 3,
    grow (by norm_num : 0<(99/1000:ℝ)) 5,lg.eventually_ge_atTop 10000000] with n data H1 Hhigh big three five huge
  obtain ⟨E,aw,bw,_,_,law⟩:=data
  have np : (1:ℝ)≤n:=by exact_mod_cast E.positive
  have nn:=zero_lt_one.trans_le np
  let u:=(n:ℝ)^(-(1/100000):ℝ)
  have u0 : 0≤u:=Real.rpow_nonneg nn.le _
  have upper : u≤1/32 := by
    dsimp [u];rw [Real.rpow_neg nn.le];simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<32) big
  have ai : 0≤E.α ∧ E.α≤1 := by
    have a : 0≤(E.α:ℝ) ∧ (E.α:ℝ)≤1:=by constructor <;> linarith only [aw.1,aw.2,upper,u0]
    exact_mod_cast a
  have bi : 0≤E.β ∧ E.β≤1 := by
    have b : 0≤(E.β:ℝ) ∧ (E.β:ℝ)≤1:=by constructor <;> linarith only [bw.1,bw.2,upper,u0]
    exact_mod_cast b
  have ht : 0≤(E.H:ℝ):=by exact_mod_cast (show 0≤E.H by linarith only [E.width])
  have low : 3*(E.H:ℝ)≤(n:ℝ)*u := by
    have a : (E.H:ℝ)≤(n:ℝ)^(1/1000:ℝ) :=by simpa only [pow_one] using H1 E
    calc
      _ ≤ (n:ℝ)^(9/10:ℝ)*(n:ℝ)^(1/1000:ℝ) := mul_le_mul three a ht (Real.rpow_nonneg nn.le _)
      _ = (n:ℝ)^((9/10:ℝ)+1/1000) := (Real.rpow_add nn ..).symm
      _ ≤ (n:ℝ)^((1:ℝ)+ -(1/100000:ℝ)) :=Real.rpow_le_rpow_of_exponent_le np (by norm_num)
      _ = (n:ℝ)*u :=by rw [Real.rpow_add nn,Real.rpow_one]
  have apos : (0:ℝ)<(E.α:ℝ) := by linarith only [aw.1,upper]
  have mpos : 0<E.μ := by
    have z : (0:ℚ)<(n:ℚ)*E.μ := by exact_mod_cast apos
    exact pos_of_mul_pos_right z (Nat.cast_nonneg _)
  refine ⟨E,⟨aw,bw⟩,law,mpos,ai,bi,table_probability E ai bi u0 aw.2 low,?_⟩
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at huge
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [huge]
  have h100 : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  intro a
  have natural:=(Rat.cast_le (K:=ℝ)).mpr (square_omitted_mass E ai bi a (by exact_mod_cast h100))
  push_cast at natural
  apply natural.trans
  apply (div_le_iff₀ nn).mpr
  have z:=mul_le_mul five (Hhigh E) (pow_nonneg ht 2600) (Real.rpow_nonneg nn.le _)
  change 5*(E.H:ℝ)^2600≤(n:ℝ)^(99/1000:ℝ)*(n:ℝ)^(1/1000:ℝ) at z
  rw [←Real.rpow_add nn] at z
  convert z using 1
  conv_lhs => rhs;rw [←Real.rpow_one (n:ℝ)]
  rw [←Real.rpow_add nn];norm_num

theorem paper_square_trials_positive {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∃ E : Construction c n,PatternLaw E ∧ 0<E.μ ∧ (0≤E.α ∧ E.α≤1) ∧ (0≤E.β ∧ E.β≤1) ∧
    (∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1) ∧
    (∀a,(omittedMass E a:ℝ)≤(n:ℝ)^(-(9/10):ℝ)) := by
  filter_upwards [paper_square_trials_near_unit cp] with n h
  obtain ⟨E,_,rest⟩:=h
  exact ⟨E,rest⟩

theorem paper_square_trials {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∃ E : Construction c n,PatternLaw E ∧ (0≤E.α ∧ E.α≤1) ∧ (0≤E.β ∧ E.β≤1) ∧
    (∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1) ∧
    (∀a,(omittedMass E a:ℝ)≤(n:ℝ)^(-(9/10):ℝ)) := by
  filter_upwards [paper_square_trials_positive cp] with n data
  obtain ⟨E,law,_,rest⟩:=data
  exact ⟨E,law,rest⟩

end
end NoFourCircle.ThirdLayer.SquareReference
