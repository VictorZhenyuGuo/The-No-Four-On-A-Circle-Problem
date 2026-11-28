import NoFourOnACircleV3_2_AxisComparison

/-! # Unconditional complete second moment for heavy axes with at most n root pairs -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale SecondGraph
open FirstSource FirstDirections FirstLineGraph BandwidthImplementation
open scoped BigOperators
noncomputable section
set_option exponentiation.threshold 12000
set_option maxRecDepth 6000

private theorem sparse_ref {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    {d : Direction} (hd : d∈inventory (R n)) (a : Axis) (sparse : (reflectedSupport E a).card≤n) :
    |(model E).axisReference d a|≤2*referenceCap E.H/n := by
  let m:=model E
  let A:=reflectedPairs (grid n) (aligned d) a
  have nn : (0:ℚ)<n:=by exact_mod_cast E.positive
  have gate v : |1-m.occupancy v|≤1:=by have h:=trial v;rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have sub : A⊆reflectedSupport E a := by
    intro e he
    obtain ⟨h,g,ne,al,ax⟩:=(mem_pairs ..).mp he
    exact (mem_pairs ..).mpr ⟨h,g,ne,List.any_eq_true.mpr ⟨d,hd,al⟩,ax⟩
  have cnt : (A.card:ℚ)≤n:=by exact_mod_cast (Finset.card_le_card sub).trans sparse
  have cap : 0≤2*referenceCap E.H := by unfold referenceCap;positivity [E.width]
  rw [reference_sum (model E) n d a (grid n).nodup_toList (Finset.toList_toFinset _),abs_div,abs_of_nonneg (sq_nonneg ((model E).n:ℚ))]
  apply (div_le_iff₀ (sq_pos_of_pos nn)).mpr
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have sum:=Finset.sum_le_sum (s:=A) (fun e he=>square_referenceWeight E α β gate d e ((mem_pairs ..).mp he).1)
  rw [Finset.sum_const,nsmul_eq_mul] at sum
  exact sum.trans ((mul_le_mul_of_nonneg_right cnt cap).trans_eq (by field_simp))

private theorem sparse_difference {c n} (E : Construction c n) (hh : 100≤E.H) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    {d : Direction} (hd : d∈inventory (R n)) (a : Axis) (sparse : (reflectedSupport E a).card≤n) :
    |axisMoment E a-formalMoment E d a|≤5*E.H^2600/n := by
  have h1 : 1≤E.H:=by linarith only [hh]
  have h0:=zero_le_one.trans h1
  have np : (1:ℚ)≤n:=by exact_mod_cast E.positive
  have nn := zero_lt_one.trans_le np
  have y : (2:ℚ)^512*(9*E.H)^4≤E.H^520 := by
    have x : 9*E.H≤E.H^2:=(mul_le_mul_of_nonneg_right (by linarith only [hh] : 9≤E.H) h0).trans_eq (sq _).symm
    apply (mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) (by linarith only [hh] : 2≤E.H) 512)
      (pow_le_pow_left₀ (by positivity) x 4) (by positivity) (pow_nonneg h0 _)).trans_eq
    rw [←pow_mul,←pow_add]
  have k : 8*W E.H≤E.H^9 := by
    have x : 1+E.H≤E.H^2:=by nlinarith only [hh,sq_nonneg (E.H-2)]
    apply (mul_le_mul (by linarith only [hh] : 8≤E.H) (pow_le_pow_left₀ (by linarith only [hh]) x 4) (by positivity) h0).trans_eq
    rw [←pow_mul,←pow_succ']
  have coef:=mul_le_mul (pow_le_pow_left₀ (by positivity) y 2) k (by unfold W;positivity) (sq_nonneg _)
  rw [←pow_mul,←pow_add] at coef
  have phy:=(sparse_actual E α β a sparse).trans (div_le_div_of_nonneg_right
    (coef.trans (pow_le_pow_right₀ h1 (by decide : 520*2+9≤2600))) nn.le)
  have ref:=(sparse_ref E α β trial hd a sparse).trans (div_le_div_of_nonneg_right (referenceCap_power (by linarith only [hh])) nn.le)
  have sqr:=pow_le_pow_left₀ (abs_nonneg _) ref 2
  rw [←abs_pow,div_pow,←pow_mul] at sqr
  have powN : (n:ℚ)≤(n:ℚ)^2:=by simpa using pow_le_pow_right₀ np (by decide : 1≤2)
  have big := sqr.trans (div_le_div₀ (pow_nonneg h0 _) (pow_le_pow_right₀ h1 (by decide : 528*2≤2600)) nn powN)
  have gate : |1-(model E).occupancy a|≤1:=by have t:=trial a;rw [abs_le];constructor <;> linarith only [t.1,t.2]
  have fm : |formalMoment E d a|≤E.H^2600/n := by
    rw [formalMoment,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) gate).trans big
  have z := (abs_sub (axisMoment E a) (formalMoment E d a)).trans (add_le_add phy fm)
  have pos : 0≤E.H^2600/(n:ℚ):=by positivity
  apply z.trans
  rw [mul_div_assoc]
  linarith only [pos]

theorem paper_sparse_axes {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,∃E : Construction c n,PatternLaw E ∧
    ∀d∈inventory (R n),∀a : Axis,(reflectedSupport E a).card≤n →
      ((|axisMoment E a-formalMoment E d a|:ℚ):ℝ) ≤ (n:ℝ)^(-(9/10):ℝ) := by
  have grow:=((tendsto_rpow_atTop (by norm_num : 0<(99/1000:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 5
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [paper_square_trials cp,width_power cp 2600 (by decide),grow,lg.eventually_ge_atTop 10000000] with n sets power gain big
  obtain ⟨E,law,α,β,trial,_⟩:=sets
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  refine ⟨E,law,?_⟩
  intro d hd a hs
  exact ((Rat.cast_le (K:=ℝ)).mpr (sparse_difference E (by exact_mod_cast hh) α β trial hd a hs)).trans
    (strong_size E (by exact_mod_cast E.positive) (power E) gain)

end
end NoFourCircle.ThirdLayer.SquareReference
