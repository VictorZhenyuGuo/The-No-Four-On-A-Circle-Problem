import NoFourOnACircleV3_2_ErrorReserve
import NoFourOnACircleV3_2_FirstDiscrepancies
import NoFourOnACircleV3_2_JointSecondMoments
import NoFourOnACircleV3_2_RealZeroRate
import NoFourOnACircleV3_2_PaperAxisMoment

/-! # Simultaneous zeroth, first and second moments at the manuscript bandwidth -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
noncomputable section

def vacancyComparison {c n} (E : Construction c n) : Prop :=
  ∀(i : SecondGraph.Dir (R n)) (s : ℤ), let d:=point (FirstDirections.direction (R n) i)
    |(E.population.average (MomentVacancy.vacancy (R n) d s):ℝ)-
      (1-((model E).occupancy (commonAxis i s):ℝ))|≤(realWidth c n)^(-20:ℝ)

def recordComparison {c n} (E : Construction c n) : Prop :=
  ∀(d p : GridPoint),d∈dirs (R n) → ∀(x y : Option (FrozenLine.line n d p)),
    (∀u,x=some u→y≠some u) →
    ((|FrozenLine.recordTable E d p x y-FrozenLine.density E.α E.β E.H x y/(n:ℚ)^FrozenLine.size x y|:ℚ):ℝ)≤
      (realWidth c n)^(-20:ℝ)/(n:ℝ)^FrozenLine.size x y

def pointFirstComparison {c n} (E : Construction c n) : Prop :=
  ∀p∈grid n, |(pointMoment E p:ℝ)-((model E).reference p .free:ℝ)|≤
    firstDifferences E horizontalRoot (truncationOrder n) (pointFamily p) (pointFamily p) 1+(realWidth c n)^(-20:ℝ)

def lineFirstComparison {c n} (E : Construction c n) : Prop :=
  ∀b∈(model E).dirs,∀x F,supportedRecord ((grid n).filter (fun y=>aligned b x y=true)) F →
    let r:=frozenFamily n b x F
    |(lineFirstMoment E b x F:ℝ)-(((model E).recordDensity b x F/(n:ℚ)^recordSize F*(model E).lineReference b x F:ℚ):ℝ)|≤
    firstDifferences E b (truncationOrder n) r r n+(realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F

def axisFirstComparison {c n} (E : Construction c n) : Prop :=
  ∀b∈(model E).dirs,∀a, let r:=partnerFamily n (model E).heavy a
    let s:=partnerFamily n (aligned b) a
    |(axisFirstMoment E a:ℝ)-((((1-(model E).occupancy a)*(model E).axisReference b a):ℚ):ℝ)|≤
    firstDifferences E b (truncationOrder n) r s n+(realWidth c n)^(-20:ℝ)

structure MomentPaperWindow {c n} (E : Construction c n) : Prop where
  first : 0≤E.α ∧ E.α≤1
  second : 0≤E.β ∧ E.β≤1
  trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1
  width : (100:ℝ)≤E.H
  small : 2*SecondGraph.W E.H≤n
  rate : oneRootError c n (truncationOrder n)≤(realWidth c n)^(-20:ℝ)
  reserve : oneRootError c n (truncationOrder n)≤(realWidth c n)^(-21:ℝ)

private theorem eventually_probe_small {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,∀E : Construction c n,2*SecondGraph.W E.H≤n:=by
  have high:=((tendsto_rpow_atTop (by norm_num : 0<(999/1000:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 32
  filter_upwards [width_power cp 4 (by decide),high] with n cap large
  intro E
  have np : (0:ℝ)<n:=by exact_mod_cast E.positive
  have H1 : 1≤(E.H:ℝ):=by exact_mod_cast (show 1≤E.H by linarith only [E.width])
  have reach:=mul_le_mul large (cap E) (pow_nonneg (by linarith only [H1] : (0:ℝ)≤E.H) 4) (Real.rpow_nonneg np.le _)
  change 32*(E.H:ℝ)^4≤(n:ℝ)^(999/1000:ℝ)*(n:ℝ)^(1/1000:ℝ) at reach
  rw [←Real.rpow_add np] at reach
  norm_num at reach
  have small:=calc
    (2:ℝ)*(1+(E.H:ℝ))^4 ≤ 2*(2*(E.H:ℝ))^4 := by gcongr;linarith only [H1]
    _ = 32*(E.H:ℝ)^4 := by ring
    _ ≤ _ :=reach
  exact_mod_cast small

/-- One physical population supplies the vacancy and full frozen-line table, all three
first moments and both second moments. The five positive-order conclusions retain the
two explicit differences of deterministic finite integrals. -/
theorem paper_moment_window_near_unit : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃E : Construction c n,
    NearUnit E ∧ MomentPaperWindow E ∧ PatternLaw E ∧ 68+4*truncationOrder n≤R n ∧
    vacancyComparison E ∧ recordComparison E ∧
    pointFirstComparison E ∧ lineFirstComparison E ∧ axisFirstComparison E ∧
    axisCutoffComparison E ∧ lineCutoffComparison E := by
  obtain ⟨c,cp,rate⟩:=ExponentialBandwidth.paper_bandwidth 20001 2001 256 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c,cp,?_⟩
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rate 68,paper_square_trials_near_unit cp,lg.eventually_ge_atTop 10000000,complete_table_rank,
    FrozenLine.real_zero_rate cp,MomentVacancy.paper_axis_moment,eventually_probe_small cp] with n data give big dim zeros empty sm
  let k:=truncationOrder n
  let G:=realWidth c n
  change 1≤k ∧ 68+3*k≤R n ∧ _+_≤G^(-20:ℝ) at data
  obtain ⟨E,near,law,mu,α,β,trial,_⟩:=give
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  have gb : 1≤G:=by have e:=E.bandwidth.2;change (E.H:ℝ)≤G at e;linarith only [hh,e]
  have reserve :=one_root_reserve c n k gb data.2.2
  have firstRate : oneRootError c n k≤G^(-20:ℝ):=reserve.trans (Real.rpow_le_rpow_of_exponent_le gb (by norm_num))
  obtain ⟨δ,δnon,env,edge,δ4⟩:=zeros E hh
  refine ⟨E,near,⟨α,β,trial,hh,sm E,firstRate,reserve⟩,law,dim,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i s
    have result:=empty E.window E.positive E.prior E.μ E.H E.σ E.width mu α.2 E.slack.2.2 E.bandwidth.1
      E.slack.1 E.minDegree E.maxDegree E.firstLaw E.support i s
    rw [model_occupancy]
    push_cast
    apply result.trans
    have cmp : (n:ℝ)^(-(2/5):ℝ)*Real.exp (198*Real.log (((E.H:ℝ)+2)*4))≤(δ:ℝ) := by
      simpa only [envelope,Nat.cast_ofNat,show (66:ℝ)*(2+1)=198 by norm_num,show (2:ℝ)+2=4 by norm_num] using env
    apply cmp.trans
    have z : 0≤(δ:ℝ):=by exact_mod_cast δnon
    exact (show (δ:ℝ)≤4*(δ:ℝ) by linarith only [z]).trans δ4
  · intro d p hd x y good
    have result:=FrozenLine.frozen_law E law δ δnon env (by omega) α.1 α.2 β.1 β.2 d p hd x y good
    have raw : |FrozenLine.recordTable E d p x y-FrozenLine.density E.α E.β E.H x y/(n:ℚ)^FrozenLine.size x y|≤
        (4*δ)/(n:ℚ)^FrozenLine.size x y :=
      result.trans (div_le_div_of_nonneg_right (by linarith only [edge]) (pow_nonneg (Nat.cast_nonneg _) _))
    have conv:=(Rat.cast_le (K:=ℝ)).mpr raw
    rw [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] at conv
    exact conv.trans (div_le_div_of_nonneg_right δ4 (by positivity))
  · intro p hp
    exact (free_first_discrepancy E law α β trial k data.2.1 hh p hp).trans (add_le_add le_rfl firstRate)
  · intro b hb x F hF
    exact (line_first_discrepancy E law α β trial k data.2.1 hh b hb x F hF).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right firstRate (by positivity)))
  · intro b hb a
    exact (axis_first_discrepancy E law α β trial k data.2.1 hh b hb a).trans (add_le_add le_rfl firstRate)
  · intro d a
    apply (axis_discrepancy_at E law α β trial k data.2.1 hh d a).trans
    apply add_le_add le_rfl
    apply le_trans _ firstRate
    have one : 1≤G:=by have u:=E.bandwidth.2;change (E.H:ℝ)≤G at u;linarith only [hh,u]
    have et:=Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1056:ℝ)≤2000)
    apply add_le_add le_rfl
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left et (by norm_num : (0:ℝ)≤20000)) (by positivity)) (by positivity)
  · intro b hb x F hF
    apply (frozen_discrepancy_at E law α β trial k data.2.1 hh b hb x F hF).trans
    exact add_le_add le_rfl (div_le_div_of_nonneg_right firstRate (by positivity))

theorem paper_moment_window : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃E : Construction c n,
    MomentPaperWindow E ∧ PatternLaw E ∧ 68+4*truncationOrder n≤R n ∧
    vacancyComparison E ∧ recordComparison E ∧
    pointFirstComparison E ∧ lineFirstComparison E ∧ axisFirstComparison E ∧
    axisCutoffComparison E ∧ lineCutoffComparison E := by
  obtain ⟨c,hc,h⟩:=paper_moment_window_near_unit
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n witness
  obtain ⟨E,_,rest⟩:=witness
  exact ⟨E,rest⟩

theorem paper_moment_discrepancies : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃E : Construction c n,
    PatternLaw E ∧ 68+4*truncationOrder n≤R n ∧
    vacancyComparison E ∧ recordComparison E ∧
    pointFirstComparison E ∧ lineFirstComparison E ∧ axisFirstComparison E ∧
    axisCutoffComparison E ∧ lineCutoffComparison E := by
  obtain ⟨c,cp,result⟩:=paper_moment_window
  refine ⟨c,cp,?_⟩
  filter_upwards [result] with n data
  obtain ⟨E,_,rest⟩:=data
  exact ⟨E,rest⟩

end
end NoFourCircle.ThirdLayer.SquareReference
