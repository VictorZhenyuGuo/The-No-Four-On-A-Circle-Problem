import NoFourOnACircleV3_2_FrozenOmissions
import NoFourOnACircleV3_2_AxisComparison
/-! # Common-line root omissions on the full rare-record scale -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
open JointPattern JointPattern.History SecondGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

def frozenActualLoss {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let X:=asExperiment E
  let m:=model E
  let L:=(grid n).filter (fun y=>aligned b x y=true)
  let M:=frozenMarks F
  |∑p∈L,∑q∈L.filter (TwoLineRoots.bad M p),∑o∈X.atoms,if actualRecord b x (X.first o) (X.second o)=F then
      X.law.mass o*m.actual (X.first o) (X.second o) p*m.actual (X.first o) (X.second o) q else 0|/(n:ℚ)^2

def frozenFormalLoss {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :=
  let m:=model E
  let L:=(grid n).filter (fun y=>aligned b x y=true)
  let M:=frozenMarks F
  |∑p∈L,∑q∈L.filter (TwoLineRoots.bad M p),
      m.recordDensity b x F*m.reference p (.fixed b F)*m.reference q (.fixed b F)/(n:ℚ)^recordSize F|/(n:ℚ)^2

theorem frozen_omitted_bound {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gate : ∀a,|1-(model E).occupancy a|≤1) (hh : 100≤E.H)
    (b : Direction) (hb : b∈(model E).dirs) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) :
    frozenActualLoss E b x F+frozenFormalLoss E b x F≤(5*E.H^2600/(n:ℚ))/(n:ℚ)^recordSize F := by
  let H:=E.H
  have h1 : 1≤H:=by linarith only [hh]
  have h0:=zero_le_one.trans h1
  have w0 : 0≤W H:=by unfold W;positivity
  have w1 : 1≤W H:=one_le_pow₀ (by linarith only [h0])
  have w : W H≤H^8 := by
    have x : 1+H≤H^2:=by nlinarith only [hh,sq_nonneg (H-2)]
    exact (pow_le_pow_left₀ (by linarith only [h0]) x 4).trans_eq (pow_mul ..).symm
  have s : recordSize F≤2:=by cases F <;> simp [recordSize]
  have wS : (W H)^recordSize F ≤ H^16:=
    (pow_le_pow_right₀ w1 s).trans ((pow_le_pow_left₀ w0 w 2).trans_eq (pow_mul ..).symm)
  let raw:=(2:ℚ)^512*(9*H)^4
  have raw0 : 0≤raw:=by dsimp [raw];positivity
  have rawCap : raw≤H^520 := by
    have p:=pow_le_pow_left₀ (by norm_num : (0:ℚ)≤2) (by linarith only [hh] : 2≤H) 512
    have x : 9*H≤H^2:=(mul_le_mul_of_nonneg_right (by linarith only [hh] : 9≤H) h0).trans_eq (sq H).symm
    exact (mul_le_mul p (pow_le_pow_left₀ (by positivity) x 4) (by positivity) (pow_nonneg h0 _)).trans_eq (by rw [←pow_mul,←pow_add])
  have raw2:=(pow_le_pow_left₀ raw0 rawCap 2).trans_eq (pow_mul ..).symm
  have H0 :=pow_nonneg h0 2600
  have pnum : 36*raw^2*(W H)^recordSize F≤H^2600 := by
    rw [mul_assoc]
    apply (mul_le_mul (by linarith only [hh] : 36≤H) (mul_le_mul raw2 wS (pow_nonneg w0 _) (pow_nonneg h0 _)) (by positivity) h0).trans
    rw [←pow_add,←pow_succ']
    exact pow_le_pow_right₀ h1 (by decide)
  have ref0 : 0≤referenceCap H:=by unfold referenceCap;positivity
  have ref : referenceCap H≤H^528 :=
    (by linarith only [ref0] : referenceCap H≤2*referenceCap H).trans (referenceCap_power (by linarith only [hh]))
  have rnum : 9*H*(referenceCap H)^2≤H^2600 := by
    have x : 9*H≤H^2:=(mul_le_mul_of_nonneg_right (by linarith only [hh] : 9≤H) h0).trans_eq (sq H).symm
    apply (mul_le_mul x (pow_le_pow_left₀ ref0 ref 2) (sq_nonneg _) (sq_nonneg _)).trans
    rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ h1 (by decide)
  have pc:=frozen_actual_loss E α β b hb x F
  have rc:=frozen_formal_loss E α β gate b hb x F
  apply (add_le_add pc rc).trans
  rw [←add_div,pow_succ (n:ℚ) (recordSize F)]
  have p : 0≤(n:ℚ)^recordSize F*(n:ℚ):=by positivity
  apply (div_le_div_of_nonneg_right (by linarith only [pnum,rnum,H0] :
      36*raw^2*W H^recordSize F+9*H*referenceCap H^2≤5*H^2600) p).trans_eq
  ring

theorem paper_frozen_omission {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∃E : Construction c n,PatternLaw E ∧ ∀(b : Direction),b∈(model E).dirs→∀(x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site),
      ((frozenActualLoss E b x F+frozenFormalLoss E b x F:ℚ):ℝ)≤(n:ℝ)^(-(9/10):ℝ)/(n:ℝ)^recordSize F := by
  have grow:=((tendsto_rpow_atTop (by norm_num : 0<(99/1000:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 5
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [paper_square_trials cp,width_power cp 2600 (by decide),grow,lg.eventually_ge_atTop 10000000] with n data pw gain big
  obtain ⟨E,law,α,β,trial,_⟩:=data
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  have gate a : |1-(model E).occupancy a|≤1:=by have t:=trial a;rw [abs_le];constructor <;> linarith only [t.1,t.2]
  have rate:=strong_size E (by exact_mod_cast E.positive) (pw E) gain
  refine ⟨E,law,?_⟩
  intro b hb x F
  have z:=(Rat.cast_le (K:=ℝ)).mpr (frozen_omitted_bound E α β gate (by exact_mod_cast hh) b hb x F)
  rw [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast] at z
  exact z.trans (div_le_div_of_nonneg_right rate (by positivity))

end
end NoFourCircle.ThirdLayer.SquareReference
