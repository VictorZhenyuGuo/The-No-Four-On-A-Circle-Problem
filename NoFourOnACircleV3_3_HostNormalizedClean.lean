import NoFourOnACircleV3_3_HostCleanModelComparison


/-! # Full clean-table comparison integrated over all free positive labels -/
namespace NoFourCircle.HostFrozenLine.Local
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostRegularDensity
open ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer HostProbe SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 350000

def extraCost (H : ℚ) (m s d q : ℕ):ℚ:=
  ((m+familyCount m s d:ℕ):ℚ)*(actualRate H m s+referenceRate H m)+(m:ℚ)^2*q*(4*H)^m

def cleanFactor (n : ℕ) (H : ℚ) (m d q : ℕ):ℝ:=
  3*2^q*envelope n H (2*m+2*q)*4^m+(extraCost H m (2*m) d q:ℝ)/n

private theorem extra_pos {H : ℚ} (h : 2<H) (m s d q : ℕ) : 0≤extraCost H m s d q:=by
  unfold extraCost actualRate referenceRate W;positivity

private theorem extra_mono {H : ℚ} (h : 2<H) (m d : ℕ) {s t a q : ℕ} (st : s≤t) (aq : a≤q) :
    extraCost H m s d a≤extraCost H m t d q:=by
  have h0 : 0≤H:=by linarith
  have one : (1:ℚ)≤2*W H:=by
    have y:=one_le_pow₀ (show 1≤1+H by linarith) (n:=4)
    unfold W;linarith
  have bound : familyCount m s d≤familyCount m t d:=by unfold familyCount;gcongr
  have scaled : actualRate H m s≤actualRate H m t:=by unfold actualRate;gcongr;exact one
  have pos : 0≤actualRate H m s+referenceRate H m:=by unfold actualRate referenceRate W;positivity
  unfold extraCost
  exact add_le_add (mul_le_mul (Nat.cast_le.mpr (Nat.add_le_add_left bound _)) (add_le_add_left scaled _) pos (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr aq) (sq_nonneg _)) (by positivity))

theorem normalized_clean {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (hh : (100:ℝ)≤E.H)
    (r : ι→Demand n host) (hd : ∀i,(r i).d∈dirs (R n)) (clean : CleanDemands r)
    (A : Finset Axis) (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ)
    (axes : ∀a∈A,a=commonAxis (slot a) (off a)) (q : ℕ) (bound : A.card≤q)
    (trial : ∀a,(HostTransfer.modelData E).occupancy a≤1)
    (dim : 2*Fintype.card ι+2*q≤R n)
    (initial : freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) A.toList) :
    ((|recordVacancy E r A-(∏i,independent (r i) E.α E.β E.H)*modelVacancies E A|:ℚ):ℝ) ≤
      cleanFactor n E.H (Fintype.card ι) (SecondGeometry.directions (R n)).card q/(n:ℝ)^prescribed r:=by
  let m:=Fintype.card ι;let s:=prescribed r;let d:=(SecondGeometry.directions (R n)).card
  have core:=clean_model_comparison E law ai bi small hh r hd clean A slot off axes trial (by omega) initial
  have h0 : (0:ℝ)≤E.H:=by linarith
  have ar:=all_orders r (prescribedEntry r)
  have size : arity r (prescribedEntry r)=s:=dimension r _
  have upper:=extra_mono E.width m d (show s≤2*m by omega) bound
  let e k:=3*(2:ℝ)^k*envelope n E.H (2*m+2*k)
  have rem : e A.card≤e q:=by
    have p:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) bound
    exact mul_le_mul (mul_le_mul_of_nonneg_left p (by norm_num)) (envelope_mono n (by exact_mod_cast E.width) (by omega))
      (by unfold envelope;positivity) (by positivity)
  change _ ≤ e A.card*((4:ℝ)^m/(n:ℝ)^s)+((extraCost E.H m s d A.card/(n:ℚ)^(s+1):ℚ):ℝ) at core
  apply core.trans
  rw [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]
  have pre:=mul_le_mul_of_nonneg_right rem (show (0:ℝ)≤4^m/(n:ℝ)^s by positivity)
  have ex:=div_le_div_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr upper) (show (0:ℝ)≤(n:ℝ)^(s+1) by positivity)
  apply (add_le_add pre ex).trans_eq
  unfold cleanFactor
  change (e q)*((4:ℝ)^m/(n:ℝ)^s)+(extraCost E.H m (2*m) d q:ℝ)/(n:ℝ)^(s+1)=
    ((e q)*4^m+(extraCost E.H m (2*m) d q:ℝ)/(n:ℝ))/(n:ℝ)^s
  rw [pow_succ];ring

end
end NoFourCircle.HostFrozenLine.Local
