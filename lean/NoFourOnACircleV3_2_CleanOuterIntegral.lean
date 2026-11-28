import NoFourOnACircleV3_2_CleanGatedComparison
import NoFourOnACircleV3_2_PositiveLeafBudget

/-! # Full clean-table comparison integrated over all free positive labels -/
namespace NoFourCircle.FrozenLine.Local
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale RegularDensity
open ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer SquareReference SecondGraph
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

theorem normalized_clean {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (law : PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (hh : (100:ℝ)≤E.H)
    (r : ι→Demand n) (hd : ∀i,(r i).d∈dirs (R n)) (clean : CleanDemands r)
    (A : Finset Axis) (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ)
    (axes : ∀a∈A,a=commonAxis (slot a) (off a)) (q : ℕ) (bound : A.card≤q)
    (dim : 2*Fintype.card ι+2*q≤R n)
    (initial : freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) A.toList) :
    let normal:=fun a=>point (direction (R n) (slot a))
    ((|recordVacancy E r A-(∏i,independent (r i) E.α E.β E.H)*refVacancies E normal A|:ℚ):ℝ) ≤
      cleanFactor n E.H (Fintype.card ι) (SecondGeometry.directions (R n)).card q/(n:ℝ)^prescribed r:=by
  intro normal
  let m:=Fintype.card ι;let s:=prescribed r;let d:=(SecondGeometry.directions (R n)).card
  have core:=clean_gated_comparison E law ai bi small hh r hd clean A slot off axes (by omega) initial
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
end NoFourCircle.FrozenLine.Local

namespace NoFourCircle.ThirdLayer.MergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine FrozenLine.Local
open ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer SquareReference SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Summing the entire clean discrepancy over the actual merged positive
record tables preserves exactly the normalization of the compulsory labels
of P. The coefficients and the queried axes may depend on the whole table. -/
theorem integrated_clean_comparison {c n p q U V} (E : Construction c n) (law : PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (hh : (100:ℝ)≤E.H)
    (P : @Table (R n) n p q U V) (B : Finset (Table n p q U V)) (extends' : ∀F∈B,extendsRecord P F)
    (clean : ∀F∈B,CleanDemands (demands n p q U V F)) (A : Table n p q U V→Finset Axis)
    (slot : Table n p q U V→Axis→SecondGraph.Dir (R n)) (off : Table n p q U V→Axis→ℤ)
    (axes : ∀F∈B,∀a∈A F,a=commonAxis (slot F a) (off F a))
    (Q : ℕ) (count : ∀F∈B,(A F).card≤Q) (rank : 2*Fintype.card (Slots p q U V)+2*Q≤R n)
    (initial : ∀F∈B,let r:=demands n p q U V F;freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) (A F).toList)
    (w : Table n p q U V→ℝ) (K : ℝ) (kp : 0≤K) (width : ∀F∈B,|w F|≤K) :
    let r:=demands n p q U V;let m:=Fintype.card (Slots p q U V)
    |∑F∈B,w F*((recordVacancy E (r F) (A F)-(∏i,independent (r F i) E.α E.β E.H)*modelVacancies E (A F):ℚ):ℝ)| ≤
      (K*cleanFactor n E.H m (SecondGeometry.directions (R n)).card Q)*4^m/(n:ℝ)^prescribed (r P):=by
  intro r m
  let C:=cleanFactor n E.H m (SecondGeometry.directions (R n)).card Q
  have c0 : 0≤C:=by
    have h:=extra_pos E.width m (2*m) (SecondGeometry.directions (R n)).card Q
    unfold C cleanFactor envelope;positivity
  apply weighted_table_cost E.positive P B extends' _ (K*C) (mul_nonneg kp c0)
  intro F hF
  have v:=normalized_clean E law ai bi small hh (r F) (demands_heavy n p q U V F) (clean F hF) (A F) (slot F) (off F) (axes F hF) Q (count F hF) rank (initial F hF)
  dsimp only at v
  rw [gates_are_table E (A F) (slot F) (off F) (axes F hF)] at v
  change ((|recordVacancy E (r F) (A F)-(∏i,independent (r F i) E.α E.β E.H)*modelVacancies E (A F)|:ℚ):ℝ)≤C/(n:ℝ)^prescribed (r F) at v
  rw [abs_mul,←Rat.cast_abs]
  exact (mul_le_mul (width F hF) v (by positivity) kp).trans_eq (mul_div_assoc ..).symm

end
end NoFourCircle.ThirdLayer.MergedRootLines
