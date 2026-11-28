import NoFourOnACircleV3_2_FrozenReferenceCut
import NoFourOnACircleV3_2_AxisDiscrepancy
/-! # Frozen-line second moments reduced to two finite deterministic sums -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer BandwidthImplementation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def frozenPinned {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) (k : ℕ) (next : Bool) : ℝ :=
  let m:=model E
  let A:=(grid n).filter (fun y=>aligned b x y=true)
  let L:=PopulationTransfer.leading n E.α E.β E.H
  (∑p∈A,∑q∈A,(predicted (frozenCut next m n b x F k p q) L:ℝ))/(n:ℝ)^2

def frozenIndependent {c n} (E : Construction c n) (b : Direction) (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site) (k : ℕ) (next : Bool) : ℝ :=
  (frozenFunctional E b x F (fun y=>if next then Bonferroni.elementary y k else Bonferroni.alternate y k):ℚ)

theorem frozen_ref_error {c n} (E : Construction c n) (hh : (100:ℝ)≤E.H) (k : ℕ) :
    2*(((E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial):ℚ):ℝ))≤
    20000*(realWidth c n)^(2000:ℝ)*256^k/(k.factorial:ℝ) := by
  have hhq : (100:ℚ)≤E.H := by exact_mod_cast hh
  have rc : 0≤referenceCap E.H := by unfold referenceCap; positivity [E.width]
  have cap : referenceCap E.H≤E.H^528:=(by linarith only [rc] : referenceCap E.H≤2*referenceCap E.H).trans
    (referenceCap_power (by linarith only [hhq]))
  have h0 : 0≤E.H:=by linarith only [hhq]
  have hin : 1≤E.H:=by linarith only [hhq]
  have cmp : E.H*(referenceCap E.H)^2≤E.H^2000:=by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rc cap 2) h0).trans
    rw [←pow_mul,←pow_succ']
    exact pow_le_pow_right₀ hin (by decide)
  have cast : (((E.H*(referenceCap E.H)^2:ℚ):ℝ))≤(realWidth c n)^2000 :=
    (show ((E.H*referenceCap E.H^2:ℚ):ℝ)≤(E.H:ℝ)^2000 by exact_mod_cast cmp).trans
      (pow_le_pow_left₀ (by exact_mod_cast h0) E.bandwidth.2 2000)
  have base : 0≤((E.H*referenceCap E.H^2:ℚ):ℝ):=by exact_mod_cast mul_nonneg h0 (sq_nonneg _)
  have all:=mul_le_mul (by norm_num : (2:ℝ)≤20000) cast base (by norm_num)
  rw [show (2000:ℝ)=(2000:ℕ) by norm_num,Real.rpow_natCast]
  have scale:=mul_le_mul_of_nonneg_right all (by positivity : 0≤(256:ℝ)^k/(k.factorial:ℝ))
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,mul_assoc,mul_div_assoc] using scale

theorem frozen_discrepancy_at {c n} (E : Construction c n) (law : PatternLaw E)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (k : ℕ) (rank : 68+3*k≤R n) (hh : (100:ℝ)≤E.H) (b : Direction) (hb : b∈(model E).dirs)
    (x : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site)
    (hF : supportedRecord ((grid n).filter (fun y=>aligned b x y=true)) F) :
    |(frozenMoment E b x F:ℝ)-(frozenPrediction E b x F:ℝ)|≤
      |frozenPinned E b x F k false-frozenIndependent E b x F k false|+
      |frozenPinned E b x F k true-frozenIndependent E b x F k true|+
      ((n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log ((realWidth c n+2)*((k:ℝ)+2)))+
        20000*(realWidth c n)^(2000:ℝ)*256^k/(k.factorial:ℝ))/(n:ℝ)^recordSize F := by
  let S:=(n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log ((realWidth c n+2)*((k:ℝ)+2)))
  let T:=20000*(realWidth c n)^(2000:ℝ)*256^k/(k.factorial:ℝ)
  let Z:=(n:ℝ)^recordSize F
  let B:=(((E.H*(referenceCap E.H)^2*((256:ℚ)^k/k.factorial):ℚ):ℝ))
  have gates a : |1-(model E).occupancy a|≤1:=by have t:=trial a;rw [abs_le];constructor <;> linarith only [t.1,t.2]
  have rate:=source_error E hh k
  push_cast at rate
  have obs:=frozen_source_reduction E law α β b hb x F hF k rank S rate
  change |(frozenMoment E b x F:ℝ)-frozenPinned E b x F k false|≤frozenPinned E b x F k true+S/Z at obs
  have formal : |(frozenPrediction E b x F:ℝ)-frozenIndependent E b x F k false|≤B/Z := by
    unfold frozenIndependent B Z;exact_mod_cast frozen_formal_cut E α β gates b hb x F k
  have rem : |frozenIndependent E b x F k true|≤B/Z := by
    unfold frozenIndependent B Z;exact_mod_cast frozen_formal_next E α β gates b hb x F k
  have total : S/Z+2*(B/Z)≤(S+T)/Z := by
    rw [←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl (frozen_ref_error E hh k)) (by dsimp only [Z];positivity)
  exact combine_discrepancy obs formal rem total

end
end NoFourCircle.ThirdLayer.SquareReference
