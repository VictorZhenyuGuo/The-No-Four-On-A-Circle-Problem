import NoFourOnACircleV3_3_HostFourColourTable
import NoFourOnACircleV3_3_HostOuterRootWeight
import NoFourOnACircleV3_2_SquareReferenceWeights

/-! # The independent sum over bad complete tables has the original coefficient cap -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

theorem hits_contractive {r n host p q U V} (m : Model) (F : @Table r n host p q U V)
    (trial : ∀a,0≤m.occupancy a ∧ m.occupancy a≤1) (T : List (Selector r)) :
    |(T.map (hitValue m F)).prod|≤1:=by
  have each (s : Selector r) : |hitValue m F s|≤1:=by
    unfold hitValue;have len:=selected_length F s
    cases h:selectedAxes F s with
    | nil=>simp
    | cons a v=>
      rw [h,List.length_cons] at len;obtain rfl : v=[]:=List.length_eq_zero_iff.mp (by omega)
      simpa [abs_of_nonneg (trial a).1] using (trial a).2
  induction T with
  | nil=>simp
  | cons s T ih=>
    rw [List.map_cons,List.prod_cons,abs_mul]
    simpa using mul_le_mul (each s) ih (abs_nonneg _) zero_le_one

theorem captioned_plan_bound {c n host} {e f : Chord} {U V : Finset (Index (R n))} (E : HostPopulation.Construction c n host) (w : HostThird.LoadWindow (HostTransfer.modelData E))
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1) (trial : ∀a,0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1)
    (h : @Forced (R n) n host e.1 f.1 U V e) (t : @Forced (R n) n host e.1 f.1 U V f)
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (common : t.i=h.i)
    (x y : Bool) (F : @Table (R n) n host e.1 f.1 U V) (T : List (Selector (R n))) (a : Axis)
    (sub : T.Sublist (allSelectors (R n) e f (direction (R n) h.i)))
    (left : ∀i∈indexes (R n) (keepForced (direction (R n) h.i)),i∈U)
    (right : ∀i∈indexes (R n) (keepForced (direction (R n) h.i)),i∈V)
    (members : ∀s∈T,(s.root=e.1 ∧ s.i∈U) ∨ (s.root=f.1 ∧s.i∈V)) :
    let m:=(HostTransfer.modelData E).model; let b:=direction (R n) h.i
    |(1-m.occupancy a)*rootNorm m e f*planPay E h t b T x y F|≤outerRootCap E.H :=by
  intro m b;let D:=indexes (R n) (keepForced b)
  have pos : 1≤9*E.H:=by linarith only [E.width]
  have gate (a : Axis) : |1-m.occupancy a|≤1:=by rw [abs_le];have v:=trial a;change _ ∧ _ at v;dsimp only [m];constructor <;> linarith only [v.1,v.2]
  have cap (z : Site) (term : Index (R n)→Option Bool) (L : List (Index (R n))) :
      |policyProduct m F z L term|≤(9*E.H)^L.length:=by
    induction L with
    | nil=>simp [policyProduct,Nibble.product]
    | cons i L ih=>
      change |m.response _ _ _ true _*policyProduct m F z L term|≤_
      rw [abs_mul,List.length_cons,pow_succ']
      exact mul_le_mul ((reference_trial_contract _ gate ..).trans (HostThird.response_cap (HostTransfer.modelData E) w ..).2) ih (abs_nonneg _) (zero_le_one.trans pos)
  have kept (z : Site) (term) : |policyProduct m F z D term|≤(9*E.H)^5:=(cap z term D).trans (pow_le_pow_right₀ pos (kept_index_count _ _))
  have den : |rootNorm m e f|≤((2:ℚ)^512)^2:=by
    unfold rootNorm;rw [abs_mul,sq]
    exact mul_le_mul (HostThird.model_denominator (HostTransfer.modelData E) E.window E.positive α β e.1 ((HostThird.mem_sites _ _).mpr ⟨PopulationTransfer.grid_point h.point₁,h.host₁⟩)) (HostThird.model_denominator (HostTransfer.modelData E) E.window E.positive α β f.1 ((HostThird.mem_sites _ _).mpr ⟨PopulationTransfer.grid_point t.point₁,t.host₁⟩)) (abs_nonneg _) (by positivity)
  by_cases hit:tagged h.partner F x ∧ tagged t.partner F y
  · rw [pinned_plan E h t F x y T reg common hit.1 hit.2 sub left right members]
    simp only [abs_mul]
    have le:=mul_le_mul (mul_le_mul (gate a) den (abs_nonneg _) zero_le_one)
      (mul_le_mul (mul_le_mul (kept e.1 (compulsory h.i x)) (kept f.1 (compulsory t.i y)) (abs_nonneg _) (by positivity)) (hits_contractive m F trial T) (abs_nonneg _) (by positivity))
      (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (by positivity)
    simpa only [one_mul,mul_one,outerRootCap,←pow_add] using le
  · rw [plan_zero E h t reg b T x y F hit];simp only [mul_zero,abs_zero];unfold outerRootCap;positivity

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
