import NoFourOnACircleV3_2_AxisTrialPlan
import NoFourOnACircleV3_2_SharedLineFamily

/-! # Independent expectations split along the geometric faces of a regular axis pair -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

def firstSlot {r} (p q : Site) (U V : Finset (Index r)) (i : U) : Slots p q U V :=
  ⟨key p i.val,Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.prop)⟩

def secondSlot {r} (p q : Site) (U V : Finset (Index r)) (i : V) : Slots p q U V :=
  ⟨key q i.val,Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.prop)⟩

theorem geometric_product {r e f} (reg : ¬Exceptional (inventory r).toFinset e f)
    (U V : Finset (Index r)) {B : Type*} [CommMonoid B] (w : Slots e.1 f.1 U V→B) :
    (∏k,w k)=(∏i : U,w (firstSlot e.1 f.1 U V i))*(∏j : V,w (secondSlot e.1 f.1 U V j)) := by
  let W (k : Key r):=if h:k∈merged e.1 f.1 U V then w ⟨k,h⟩ else 1
  have lo : (∏k,w k)=∏k∈merged e.1 f.1 U V,W k:=by
    rw [←Finset.prod_coe_sort (merged e.1 f.1 U V) W];apply Finset.prod_congr rfl;intro k _;simp [W,k.prop]
  rw [lo,axis_product reg U V W,←Finset.prod_coe_sort U,←Finset.prod_coe_sort V]
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl;intro k _;exact dif_pos (firstSlot e.1 f.1 U V k).prop
  · apply Finset.prod_congr rfl;intro k _;exact dif_pos (secondSlot e.1 f.1 U V k).prop

theorem first_pivot {r} (p q : Site) (U V : Finset (Index r)) (i : U) : pivot p q U (firstSlot p q U V i).val=p :=
  if_pos (Finset.mem_image_of_mem (key p) i.prop)

theorem second_pivot {r e f} (reg : ¬Exceptional (inventory r).toFinset e f) (U V : Finset (Index r)) (i : V) :
    pivot e.1 f.1 U (secondSlot e.1 f.1 U V i).val=f.1 :=
  if_neg (fun h=>Finset.disjoint_left.mp (axis_disjoint reg U V) h (Finset.mem_image_of_mem (key f.1) i.prop))

def planValue {c n p q U V e f} (E : Construction c n) (h : @Forced (R n) n p q U V e) (t : Forced n p q U V f)
    (b : Direction) (T : List (Selector (R n))) (x y : Bool) (k : Slots p q U V) :=
  trialMean E (direction (R n) k.val.1) (pivot p q U k.val) (pairPlan h t b T x y k)

def scalarRole {c n} (E : Construction c n) (root : Site) (own : Index (R n)) (partner : Site) (tag : Bool)
    (b : Direction) (T : List (Selector (R n))) (i : Index (R n)) :=
  let d:=direction (R n) i
  if i=own then ((if tag then E.β else E.α)/n)*(model E).partnerResponse d root tag partner
  else if keepForced b d then (model E).freeResponse d root
  else (if testLabel T (key root i) false then referenceSlot E ⟨root,d,false⟩ else 1)*
       (if testLabel T (key root i) true then referenceSlot E ⟨root,d,true⟩ else 1)

theorem root_plan_product {c n e f U V} (E : Construction c n)
    (h : @Forced (R n) n e.1 f.1 U V e) (t : Forced n e.1 f.1 U V f)
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (b : Direction) (T : List (Selector (R n))) (x y : Bool) :
    planMean E h t b T x y=(∏i : U,scalarRole E e.1 h.i e.2 x b T i.val)*(∏j : V,scalarRole E f.1 t.i f.2 y b T j.val) := by
  have sp:=geometric_product reg U V (planValue E h t b T x y)
  change (∏k,planValue E h t b T x y k)=_
  rw [sp]
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl;intro i _
    let k:=firstSlot e.1 f.1 U V i
    have left : k=h.slot ↔ i.val=h.i := ⟨fun eq=>congrArg (fun s : Slots e.1 f.1 U V=>s.val.1) eq,fun eq=>Subtype.ext (congrArg (key e.1) eq)⟩
    have right : k≠t.slot :=by
      intro eq
      have id:=congrArg (fun s : Slots e.1 f.1 U V=>s.val.1) eq
      have z:=congrArg (fun s : Slots e.1 f.1 U V=>s.val.2) eq
      change i.val=t.i at id
      change intercept (direction (R n) i.val) e.1=intercept (direction (R n) t.i) f.1 at z
      rw [←id] at z;exact regular_endpoints reg false false i.val ((intercept_iff ..).mp z)
    by_cases own:i.val=h.i
    · have hk:=left.mpr own
      change planValue E h t b T x y k=_
      have piv : pivot e.1 f.1 U h.slot.val=e.1:=hk ▸ first_pivot e.1 f.1 U V i
      rw [hk,planValue,(forced_roles h t (distinct_root_forcings h t reg) b T x y).1,scalarRole,if_pos own,trialMean]
      change _ * (model E).partnerResponse (direction (R n) h.i) (pivot e.1 f.1 U h.slot.val) x e.2=_
      rw [piv,own]
    · change trialMean E _ _ (pairPlan h t b T x y k)=_
      rw [pairPlan,dif_neg (fun a=>own (left.mp a)),dif_neg right,scalarRole,if_neg own]
      have piv:=first_pivot e.1 f.1 U V i
      change pivot e.1 f.1 U k.val=e.1 at piv
      cases z:keepForced b (direction (R n) i.val) <;> simp only [show k.val.1=i.val from rfl,z,Bool.false_eq_true,ite_false,ite_true,trialMean,piv];rfl
  · apply Finset.prod_congr rfl;intro i _
    let k:=secondSlot e.1 f.1 U V i
    have right : k=t.slot ↔ i.val=t.i := ⟨fun eq=>congrArg (fun s : Slots e.1 f.1 U V=>s.val.1) eq,fun eq=>Subtype.ext (congrArg (key f.1) eq)⟩
    have left : k≠h.slot :=by
      intro eq
      have id:=congrArg (fun s : Slots e.1 f.1 U V=>s.val.1) eq
      have z:=congrArg (fun s : Slots e.1 f.1 U V=>s.val.2) eq
      change i.val=h.i at id
      change intercept (direction (R n) i.val) f.1=intercept (direction (R n) h.i) e.1 at z
      rw [←id] at z;exact regular_endpoints reg false false i.val ((intercept_iff ..).mp z.symm)
    by_cases own:i.val=t.i
    · have hk:=right.mpr own
      change planValue E h t b T x y k=_
      have piv : pivot e.1 f.1 U t.slot.val=f.1:=hk ▸ second_pivot reg U V i
      rw [hk,planValue,(forced_roles h t (distinct_root_forcings h t reg) b T x y).2,scalarRole,if_pos own,trialMean]
      change _ * (model E).partnerResponse (direction (R n) t.i) (pivot e.1 f.1 U t.slot.val) y f.2=_
      rw [piv,own]
    · change trialMean E _ _ (pairPlan h t b T x y k)=_
      rw [pairPlan,dif_neg left,dif_neg (fun a=>own (right.mp a)),scalarRole,if_neg own]
      have piv:=second_pivot reg U V i
      change pivot e.1 f.1 U k.val=f.1 at piv
      cases z:keepForced b (direction (R n) i.val) <;> simp only [show k.val.1=i.val from rfl,z,Bool.false_eq_true,ite_false,ite_true,trialMean,piv];rfl

end
end NoFourCircle.ThirdLayer.MergedRootLines
