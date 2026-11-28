import NoFourOnACircleV3_3_HostFrozenReferenceSlot
import NoFourOnACircleV3_3_HostOrdinaryTableProduct
import NoFourOnACircleV3_2_SharedSlotProduct

/-! # The independent merged frozen-record integral and all ordinary tests -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable
export MergedRootLines (paired_line_product right_pivot_off)

def frozenCore {c n host p q U V} (E : HostPopulation.Construction c n host) (root : Slots p q U V)
    (v : Option (carrier n host p q U root.val)×Option (carrier n host p q U root.val)) (dual : Bool)
    (b : Direction) (k : Slots p q U V) :=
  let d:=direction (R n) k.val.1;let x:=pivot p q U k.val;let m:=(HostTransfer.modelData E).model
  if k=root then m.recordDensity d x (siteRecord v)/(n:ℚ)^recordSize (siteRecord v)*
    (m.response b p (siteRecord v) true none*(if dual then m.response b q (siteRecord v) true none else 1))
  else if keepForced b d then m.freeResponse d x else 1

def frozenTablePay {c n host p q U V} (E : HostPopulation.Construction c n host) (root : Slots p q U V)
    (v : Option (carrier n host p q U root.val)×Option (carrier n host p q U root.val)) (dual : Bool)
    (b : Direction) (T : List (Selector (R n))) (F : Table n host p q U V) :=
  ∏k : Slots p q U V,commonWeight (V:=V) E root v dual b T k (F k)

theorem frozen_table_integral {c n host p q U V} (E : HostPopulation.Construction c n host) (root : Slots p q U V)
    (v : Option (carrier n host p q U root.val)×Option (carrier n host p q U root.val)) (dual : Bool)
    (b : Direction) (own : direction (R n) root.val.1=b) (T : List (Selector (R n))) (pg : p∈(HostTransfer.modelData E).sites) (qg : q∈(HostTransfer.modelData E).sites)
    (nd : (T.map ticket).Nodup) (ord : ∀s∈T,keepForced b (direction (R n) s.i)=false)
    (orientation : ∀s∈T,pivot p q U (key s.root s.i)=s.root) (covered : ∀s∈T,key s.root s.i∈merged p q U V) :
    (∑F : Table n host p q U V,tableLaw E F*frozenTablePay (U:=U) (V:=V) E root v dual b T F)=
      (∏k : Slots p q U V,frozenCore E root v dual b k)*positiveProduct E T :=by
  let g (k : Slots p q U V) (w : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)):=
    independent (atLine (direction (R n) k.val.1) (pivot p q U k.val) w.1 w.2) E.α E.β E.H*commonWeight (V:=V) E root v dual b T k w
  have mass (k) : (∑w,g k w)=frozenCore E root v dual b k*selectedMass E (pivot p q U k.val) b T k.val.1 :=by
    rw [show (∑w,g k w)=_ from common_weight_sum E root v dual b T pg qg k]
    by_cases eq:k=root
    · subst k;have yes : keepForced b (direction (R n) root.val.1)=true:=by simp [own,keepForced]
      simp [frozenCore,selectedMass,yes]
    · cases kp:keepForced b (direction (R n) k.val.1) with
      | true=>simp [frozenCore,eq,unpinnedRole,kp,trialMean,selectedMass]
      | false=>simp [frozenCore,eq,unpinnedRole,kp,trialMean,selectedMass,canonical_key p q U V k.val k.prop]
  unfold tableLaw frozenTablePay
  simp only [←Finset.prod_mul_distrib]
  change (∑F : Table n host p q U V,∏k,g k (F k))=_
  rw [←Fintype.prod_sum];simp_rw [mass];rw [Finset.prod_mul_distrib,raw_selected_product E p q U V b T nd ord orientation covered]

theorem frozen_core_pair {c n host p q U V} (E : HostPopulation.Construction c n host) (b : Index (R n)) (bu : b∈U) (bv : b∈V)
    (root : Slots p q U V) (slot : root=firstSlot p q U V ⟨b,bu⟩)
    (v : Option (carrier n host p q U root.val)×Option (carrier n host p q U root.val))
    (ne : p≠q) (on : aligned (direction (R n) b) p q=true) :
    let d:=direction (R n) b;let Y:=siteRecord v;let m:=(HostTransfer.modelData E).model
    (∏k : Slots p q U V,frozenCore E root v true d k)=
      m.recordDensity d p Y/(n:ℚ)^recordSize Y*
        ((∏i∈U,keptAt E p (.fixed d Y) d i)*(∏j∈V,keptAt E q (.fixed d Y) d j)) :=by
  intro d Y m
  subst root
  have own : keepForced d d=true:=by simp [keepForced]
  have dirInj : Function.Injective (direction (R n)):=List.nodup_iff_injective_get.mp (Finset.nodup_toList _)
  apply paired_line_product p q ne b on U V bu bv
  · simp only [frozenCore,first_pivot,ite_true,keptAt,policyFactor]
    change _=_*((if keepForced d d then (if d=d then _ else _) else _)*(if keepForced d d then (if d=d then _ else _) else _))
    simp [own];rfl
  · intro i off
    have diff : firstSlot p q U V i≠firstSlot p q U V ⟨b,bu⟩:=fun eq=>off (congrArg (fun k : Slots p q U V=>k.val.1) eq)
    have hd : direction (R n) i.val≠d:=fun eq=>off (dirInj eq)
    simp only [frozenCore,if_neg diff,first_pivot,keptAt,policyFactor]
    change (if keepForced d (direction (R n) i.val) then _ else _)=_
    rw [if_neg hd];rfl
  · intro j off
    have diff : secondSlot p q U V j≠firstSlot p q U V ⟨b,bu⟩:=fun eq=>off (congrArg (fun k : Slots p q U V=>k.val.1) eq)
    have hd : direction (R n) j.val≠d:=fun eq=>off (dirInj eq)
    simp only [frozenCore,if_neg diff,right_pivot_off p q ne b on U V j off,keptAt,policyFactor]
    change (if keepForced d (direction (R n) j.val) then _ else _)=_
    rw [if_neg hd];rfl

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
