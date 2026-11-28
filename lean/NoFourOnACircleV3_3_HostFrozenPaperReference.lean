import NoFourOnACircleV3_3_HostFrozenTableIntegral
import NoFourOnACircleV3_3_HostOneRootInventory

/-! # Exact original independent reference for the common line, with one or two roots -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem two_frozen_expectation {c n host p q U V} (E : HostPopulation.Construction c n host) (i : Index (R n)) (bu : i∈U) (bv : i∈V)
    (root : Slots p q U V) (slot : root=firstSlot p q U V ⟨i,bu⟩)
    (v : Option (carrier n host p q U root.val)×Option (carrier n host p q U root.val)) (base : Site)
    (ne : p≠q) (on : aligned (direction (R n) i) p q=true) (alignBase : aligned (direction (R n) i) p base=true)
    (pg : p∈(HostTransfer.modelData E).sites) (qg : q∈(HostTransfer.modelData E).sites) (T : List (Selector (R n)))
    (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)++
      oneSelectors q (direction (R n) i) (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈V)
    (members : ∀s∈T,(s.root=p ∧s.i∈U) ∨(s.root=q ∧s.i∈V)) :
    let b:=direction (R n) i;let m:=(HostTransfer.modelData E).model;let Y:=siteRecord v
    (2*m.G p)⁻¹*(2*m.G q)⁻¹*(∑F : Table n host p q U V,tableLaw E F*frozenTablePay E root v true b T F)=
      m.recordDensity b base Y/(n:ℚ)^recordSize Y*
        retainedReference m p (.fixed b Y) b*retainedReference m q (.fixed b Y) b*positiveProduct E T :=by
  intro b m Y
  obtain ⟨nd,_,ord⟩:=frozen_original p q ne i on T sub
  obtain ⟨orient,cover⟩:=frozen_selected_geometry p q ne i on U V T members ord
  have rootDir : direction (R n) root.val.1=b:=by rw [slot];rfl
  rw [frozen_table_integral E root v true b rootDir T pg qg nd ord orient cover,
      frozen_core_pair E i bu bv root slot v ne on,←norm_kept_product E p (.fixed b Y) b U left,
      ←norm_kept_product E q (.fixed b Y) b V right]
  rw [same_density_line E _ p base alignBase]
  dsimp only [m,b,Y];ring

theorem one_frozen_expectation {c n host p U} (E : HostPopulation.Construction c n host) (i : Index (R n)) (bu : i∈U)
    (root : Slots p p U ∅) (slot : root=firstSlot p p U ∅ ⟨i,bu⟩)
    (v : Option (carrier n host p p U root.val)×Option (carrier n host p p U root.val)) (base : Site)
    (on : aligned (direction (R n) i) p base=true) (pg : p∈(HostTransfer.modelData E).sites) (T : List (Selector (R n)))
    (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U) (inU : ∀s∈T,s.i∈U) :
    let b:=direction (R n) i;let m:=(HostTransfer.modelData E).model;let Y:=siteRecord v
    (2*m.G p)⁻¹*(∑F : Table n host p p U ∅,tableLaw E F*frozenTablePay E root v false b T F)=
      m.recordDensity b base Y/(n:ℚ)^recordSize Y*retainedReference m p (.fixed b Y) b*positiveProduct E T :=by
  intro b m Y
  obtain ⟨nd,mem⟩:=single_original p b T sub
  have orient (s) (hs:s∈T) : pivot p p U (key s.root s.i)=s.root:=by rw [(mem s hs).1];simp [pivot]
  have cover (s) (hs:s∈T) : key s.root s.i∈merged p p U ∅:=by rw [(mem s hs).1];exact (firstSlot p p U ∅ ⟨_,inU s hs⟩).prop
  subst root
  rw [frozen_table_integral E _ v false b rfl T pg pg nd (fun s hs=>(mem s hs).2) orient cover,single_slot_product]
  let density:=m.recordDensity b p Y/(n:ℚ)^recordSize Y
  have own : keepForced b b=true:=by simp [keepForced]
  have dinj : Function.Injective (direction (R n)):=List.nodup_iff_injective_get.mp (Finset.nodup_toList _)
  have multi (j : U) : frozenCore E (firstSlot p p U ∅ ⟨i,bu⟩) v false b (firstSlot p p U ∅ j)=
      (if j.val=i then density else 1)*keptAt E p (.fixed b Y) b j.val :=by
    by_cases eq:j.val=i
    · obtain rfl : j=⟨i,bu⟩:=Subtype.ext eq
      simp [frozenCore,first_pivot,keptAt,policyFactor,density,Y,m,b,keepForced];exact Or.inl rfl
    · have diff : firstSlot p p U ∅ j≠firstSlot p p U ∅ ⟨i,bu⟩:=fun g=>eq (congrArg (fun k : Slots p p U ∅=>k.val.1) g)
      have d : direction (R n) j.val≠b:=fun g=>eq (dinj g)
      simp only [frozenCore,if_neg diff,first_pivot,keptAt,policyFactor,if_neg d,if_neg eq,one_mul];rfl
  simp_rw [multi];rw [Finset.prod_mul_distrib,Finset.prod_coe_sort U (fun j=>if j=i then density else 1),
    Finset.prod_ite_eq_of_mem' U i (fun _=>density) bu,Finset.prod_coe_sort U (keptAt E p (.fixed b Y) b),
    ←norm_kept_product E p (.fixed b Y) b U left]
  dsimp only [density];rw [same_density_line E _ p base on];ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
