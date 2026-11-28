import NoFourOnACircleV3_2_OrdinaryTableProduct

/-! # Positions for the one-root law and the two-root law on a common frozen line -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem single_slot_product {α : Type*} [CommMonoid α] {r} (p : Site) (U : Finset (Index r))
    (f : Slots p p U ∅→α) : (∏k,f k)=∏i : U,f (firstSlot p p U ∅ i) :=by
  let W (k : Key r):=if h:k∈merged p p U ∅ then f ⟨k,h⟩ else 1
  have eq : (∏k,f k)=∏k∈merged p p U ∅,W k:=by
    rw [←Finset.prod_coe_sort (merged p p U ∅) W];apply Finset.prod_congr rfl;intro k _;simp [W,k.prop]
  rw [eq,merged_product]
  simp only [Finset.filter_empty,Finset.prod_empty,mul_one,←Finset.prod_coe_sort U]
  apply Finset.prod_congr rfl;intro i _;exact dif_pos (firstSlot p p U ∅ i).prop

theorem single_selection {c n} (E : Construction c n) (p : Site) (U : Finset (Index (R n))) (b : Direction)
    (T : List (Selector (R n))) (nd : (T.map ticket).Nodup) (ord : ∀s∈T,keepForced b (direction (R n) s.i)=false)
    (own : ∀s∈T,s.root=p ∧s.i∈U) :
    (∏i : U,selectedMass E p b T i.val)=positiveProduct E T :=by
  have raw:=raw_selected_product E p p U ∅ b T nd ord (fun s hs=>by obtain ⟨eq,_⟩:=own s hs;rw [eq];simp [pivot])
    (fun s hs=>by obtain ⟨eq,mem⟩:=own s hs;rw [eq];exact (firstSlot p p U ∅ ⟨_,mem⟩).prop)
  rw [single_slot_product] at raw
  simpa only [first_pivot] using raw

theorem single_original {r} (p : Site) (b : Direction) (T : List (Selector r))
    (sub : T.Sublist (oneSelectors p b (List.finRange (inventory r).length))) :
    (T.map ticket).Nodup ∧ (∀s∈T,s.root=p ∧keepForced b (direction r s.i)=false) :=by
  exact ⟨(selector_nodup p b _ (List.nodup_finRange _)).sublist (sub.map _),fun s hs=>by
    obtain ⟨v,_,ord⟩:=(member_selector ..).mp (sub.subset hs);exact ⟨v,ord⟩⟩

theorem frozen_original {r} (p q : Site) (pne : p≠q) (i : Index r) (along : aligned (direction r i) p q=true) (T : List (Selector r))
    (sub : T.Sublist (oneSelectors p (direction r i) (List.finRange (inventory r).length)++
      oneSelectors q (direction r i) (List.finRange (inventory r).length))) :
    (T.map ticket).Nodup ∧ (∀s∈T,s.root=p∨s.root=q) ∧ (∀s∈T,keepForced (direction r i) (direction r s.i)=false) :=by
  let b:=direction r i;let D:=List.finRange (inventory r).length
  have dis : ((oneSelectors p b D).map ticket).Disjoint ((oneSelectors q b D).map ticket) :=by
    intro z zp zq;obtain ⟨s,sp,rfl⟩:=List.mem_map.mp zp;obtain ⟨t,tq,same⟩:=List.mem_map.mp zq
    obtain ⟨xs,_,ord⟩:=(member_selector ..).mp sp
    obtain ⟨xt,_,_⟩:=(member_selector ..).mp tq
    have dir : t.i=s.i:=congrArg (fun k:Key r×Bool=>k.1.1) same
    have eq : intercept (direction r t.i) t.root=intercept (direction r s.i) s.root:=congrArg (fun k:Key r×Bool=>k.1.2) same
    rw [xt,xs,dir] at eq
    have own:=along_unique pne ((intercept_iff ..).mp eq.symm) along
    rw [own] at ord;simp [b,keepForced] at ord
  have base : (((oneSelectors p b D)++oneSelectors q b D).map ticket).Nodup:=by
    rw [List.map_append,List.nodup_append'];exact ⟨selector_nodup _ _ _ (List.nodup_finRange _),selector_nodup _ _ _ (List.nodup_finRange _),dis⟩
  have mem s (hs : s∈T):=List.mem_append.mp (sub.subset hs)
  exact ⟨base.sublist (sub.map _),fun s hs=>(mem s hs).elim (fun h=>Or.inl ((member_selector ..).mp h).1) (fun h=>Or.inr ((member_selector ..).mp h).1),
    fun s hs=>(mem s hs).elim (fun h=>((member_selector ..).mp h).2.2) (fun h=>((member_selector ..).mp h).2.2)⟩

end
end NoFourCircle.ThirdLayer.MergedRootLines
