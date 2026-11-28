import NoFourOnACircleV3_3_HostOneRootInventory
import NoFourOnACircleV3_3_HostFrozenReferenceSlot

/-! # The one-root free experiment and the two colour branches of an old partner -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

def roleTablePay {c n host} (E : HostPopulation.Construction c n host) (p : Site) (U : Finset (Index (R n)))
    (roles : (k : Slots p p U ∅)→TrialRole (carrier n host p p U k.val)) (F : Table n host p p U ∅) :=
  ∏k : Slots p p U ∅,trialPay (n:=n) (HostTransfer.modelData E).model (direction (R n) k.val.1) (pivot p p U k.val) (roles k) (F k)

theorem single_free_reference {c n host} (E : HostPopulation.Construction c n host) (p : Site) (pg : p∈(HostTransfer.modelData E).sites) (U : Finset (Index (R n)))
    (b : Direction) (T : List (Selector (R n))) (includeKept : ∀i∈indexes (R n) (keepForced b),i∈U)
    (sub : T.Sublist (oneSelectors p b (List.finRange (inventory (R n)).length))) (included : ∀s∈T,s.i∈U) :
    let ρ k:=unpinnedRole (β:=carrier n host p p U (k:Slots p p U ∅).val) k.val b T
    (2*(HostTransfer.modelData E).model.G p)⁻¹*(∑F : Table n host p p U ∅,tableLaw E F*roleTablePay E p U ρ F)=
      retainedReference (HostTransfer.modelData E).model p .free b*positiveProduct E T :=by
  intro ρ
  rw [show (∑F : Table n host p p U ∅,tableLaw E F*roleTablePay E p U ρ F)=_ from plan_expectation E p p pg pg U ∅ ρ (fun k=>unpinned_allowed ..),
    single_slot_product]
  obtain ⟨nd,mem⟩:=single_original p b T sub
  have one (i : U) : trialMean E (direction (R n) (firstSlot p p U ∅ i).val.1) (pivot p p U (firstSlot p p U ∅ i).val) (ρ (firstSlot p p U ∅ i))=
      keptAt E p .free b i.val*selectedMass E p b T i.val :=by
    cases k:keepForced b (direction (R n) i.val) <;> simp [ρ,firstSlot,key,unpinnedRole,k,trialMean,pivot,keptAt,policyFactor,selectedMass]
  simp_rw [one];rw [Finset.prod_mul_distrib,←mul_assoc,Finset.prod_coe_sort U (keptAt E p .free b),norm_kept_product E p .free b U includeKept,
    single_selection E p U b T nd (fun s hs=>(mem s hs).2) (fun s hs=>⟨(mem s hs).1,included s hs⟩)]

def singleOldRole {r n host} (p : Site) (U : Finset (Index r)) (base : Slots p p U ∅) (z : carrier n host p p U base.val)
    (tag : Bool) (b : Direction) (T : List (Selector r)) (k : Slots p p U ∅) : TrialRole (carrier n host p p U k.val) :=
  if h:k=base then h.symm ▸TrialRole.forced tag z else unpinnedRole k.val b T

theorem old_role_allowed {r n host} (p : Site) (U : Finset (Index r)) (base : Slots p p U ∅) (z : carrier n host p p U base.val)
    (tag : Bool) (b : Direction) (T : List (Selector r)) (k : Slots p p U ∅) :
    (singleOldRole p U base z tag b T k).allowed (direction r k.val.1) :=by
  by_cases eq:k=base
  · subst k;simp [singleOldRole,TrialRole.allowed]
  · rw [singleOldRole,dif_neg eq];exact unpinned_allowed ..

theorem single_old_branch {c n host} (E : HostPopulation.Construction c n host) (p : Site) (pg : p∈(HostTransfer.modelData E).sites) (U : Finset (Index (R n)))
    (i : Index (R n)) (hi : i∈U) (z : carrier n host p p U (firstSlot p p U ∅ ⟨i,hi⟩).val)
    (tag : Bool) (T : List (Selector (R n))) (all : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U)
    (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length))) (inU : ∀s∈T,s.i∈U) :
    let b:=direction (R n) i;let k:=firstSlot p p U ∅ ⟨i,hi⟩;let role:=singleOldRole p U k z tag b T
    (2*(HostTransfer.modelData E).model.G p)⁻¹*(∑F : Table n host p p U ∅,tableLaw E F*roleTablePay E p U role F)=
      ((if tag then E.β else E.α)/(n:ℚ))*retainedReference (HostTransfer.modelData E).model p (.partner b tag (loc z.val)) b*positiveProduct E T :=by
  intro b k role
  rw [show (∑F : Table n host p p U ∅,tableLaw E F*roleTablePay E p U role F)=_ from plan_expectation E p p pg pg U ∅ role (fun s=>old_role_allowed ..),
    single_slot_product]
  have one (j : U) : trialMean E (direction (R n) (firstSlot p p U ∅ j).val.1) (pivot p p U (firstSlot p p U ∅ j).val) (role (firstSlot p p U ∅ j))=
      scalarRole E p i (loc z.val) tag b T j.val :=by
    by_cases same:j.val=i
    · obtain rfl : j=⟨i,hi⟩:=Subtype.ext same;simp [role,k,singleOldRole,trialMean,scalarRole,pivot];exact Or.inl rfl
    · have other : firstSlot p p U ∅ j≠k:=fun eq=>same (congrArg (fun v : Slots p p U ∅=>v.val.1) eq)
      simp only [role,singleOldRole,dif_neg other]
      cases ord:keepForced b (direction (R n) j.val) <;> simp [unpinnedRole,firstSlot,key,ord,scalarRole,same,trialMean,pivot]
  simp_rw [one];rw [normalized_root_mean E p i (loc z.val) tag T U all]
  obtain ⟨nd,mem⟩:=single_original p b T sub
  rw [single_selection E p U b T nd (fun s hs=>(mem s hs).2) (fun s hs=>⟨(mem s hs).1,inU s hs⟩)]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
