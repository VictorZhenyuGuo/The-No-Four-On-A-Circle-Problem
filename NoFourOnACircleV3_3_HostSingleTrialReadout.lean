import NoFourOnACircleV3_3_HostFrozenTrialReadout
import NoFourOnACircleV3_3_HostSingleReferenceTables

/-! # Raw independent one-root payoffs, including the cost of each obligatory colour -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem in_root_table {r n host p U} (F : @Table r n host p p U ∅) (i : U) : readLine F p i.val=siteRecord (F (firstSlot p p U ∅ i)):=
  dif_pos (firstSlot p p U ∅ i).prop

theorem raw_single_frozen {c n host p U} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p p U ∅) (i : Index (R n)) (bu : i∈U)
    (k : Slots p p U ∅) (slot : k=firstSlot p p U ∅ ⟨i,bu⟩) (v : Option (carrier n host p p U k.val)×Option (carrier n host p p U k.val))
    (T : List (Selector (R n))) (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U) (included : ∀s∈T,s.i∈U) :
    let b:=direction (R n) i;let D:=indexes (R n) (keepForced b);let m:=(HostTransfer.modelData E).model
    frozenTablePay E k v false b T F=if F k=v then policyProduct m F p D (fun _=>none)*(T.map (hitValue m F)).prod else 0 :=by
  intro b D m
  obtain ⟨nd,mem⟩:=single_original p b T sub
  have orient (s) (hs:s∈T) : pivot p p U (key s.root s.i)=s.root:=by rw [(mem s hs).1];simp [pivot]
  have cover (s) (hs:s∈T) : key s.root s.i∈merged p p U ∅:=by rw [(mem s hs).1];exact (firstSlot p p U ∅ ⟨_,included s hs⟩).prop
  rw [raw_frozen_factor E F k v false b (by rw [slot];rfl) T nd (fun s hs=>(mem s hs).2) orient cover,
    single_slot_product,←collect_reads m F p b U left,←Finset.prod_coe_sort U (keptRead m F p b)]
  have one (j : U) : frozenLocal m F k false b (firstSlot p p U ∅ j)=keptRead m F p b j.val :=by
    by_cases eq:j.val=i
    · obtain rfl : j=⟨i,bu⟩:=Subtype.ext eq
      rw [slot];simp [frozenLocal,keptRead,b,keepForced,in_root_table F ⟨i,bu⟩]
    · have diff : firstSlot p p U ∅ j≠k:=by rw [slot];exact fun x=>eq (congrArg (fun k : Slots p p U ∅=>k.val.1) x)
      rw [frozenLocal,if_neg diff,pivotKept,first_pivot,keptRead,in_root_table F j];rfl
  have whole:=Finset.prod_congr (s₁:=Finset.univ) rfl (fun j (_:j∈Finset.univ)=>one j)
  dsimp only [m] at whole ⊢;rw [whole]

theorem raw_single_free {c n host p U} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p p U ∅) (b : Direction)
    (T : List (Selector (R n))) (sub : T.Sublist (oneSelectors p b (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced b),j∈U) (included : ∀s∈T,s.i∈U) :
    let role k:=unpinnedRole (β:=carrier n host p p U (k:Slots p p U ∅).val) k.val b T
    roleTablePay E p U role F=policyProduct (HostTransfer.modelData E).model F p (indexes (R n) (keepForced b)) (fun _=>none)*(T.map (hitValue (HostTransfer.modelData E).model F)).prod :=by
  intro role
  obtain ⟨nd,mem⟩:=single_original p b T sub
  have orient (s) (hs:s∈T) : pivot p p U (key s.root s.i)=s.root:=by rw [(mem s hs).1];simp [pivot]
  have cover (s) (hs:s∈T) : key s.root s.i∈merged p p U ∅:=by rw [(mem s hs).1];exact (firstSlot p p U ∅ ⟨_,included s hs⟩).prop
  unfold roleTablePay;dsimp only [role];simp_rw [unpinned_raw E F b T (fun s hs=>(mem s hs).2)]
  rw [Finset.prod_mul_distrib,chosen_table_product _ F T nd orient cover,single_slot_product,←collect_reads _ F p b U left,←Finset.prod_coe_sort U]
  congr 1;apply Finset.prod_congr rfl;intro j _;rw [pivotKept,first_pivot,keptRead,in_root_table F j];rfl

theorem raw_single_old {c n host p U} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p p U ∅) (i : Index (R n)) (hi : i∈U)
    (z : carrier n host p p U (firstSlot p p U ∅ ⟨i,hi⟩).val) (tag : Bool)
    (T : List (Selector (R n))) (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U) (included : ∀s∈T,s.i∈U) :
    let b:=direction (R n) i;let k:=firstSlot p p U ∅ ⟨i,hi⟩;let role:=singleOldRole p U k z tag b T
    roleTablePay E p U role F=if hasLabel tag (F k) z then
      policyProduct (HostTransfer.modelData E).model F p (indexes (R n) (keepForced b)) (compulsory i tag)*(T.map (hitValue (HostTransfer.modelData E).model F)).prod else 0 :=by
  intro b k role
  obtain ⟨nd,mem⟩:=single_original p b T sub
  have orient (s) (hs:s∈T) : pivot p p U (key s.root s.i)=s.root:=by rw [(mem s hs).1];simp [pivot]
  have cover (s) (hs:s∈T) : key s.root s.i∈merged p p U ∅:=by rw [(mem s hs).1];exact (firstSlot p p U ∅ ⟨_,included s hs⟩).prop
  have ord:=fun s hs=>(mem s hs).2
  let term (j : Slots p p U ∅):=compulsory i tag j.val.1
  unfold roleTablePay
  by_cases hit:hasLabel tag (F k) z
  · rw [if_pos hit]
    have one (j : Slots p p U ∅) : trialPay (HostTransfer.modelData E).model (direction (R n) j.val.1) (pivot p p U j.val) (role j) (F j)=
        pivotKept (HostTransfer.modelData E).model F b term j*chosenValue (HostTransfer.modelData E).model F T j.val:=by
      by_cases eq:j=k
      · subst j
        have keep : keepForced b (direction (R n) k.val.1)=true:=by change keepForced b b=true;simp [keepForced]
        rw [kept_chosen _ F b T ord k.val keep,mul_one]
        simp only [role,singleOldRole,dif_pos,trialPay,term,pivotKept,if_pos keep]
        change (if (if tag then (F k).2 else (F k).1)=some z then _ else _)=_
        rw [if_pos (show (if tag then (F k).2 else (F k).1)=some z by cases tag <;> exact hit)]
        simp [compulsory,k,firstSlot,key]
      · have inFace : j.val∈face p U:=by have mem:=j.prop;simpa [merged,face] using mem
        obtain ⟨order,id⟩:=(member p U j.val).mp inFace
        have distinct : j.val.1≠i:=by intro ia;apply eq;apply Subtype.ext;rw [←id,ia];rfl
        simp only [role,singleOldRole,dif_neg eq,unpinned_raw E F b T ord j,pivotKept,term,compulsory,if_neg distinct]
    simp_rw [one];rw [Finset.prod_mul_distrib,chosen_table_product _ F T nd orient cover,single_slot_product]
    congr 1
    refine Eq.trans (Finset.prod_congr rfl ?_) (collect_policy _ F p U b (compulsory i tag) left)
    intro j _;rw [pivotKept,first_pivot,in_root_table F j];rfl
  · rw [if_neg hit]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp only [role,singleOldRole,dif_pos,trialPay];exact if_neg (by cases tag <;> exact hit)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
