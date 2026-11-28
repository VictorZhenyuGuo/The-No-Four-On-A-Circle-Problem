import NoFourOnACircleV3_3_HostFrozenTicketLaw
import NoFourOnACircleV3_3_HostRegularTrialReadout

/-! # Exact vacancy factors without an obligatory shared axis -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The two inventories need have distinct roots only when the second
inventory is used. This covers the one-root moment with J empty. -/
theorem unforced_conditions {n host p q U V} (F : @Table (R n) n host p q U V) (b : Direction)
    (D J : List (Index (R n))) (nd : D.Nodup) (nj : J.Nodup) (distinct : p≠q ∨J=[])
    (dKept : ∀i∈D,keepForced b (direction (R n) i)=true) (jKept : ∀i∈J,keepForced b (direction (R n) i)=true)
    (T : List (Selector (R n))) (roots : ∀s∈T,s.root=p ∨s.root=q) (nt : T.Nodup)
    (ord : ∀s∈T,keepForced b (direction (R n) s.i)=false) (unique : UniqueTests F) :
    let A:=tableAxes F p D++tableAxes F q J
    A.Nodup ∧ regularTestAxes F A T :=by
  intro A
  let P:=taggedList p D (fun _=>none);let Q:=taggedList q J (fun _=>none);let S:=P++Q
  have src (s) (hs:s∈S) : (s.root=p ∨s.root=q) ∧ keepForced b (direction (R n) s.i)=true:=by
    rcases List.mem_append.mp hs with hp|hq
    · obtain ⟨r,member,_⟩:=(tagged_mem p D _ s).mp hp;exact ⟨Or.inl r,dKept s.i member⟩
    · obtain ⟨r,member,_⟩:=(tagged_mem q J _ s).mp hq;exact ⟨Or.inr r,jKept s.i member⟩
  have dis : P.Disjoint Q:=by
    intro s h g
    rcases distinct with diff|empty
    · exact diff (((tagged_mem p D _ s).mp h).1.symm.trans ((tagged_mem q J _ s).mp g).1)
    · have hJ:=((tagged_mem q J _ s).mp g).2.1;rw [empty] at hJ;exact List.not_mem_nil hJ
  have nS : S.Nodup:=List.nodup_append'.mpr ⟨List.Nodup.of_map ticket (tags_ticket_nd _ _ _ nd),List.Nodup.of_map ticket (tags_ticket_nd _ _ _ nj),dis⟩
  have axes : A=S.flatMap (selectedAxes F):=by simp only [A,S,P,Q,List.flatMap_append,table_policy_list]
  have nA : A.Nodup:=by rw [axes];exact unique_list F unique S nS (fun s h=>(src s h).1)
  have reg : regularTestAxes F A T:=by
    rw [axes];apply regular_unique_tests F unique S T (fun s h=>(src s h).1) roots _ nt
    intro s h t;exact Bool.noConfusion ((src s h).2.symm.trans (ord s t))
  exact ⟨nA,reg⟩

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
