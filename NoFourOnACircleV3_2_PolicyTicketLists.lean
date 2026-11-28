import NoFourOnACircleV3_2_OriginalSelectors

/-! # Indexing vacancy trials by ordered lists of root, direction and colour -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine
open PopulationTransfer LocalProbeLoss MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

def tagsAt {r} (p : Site) (i : Index r) (skipTag : Option Bool) : List (Selector r) :=
  [Selector.mk p i false,Selector.mk p i true].filter (fun s=>decide (some s.label≠skipTag))

def taggedList {r} (p : Site) (D : List (Index r)) (skipTag : Index r→Option Bool) :=
  D.flatMap (fun i=>tagsAt p i (skipTag i))

theorem tags_mem {r} (p : Site) (i : Index r) (skipTag : Option Bool) (s : Selector r) :
    s∈tagsAt p i skipTag ↔ s.root=p ∧ s.i=i ∧ some s.label≠skipTag :=by
  constructor
  · intro h;obtain ⟨a,b⟩:=List.mem_filter.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl <;> exact ⟨rfl,rfl,of_decide_eq_true b⟩
  · rintro ⟨r,j,ne⟩;apply List.mem_filter.mpr;refine ⟨?_,decide_eq_true ne⟩
    cases s with | mk x k t=>change x=p at r;change k=i at j;subst x;subst k;cases t <;> simp

theorem tagged_mem {r} (p : Site) (D : List (Index r)) (skipTag : Index r→Option Bool) (s : Selector r) :
    s∈taggedList p D skipTag ↔ s.root=p ∧ s.i∈D ∧ some s.label≠skipTag s.i :=by
  constructor
  · intro v;obtain ⟨i,hi,hit⟩:=List.mem_flatMap.mp v
    obtain ⟨eq,rfl,non⟩:=(tags_mem ..).mp hit
    exact ⟨eq,hi,non⟩
  · rintro ⟨eq,mem,n⟩;exact List.mem_flatMap.mpr ⟨s.i,mem,(tags_mem ..).mpr ⟨eq,rfl,n⟩⟩

theorem policy_list {r n p q U V} (F : @Table r n p q U V) (x : Site) (D : List (Index r)) (skipTag : Index r→Option Bool) :
    policyAxes F x D skipTag=(taggedList x D skipTag).flatMap (selectedAxes F) :=by
  rw [taggedList,List.flatMap_assoc];apply List.flatMap_congr;intro i _
  change trialAxes x (readLine F x i) (skipTag i)=(tagsAt x i (skipTag i)).flatMap _
  cases h:skipTag i with
  | none=>
    rw [unforced_axes]
    simp [tagsAt,selectedAxes,axisList,List.filter_append]
  | some t=>
    cases t <;> cases eq:readLine F x i with
    | empty=>simp [tagsAt,selectedAxes,eq,trialAxes,taggedOccurrence,unpackRecord]
    | first z=>by_cases g:z=x <;> simp [tagsAt,selectedAxes,eq,trialAxes,taggedOccurrence,unpackRecord,g]
    | second w=>by_cases g:w=x <;> simp [tagsAt,selectedAxes,eq,trialAxes,taggedOccurrence,unpackRecord,g]
    | both z w=>by_cases g:z=x <;> by_cases u:w=x <;> simp [tagsAt,selectedAxes,eq,trialAxes,taggedOccurrence,unpackRecord,g,u]

theorem table_policy_list {r n p q U V} (F : @Table r n p q U V) (x : Site) (D : List (Index r)) :
    tableAxes F x D=(taggedList x D (fun _=>none)).flatMap (selectedAxes F) :=by
  rw [←policy_list]
  simp only [tableAxes,policyAxes,unforced_axes]

theorem tags_ticket_nd {r} (p : Site) (D : List (Index r)) (skipTag : Index r→Option Bool) (nd : D.Nodup) :
    ((taggedList p D skipTag).map ticket).Nodup :=by
  rw [taggedList,List.map_flatMap,List.nodup_flatMap]
  constructor
  · intro i _;cases h:skipTag i with
    | none=>simp [tagsAt,ticket]
    | some t=>cases t <;> simp [tagsAt,ticket]
  · apply nd.pairwise_of_forall_ne
    intro i _ j _ diff x hx hy
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hx;obtain ⟨t,ht,eq⟩:=List.mem_map.mp hy
    have a: t.i=s.i:=congrArg (fun z : Key r×Bool=>z.1.1) eq
    exact diff (((tags_mem ..).mp hs).2.1.symm.trans (a.symm.trans ((tags_mem ..).mp ht).2.1))

end
end NoFourCircle.ThirdLayer.MergedRootLines
