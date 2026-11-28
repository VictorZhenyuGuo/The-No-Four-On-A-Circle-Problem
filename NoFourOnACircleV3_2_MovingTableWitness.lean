import NoFourOnACircleV3_2_IndependentLeafGates
import NoFourOnACircleV3_2_AxisSlotWitness

/-! # Mark-dependent query witnesses on the original merged record table -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

def labelled {r n p q U V} (F : @Table r n p q U V) (tag : Bool) (v : Site) :=
  ∃k : Slots p q U V,∃z : carrier n p q U k.val,hasLabel tag (F k) z ∧ loc z.val=v

def sourced {r n p q U V} (F : @Table r n p q U V) (x v : Site) :=
  ∃i : Index r,v∈recordSites (readLine F x i)

def query {r n p q U V} (F : @Table r n p q U V) (a : Axis) :=
  ∃x v : Site,(x=p ∨ x=q) ∧ v≠x ∧ sourced F x v ∧ ProbeGraph.axisOf x v=a

theorem based_query {r n p q U V} (F : @Table r n p q U V) (x : Site) (roots : x=p ∨x=q) (D : List (Index r)) :
    ∀a∈tableAxes F x D,query F a := by
  intro a ha;obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp ha
  obtain ⟨v,hit,rfl⟩:=List.mem_map.mp hi
  obtain ⟨seen,diff⟩:=List.mem_filter.mp hit
  exact ⟨x,v,roots,of_decide_eq_true diff,⟨i,seen⟩,rfl⟩

theorem selected_query {r n p q U V} (F : @Table r n p q U V) (s : Selector r) (roots : s.root=p ∨ s.root=q) :
    ∀a∈selectedAxes F s,query F a := by
  intro a ha;obtain ⟨v,hit,rfl⟩:=List.mem_map.mp ha
  obtain ⟨seen,diff⟩:=List.mem_filter.mp hit
  refine ⟨s.root,v,roots,of_decide_eq_true diff,⟨s.i,?_⟩,rfl⟩
  apply List.mem_append.mpr
  cases eq:s.label <;> simp only [eq,Bool.false_eq_true,ite_false,ite_true] at seen
  · exact Or.inl seen
  · exact Or.inr seen

theorem sourced_label {r n p q U V} (F : @Table r n p q U V) {x v : Site} (old : sourced F x v) : ∃tag,labelled F tag v := by
  obtain ⟨i,atI⟩:=old
  by_cases hk:key x i∈merged p q U V
  · let k:Slots p q U V:=⟨key x i,hk⟩
    rw [readLine,dif_pos hk] at atI
    change v∈recordSites (siteRecord (F k)) at atI
    cases e:(F k).1 with
    | none=>cases f:(F k).2 with
      | none=>simp [recordSites,siteRecord,e,f,unpackRecord] at atI
      | some z=>exact ⟨true,k,z,f,by simpa [recordSites,siteRecord,e,f,unpackRecord,eq_comm] using atI⟩
    | some z=>cases f:(F k).2 with
      | none=>exact ⟨false,k,z,e,by simpa [recordSites,siteRecord,e,f,unpackRecord,eq_comm] using atI⟩
      | some w=>simp only [recordSites,siteRecord,e,f,unpackRecord,Option.toList_some,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at atI
                exact atI.elim (fun eq=>⟨false,k,z,e,eq.symm⟩) (fun eq=>⟨true,k,w,f,eq.symm⟩)
  · simp [readLine,hk,recordSites,unpackRecord] at atI

theorem leaf_queries {r n p q U V} (F : @Table r n p q U V) (T : List (Selector r)) (roots : ∀s∈T,s.root=p ∨ s.root=q)
    (A : List Axis) (base : ∀a∈A,query F a) : ∀C∈leaves F T A,∀a∈C,query F a := by
  induction T generalizing A with
  | nil=>intro C h;obtain rfl:=Finset.mem_singleton.mp h;exact fun a ha=>base _ (List.mem_toFinset.mp ha)
  | cons s T ih=>intro C h;have on:=fun z hz=>roots z (List.mem_cons_of_mem s hz)
                 rcases Finset.mem_union.mp h with h|h
                 · exact ih on A base C h
                 · exact ih on _ (fun a ha=>(List.mem_append.mp ha).elim (base a) (selected_query F s (roots s List.mem_cons_self) a)) C h

private theorem same_self (x y : Site) : ProbeGraph.axisOf x x=ProbeGraph.axisOf y y :=by funext z;apply propext;simp [ProbeGraph.axisOf]

/-- A genuine occupied moving query of a positive table either uses an
old root, or contains three distinct old marks. At least one of the
three is free after at most two compulsory marks have been fixed. -/
theorem occupied_table_witness {n p q U V} (F : @Table (R n) n p q U V) (C : Finset Axis)
    (src : ∀a∈C,query F a) (fixed : Finset Site) (two : fixed.card≤2)
    (bad : let r:=demands n p q U V F
      ¬freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) C.toList) :
    ∃x z u v : Site,(x=p ∨ x=q) ∧ sourced F x z ∧ labelled F false u ∧ labelled F true v ∧
      ProbeGraph.axisOf x z=ProbeGraph.axisOf u v ∧
      ((x=u ∨x=v) ∨ (z≠u ∧z≠v ∧u≠v ∧ (z∉fixed ∨u∉fixed ∨v∉fixed))) := by
  let r:=demands n p q U V F
  change ¬freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) C.toList at bad
  unfold freeAxes at bad;push_neg at bad
  obtain ⟨v,hv,u,hu,_,gate⟩:=bad
  obtain ⟨k,u',atU,rfl⟩:=slotMember r (prescribedEntry r) u hu
  obtain ⟨j,v',atV,rfl⟩:=newSlotMember r (prescribedEntry r) v hv
  obtain ⟨x,z,root,zx,seen,ax⟩:=src _ (Finset.mem_toList.mp gate)
  let u:=loc u'.val;let v:=loc v'.val
  have eq : ProbeGraph.axisOf x z=ProbeGraph.axisOf u v:=ax.trans (ProbeGraph.axis_symmetric _ _)
  have uv:u≠v:=by intro same;rw [same,same_self v x] at eq;exact zx (ProbeGraph.opposite_unique eq)
  refine ⟨x,z,u,v,root,seen,⟨k,u',atU,rfl⟩,⟨j,v',atV,rfl⟩,eq,?_⟩
  by_cases zu:z=u
  · exact Or.inl (Or.inr (ProbeGraph.opposite_unique ((ProbeGraph.axis_symmetric z x).trans (zu ▸eq))))
  by_cases zv:z=v
  · exact Or.inl (Or.inl (ProbeGraph.opposite_unique ((ProbeGraph.axis_symmetric z x).trans (zv ▸eq.trans (ProbeGraph.axis_symmetric u v)))))
  refine Or.inr ⟨zu,zv,uv,?_⟩
  by_contra! inAll
  have sub : ({z,u,v}:Finset Site)⊆fixed:=by intro w hw;simp only [Finset.mem_insert,Finset.mem_singleton] at hw;rcases hw with rfl|rfl|rfl <;> tauto
  have count:=Finset.card_le_card sub
  simp [zu,zv,uv] at count;omega

end
end NoFourCircle.ThirdLayer.MergedRootLines
