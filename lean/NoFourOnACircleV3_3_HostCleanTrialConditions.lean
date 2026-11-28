import NoFourOnACircleV3_3_HostQueryRigidity
import NoFourOnACircleV3_3_HostPolicyTicketLists
import NoFourOnACircleV3_3_HostIndependentLeafGates

/-! # The joint no-repetition assumptions at a regular two-root leaf -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine
open PopulationTransfer LocalProbeLoss MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

def TicketLaw {r n host} {e f : Chord} {U V} (F : @Table r n host e.1 f.1 U V) (i : Index r) (u v : Bool) :=
  ∀s t : Selector r,(s.root=e.1 ∨ s.root=f.1)→(t.root=e.1 ∨ t.root=f.1)→
    ∀a∈selectedAxes F s,a∈selectedAxes F t→ticket s=ticket t ∨ (ownTicket e f i u v s ∧ ownTicket e f i u v t)

private theorem root_keys {r} {e f : Chord} (reg : ¬Exceptional (inventory r).toFinset e f) (s t : Selector r)
    (sr : s.root=e.1) (tr : t.root=f.1) : ticket s≠ticket t:=by
  intro eq
  have i : s.i=t.i:=congrArg (fun k : Key r×Bool=>k.1.1) eq
  have z : intercept (direction r s.i) s.root=intercept (direction r t.i) t.root:=congrArg (fun k : Key r×Bool=>k.1.2) eq
  rw [sr,tr,←i] at z;exact regular_endpoints reg false false s.i ((intercept_iff ..).mp z)

private theorem pair_tickets {r} {e f : Chord} (reg : ¬Exceptional (inventory r).toFinset e f) (D : List (Index r))
    (u v : Index r→Option Bool) (nd : D.Nodup) :
    ((taggedList e.1 D u++taggedList f.1 D v).map ticket).Nodup :=by
  rw [List.map_append,List.nodup_append']
  refine ⟨tags_ticket_nd _ _ _ nd,tags_ticket_nd _ _ _ nd,?_⟩
  intro x old recent
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp old;obtain ⟨t,ht,eq⟩:=List.mem_map.mp recent
  exact root_keys reg s t ((tagged_mem ..).mp hs).1 ((tagged_mem ..).mp ht).1 eq.symm

private theorem flat_nodup {r n host p q U V} (F : @Table r n host p q U V) (D : List (Selector r)) (nd : (D.map ticket).Nodup)
    (uniq : ∀s∈D,∀t∈D,∀a∈selectedAxes F s,a∈selectedAxes F t→ticket s=ticket t) : (D.flatMap (selectedAxes F)).Nodup:=by
  apply List.nodup_flatMap.mpr
  constructor
  · intro s _;have cap:=selected_length F s
    cases h:selectedAxes F s with
    | nil=>simp
    | cons a T=> rw [h,List.length_cons] at cap;obtain rfl : T=[]:=List.length_eq_zero_iff.mp (by omega);simp
  · have diff : D.Pairwise (fun s t=>ticket s≠ticket t):=List.pairwise_map.mp nd
    apply diff.imp_of_mem
    intro s t hs ht ne a l h;exact ne (uniq s hs t ht a l h)

theorem disjoint_ordinary_tests {r n host} {e f : Chord} {U V} (F : @Table r n host e.1 f.1 U V) (i : Index r) (u v : Bool)
    (law : TicketLaw F i u v) (T : List (Selector r)) (nd : (T.map ticket).Nodup) (roots : ∀s∈T,s.root=e.1 ∨s.root=f.1)
    (ord : ∀s∈T,keepForced (direction r i) (direction r s.i)=false) :
    let D:=indexes r (keepForced (direction r i))
    regularTestAxes F (tableAxes F e.1 D++tableAxes F f.1 D) T :=by
  intro D
  have no (s) (hs : s∈T) : ¬ownTicket e f i u v s:=by
    intro old;have bad:=ord s hs;rw [old.1] at bad;simp [keepForced] at bad
  have compare (t : Selector r) (rt : t.root=e.1 ∨t.root=f.1) (s) (hs:s∈T) (a) (ta:a∈selectedAxes F t) (sa:a∈selectedAxes F s) :
      ticket s=ticket t:=(law s t (roots s hs) rt a sa ta).resolve_right (fun old=>no s hs old.1)
  constructor
  · intro s hs;apply Finset.disjoint_left.mpr;intro a main tiny
    have sa:=List.mem_toFinset.mp tiny
    rw [table_policy_list,table_policy_list] at main
    have one (x) (rx:x=e.1 ∨x=f.1) (hit:a∈(taggedList x D (fun _=>none)).flatMap (selectedAxes F)) : False:=by
      obtain ⟨t,ht,ta⟩:=List.mem_flatMap.mp hit
      obtain ⟨tr,member,_⟩:=(tagged_mem ..).mp ht
      have id:s.i=t.i:=congrArg (fun k : Key r×Bool=>k.1.1) (compare t (tr.symm ▸rx) s hs a ta sa)
      have kept : keepForced (direction r i) (direction r t.i)=true:=(List.mem_filter.mp member).2
      exact Bool.noConfusion ((id ▸ord s hs).symm.trans kept)
    exact (List.mem_append.mp (List.mem_toFinset.mp main)).elim (one _ (Or.inl rfl)) (one _ (Or.inr rfl))
  · have diff : T.Pairwise (fun s t=>ticket s≠ticket t):=List.pairwise_map.mp nd
    apply diff.imp_of_mem
    intro s t hs ht ne;apply Finset.disjoint_left.mpr;intro a asel bsel
    exact ne (compare t (roots t ht) s hs a (List.mem_toFinset.mp bsel) (List.mem_toFinset.mp asel))

theorem retained_axis_conditions {r n host} {e f : Chord} {U V} (F : @Table r n host e.1 f.1 U V) (i : Index r) (u v : Bool)
    (reg : ¬Exceptional (inventory r).toFinset e f) (law : TicketLaw F i u v) (D : List (Index r)) (nd : D.Nodup)
    (a : Axis) (shared : a∈selectedAxes F ⟨e.1,i,u⟩) :
    let L:=policyAxes F e.1 D (compulsory i u)++policyAxes F f.1 D (compulsory i v)
    L.Nodup ∧ a∉L :=by
  intro L
  let S:=taggedList e.1 D (compulsory i u)++taggedList f.1 D (compulsory i v)
  have eq : L=S.flatMap (selectedAxes F):=by simp only [L,S,policy_list,List.flatMap_append]
  have rootsNe : e.1≠f.1:=fun h=>reg ⟨false,false,Or.inl h⟩
  have clean (s) (hs:s∈S) : (s.root=e.1 ∨s.root=f.1) ∧ ¬ownTicket e f i u v s :=by
    rcases List.mem_append.mp hs with hl|hr
    · obtain ⟨sr,_,un⟩:=(tagged_mem ..).mp hl
      refine ⟨Or.inl sr,?_⟩;rintro ⟨j,ss|sf⟩
      · exact un (by rw [compulsory,if_pos j,ss.2])
      · exact rootsNe (sr.symm.trans sf.1)
    · obtain ⟨sr,_,un⟩:=(tagged_mem ..).mp hr
      refine ⟨Or.inr sr,?_⟩;rintro ⟨j,se|ss⟩
      · exact rootsNe (se.1.symm.trans sr)
      · exact un (by rw [compulsory,if_pos j,ss.2])
  rw [eq];constructor
  · apply flat_nodup F S (pair_tickets reg D _ _ nd)
    intro s hs t ht b bs bt;exact (law s t (clean s hs).1 (clean t ht).1 b bs bt).resolve_right (fun both=>(clean s hs).2 both.1)
  · intro hit;obtain ⟨s,hs,ha⟩:=List.mem_flatMap.mp hit
    let own : Selector r:=⟨e.1,i,u⟩
    have same:= (law s own (clean s hs).1 (Or.inl rfl) a ha shared).resolve_right (fun both=>(clean s hs).2 both.1)
    rcases (clean s hs).1 with sr|sr
    · have sidx : s.i=i:=congrArg (fun k : Key r×Bool=>k.1.1) same
      have tag : s.label=u:=congrArg Prod.snd same
      exact (clean s hs).2 ⟨sidx,Or.inl ⟨sr,tag⟩⟩
    · exact root_keys reg own s rfl sr same.symm

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
