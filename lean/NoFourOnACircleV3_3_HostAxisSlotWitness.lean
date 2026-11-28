import NoFourOnACircleV3_3_HostPhysicalRecordEstimate
import NoFourOnACircleV3_2_ChordExceptions
import NoFourOnACircleV3_3_HostGeometryEmbedding

/-! # The endpoint slots of a previously unforced queried axis -/
namespace NoFourCircle.HostFrozenLine
open TwoColourPopulation MomentVacancy FirstDirections FirstSource PaperScale
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.PopulationTransfer RootTestGeometry HostRegularDensity
open SecondGeometry JointPattern.Grid JointPattern.Codegree
noncomputable section
attribute [local instance] Classical.propDecidable

def options {β : Type*} [Fintype β] [DecidableEq β] : Option β→Finset β
  | none => Finset.univ
  | some p => {p}

def endpointPairs {n host} (r s : Demand n host) (A : Finset Axis) : Finset (line n host r.d r.p×line n host s.d s.p) :=
  ((options r.first).product (options s.second)).filter (fun a=>ProbeGraph.axisOf (loc a.1.val) (loc a.2.val)∈A)

theorem options_size {n host d p} (r : Option (line n host d p)) (dn : d.x≠0 ∨ d.y≠0) :
    (options r).card≤ if r.isNone then n else 1 := by
  cases r with
  | none =>
    simp only [options,Finset.card_univ,Option.isNone_none,ite_true,Fintype.card_coe]
    exact ((List.toFinset_card_le _).trans (HostKernel.line_length_le n host d p)).trans (line_choice_count p d dn)
  | some x => simp [options]

private theorem either_endpoint {n host} (r s : Demand n host) (A : Finset Axis) :
    (endpointPairs r s A).card≤(options r.first).card*A.card ∧
    (endpointPairs r s A).card≤(options s.second).card*A.card := by
  let key (a : line n host r.d r.p×line n host s.d s.p):=ProbeGraph.axisOf (loc a.1.val) (loc a.2.val)
  have base (a) (h : a∈endpointPairs r s A) := Finset.mem_filter.mp h
  constructor
  · rw [←Finset.card_product];apply Finset.card_le_card_of_injOn (fun a=>(a.1,key a))
    · intro a ha;exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (base a ha).1).1,(base a ha).2⟩
    · rintro ⟨u,v⟩ hu ⟨w,z⟩ hw eq
      obtain ⟨rfl,eq⟩:=Prod.mk.inj eq
      exact Prod.ext rfl (Subtype.ext (congrArg point (ProbeGraph.opposite_unique eq)))
  · rw [←Finset.card_product];apply Finset.card_le_card_of_injOn (fun a=>(a.2,key a))
    · intro a ha;exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (base a ha).1).2,(base a ha).2⟩
    · rintro ⟨u,v⟩ hu ⟨w,z⟩ hw eq
      obtain ⟨rfl,eq⟩:=Prod.mk.inj eq
      have along:= (ProbeGraph.axis_symmetric (loc v.val) (loc u.val)).trans (eq.trans (ProbeGraph.axis_symmetric (loc w.val) (loc v.val)))
      exact Prod.ext (Subtype.ext (congrArg point (ProbeGraph.opposite_unique along))) rfl

/-- Two free endpoints allow at most n choices per axis, and one
preassigned endpoint allows only one. This holds even on identical
parameter lines and even for diagonal points. -/
theorem endpoint_count {n host} (r s : Demand n host) (rd : r.d.x≠0 ∨ r.d.y≠0) (sd : s.d.x≠0 ∨ s.d.y≠0) (A : Finset Axis) :
    (endpointPairs r s A).card≤(if r.first.isNone && s.second.isNone then n else 1)*A.card := by
  obtain ⟨old,new⟩:=either_endpoint r s A
  have old':=old.trans (Nat.mul_le_mul_right A.card (options_size r.first rd))
  have new':=new.trans (Nat.mul_le_mul_right A.card (options_size s.second sd))
  cases hx : r.first <;> cases hy : s.second <;> simp [hx,hy] at old' new' ⊢ <;> assumption

private theorem present_allowed {n host d p} (x y : Option (line n host d p)) (nz : sign x y≠0) (u : line n host d p) (hit : y=some u) : u∈options x := by
  subst y
  cases x with
  | none => exact Finset.mem_univ _
  | some v =>
    have eq : v=u:=by by_contra h;exact nz (if_neg h)
    exact Finset.mem_singleton.mpr eq.symm

theorem slotMember {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (a : ∀i,Entry (r i))
    (X : GridPoint) (old : X∈markSet (oldMarks r a)) :
    ∃i,∃x : line n host (r i).d (r i).p,(a i).1=some x ∧ x.val=X := by
  have elem : X∈totalFirst (patternBlocks r a):=by
    simpa only [markSet,oldMarks,List.map_map,show point ∘ loc=id from rfl,List.map_id,List.mem_toFinset] using old
  obtain ⟨b,hb,inside⟩:=List.mem_flatMap.mp elem
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hb
  have h : X∈points (a i).1:=inside
  obtain ⟨x,hx,eq⟩:=List.mem_map.mp h
  exact ⟨i,x,Option.mem_toList.mp hx,eq⟩

theorem newSlotMember {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (a : ∀i,Entry (r i))
    (X : GridPoint) (old : X∈markSet (newMarks r a)) :
    ∃i,∃x : line n host (r i).d (r i).p,(a i).2=some x ∧ x.val=X := by
  have elem : X∈totalSecond (patternBlocks r a):=by
    simpa only [markSet,newMarks,List.map_map,show point ∘ loc=id from rfl,List.map_id,List.mem_toFinset] using old
  obtain ⟨b,hb,inside⟩:=List.mem_flatMap.mp elem
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hb
  have h : X∈points (a i).2:=inside
  obtain ⟨x,hx,eq⟩:=List.mem_map.mp h
  exact ⟨i,x,Option.mem_toList.mp hx,eq⟩

/-- A newly occupied query axis forces an extra endpoint choice on
at least one of two explicitly named record-label slots. The fixed
axis set may itself be chosen from the positive demands. -/
theorem uncovered_slots {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) (A : Finset Axis)
    (nz : coefficient r u≠0)
    (initial : freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) A.toList)
    (forced : ¬freeAxes n (R n) (oldMarks r u) (newMarks r u) A.toList) :
    ∃i j,∃e∈endpointPairs (r i) (r j) A,(u i).1=some e.1 ∧ (u j).2=some e.2 ∧
      ((r i).first=none ∨ (r j).second=none) := by
  unfold freeAxes at forced
  push_neg at forced
  obtain ⟨v,hv,z,hz,along,hax⟩:=forced
  obtain ⟨i,x,xi,rfl⟩:=slotMember r u z hz
  obtain ⟨j,y,yj,rfl⟩:=newSlotMember r u v hv
  have cp (k) : coeff (r k) (u k)≠0:=fun h=>nz (Finset.prod_eq_zero (Finset.mem_univ _) h)
  have ox:=present_allowed _ _ (left_ne_zero_of_mul (cp i)) x xi
  have oy:=present_allowed _ _ (right_ne_zero_of_mul (cp j)) y yj
  have axis : ProbeGraph.axisOf (loc x.val) (loc y.val)∈A:=(ProbeGraph.axis_symmetric (loc y.val) (loc x.val)) ▸Finset.mem_toList.mp hax
  refine ⟨i,j,(x,y),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ox,oy⟩,axis⟩,xi,yj,?_⟩
  cases rx : (r i).first with
  | none => exact Or.inl rfl
  | some w =>
    cases ry : (r j).second with
    | none => exact Or.inr rfl
    | some z =>
      have ex : x=w:=by simpa [rx,options] using ox
      have ey : y=z:=by simpa [ry,options] using oy
      subst w;subst z
      let items:=patternBlocks r (prescribedEntry r)
      have blockIn (i) : block (prescribedEntry r i)∈items:=List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
      have first : x.val∈totalFirst items:=List.mem_flatMap.mpr ⟨_,blockIn i,by simp [block,prescribedEntry,rx,points]⟩
      have second : y.val∈totalSecond items:=List.mem_flatMap.mpr ⟨_,blockIn j,by simp [block,prescribedEntry,ry,points]⟩
      have lift (L : List GridPoint) : markSet (L.map loc)=L.toFinset:=by
        simp only [markSet,List.map_map,show point ∘ loc=id from rfl,List.map_id]
      exact (initial y.val (lift _ ▸ List.mem_toFinset.mpr second) x.val (lift _ ▸ List.mem_toFinset.mpr first) along hax).elim

end
end NoFourCircle.HostFrozenLine
