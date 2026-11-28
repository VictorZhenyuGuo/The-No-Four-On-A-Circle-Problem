import NoFourOnACircleV3_2_SingleOuterComparison
import NoFourOnACircleV3_2_TrialAxisWitnesses

/-! # Root absence and moving query axes after all four special directions are retained -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy FrozenLine PopulationTransfer
open PaperScale FrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

theorem retained_two {r} (rp : 1≤r) (b : Direction) :
    ∃i∈indexes r (keepForced b),∃j∈indexes r (keepForced b),i≠j := by
  have get (e : JointPattern.Grid.Dir) : ∃i : Index r,direction r i=loc (JointPattern.Grid.dir e):=by
    obtain ⟨v,hv,eq⟩:=List.mem_map.mp (dirs_special rp e)
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hv
    exact ⟨i,hi.trans (congrArg loc eq)⟩
  obtain ⟨i,hi⟩:=get .row
  obtain ⟨j,hj⟩:=get .column
  refine ⟨i,index_mem _ _ ?_,j,index_mem _ _ ?_,?_⟩
  · rw [hi];rfl
  · rw [hj];rfl
  · rintro rfl;exact (by decide : loc (JointPattern.Grid.dir .row)≠loc (JointPattern.Grid.dir .column)) (hi.symm.trans hj)

theorem clean_candidate {r n p q U V} (F : @Table r n p q U V) (cl : CleanDemands (demands n p q U V F))
    (x : Site) (xg : x∈grid n) (i j : Index r) (ne : i≠j)
    (iIn : key x i∈merged p q U V) (jIn : key x j∈merged p q U V) :
    x∉desired (demands n p q U V F) := by
  let i':Slots p q U V:=⟨key x i,iIn⟩;let j':Slots p q U V:=⟨key x j,jIn⟩
  have apart : i'≠j':=fun h=>ne (congrArg (fun a : Slots p q U V=>a.val.1) h)
  have on (k : Index r) (h : key x k∈merged p q U V) : point x∈carrier n p q U (key x k):=
    (markAt p q x U V k h x xg (by simp [aligned])).prop
  exact cl.freeIntersections i' j' apart (point x) (on _ iIn) (on _ jIn)

theorem positive_mem {r n p q U V} {F : @Table r n p q U V} {x : Site} {b : Bool}
    (pos : labelled F b x) : x∈desired (demands n p q U V F) := by
  obtain ⟨k,z,h,rfl⟩:=pos
  apply (needed_iff ..).mpr
  refine ⟨k,z,?_,rfl⟩
  cases b
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨z,Option.mem_toList.mpr h,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨z,Option.mem_toList.mpr h,rfl⟩)

theorem clean_leaf_dichotomy {r n p q U V} (eq : r=R n) (rp : 1≤r) (b : Direction) (P F : @Table r n p q U V)
    (pg : p∈grid n) (qg : q∈grid n) (left : ∀i∈indexes r (keepForced b),i∈U)
    (right : ∀i∈indexes r (keepForced b),i∈V) (clean : CleanDemands (demands n p q U V F))
    (two : (desired (demands n p q U V P)).card≤2) (T : List (Selector r)) (roots : ∀s∈T,s.root=p ∨ s.root=q)
    (A : List Axis) (base : ∀a∈A,query F a) (C : Finset Axis) (hc : C∈leaves F T A) :
    let D:=demands n p q U V F
    freeAxes n r (oldMarks D (prescribedEntry D)) (newMarks D (prescribedEntry D)) C.toList ∨ charged P F := by
  subst r
  intro D
  by_cases free: freeAxes n (R n) (oldMarks D (prescribedEntry D)) (newMarks D (prescribedEntry D)) C.toList
  · exact Or.inl free
  apply Or.inr
  rcases charge_occupied P F C (leaf_queries F T roots A base C hc) two free with old|hit
  · obtain ⟨x,tag,pos,h⟩:=old
    have pin:=positive_mem h
    obtain ⟨i,hi,j,hj,ne⟩:=retained_two rp b
    rcases pos with rfl|rfl
    · exact (clean_candidate F clean _ pg i j ne (Finset.mem_union_left _ (Finset.mem_image_of_mem (key _) (left _ hi)))
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (key _) (left _ hj))) pin).elim
    · exact (clean_candidate F clean _ qg i j ne (Finset.mem_union_right _ (Finset.mem_image_of_mem (key _) (right _ hi)))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem (key _) (right _ hj))) pin).elim
  · exact hit

end
end NoFourCircle.ThirdLayer.MergedRootLines
