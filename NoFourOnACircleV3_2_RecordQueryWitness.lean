import NoFourOnACircleV3_2_MovingQueryAxes
import NoFourOnACircleV3_2_GatedRecordCost

/-! # Detecting mark-dependent shared axes inside the signed record expansion -/
namespace NoFourCircle.FrozenLine
open ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.LocalProbeLoss ThirdLayer.PopulationTransfer
open TwoColourPopulation FirstSource RootTestGeometry PaperScale MomentVacancy RegularDensity
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Each positive line demand queries the axis from that line's root to
its marked site. An omitted label creates no geometric query. -/
def demandedChords {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) : Finset Chord :=
  Finset.univ.biUnion (fun i=>((points (r i).first++points (r i).second).toFinset.image
    (fun z=>(loc (r i).p,loc z))).filter (fun e=>e.1≠e.2))

private theorem sign_extends {n d p} (x y : Option (line n d p)) (nz : sign x y≠0) :
    ∀z∈points x,z∈points y := by
  cases x with
  | none => simp [points]
  | some x =>
    cases y with
    | none => exact (nz rfl).elim
    | some y =>
      have eq : x=y:=by by_contra h;exact nz (if_neg h)
      rw [eq];exact fun _ h=>h

/-- A positive demanded mark remains an entry of the identical label
in every inclusion-exclusion term of nonzero coefficient. -/
theorem demand_retained {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (u : ∀i,Entry (r i))
    (nz : coefficient r u≠0) {e : Chord} (mem : e∈demandedChords r) :
    e.2∈(oldMarks r u).toFinset∪(newMarks r u).toFinset := by
  obtain ⟨i,_,h⟩:=Finset.mem_biUnion.mp mem
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp h).1
  have cp : coeff (r i) (u i)≠0:=fun eq=>nz (Finset.prod_eq_zero (Finset.mem_univ i) eq)
  have bs : block (u i)∈patternBlocks r u:=List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  rcases List.mem_append.mp (List.mem_toFinset.mp hz) with x|x
  · have old := sign_extends (r i).first (u i).1 (left_ne_zero_of_mul cp) z x
    exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=loc) (List.mem_flatMap.mpr ⟨_,bs,old⟩)))
  · have new := sign_extends (r i).second (u i).2 (right_ne_zero_of_mul cp) z x
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=loc) (List.mem_flatMap.mpr ⟨_,bs,new⟩)))

theorem actual_query_obstruction {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (u : ∀i,Entry (r i))
    (nz : coefficient r u≠0) (legal : regular r u)
    (bad : ¬freeAxes n (R n) (oldMarks r u) (newMarks r u) (rootAxes (demandedChords r)).toList) :
    let T:=(oldMarks r u).toFinset∪(newMarks r u).toFinset
    ∃e∈demandedChords r, e.2∈T ∧ ∃v∈oldMarks r u,∃w∈newMarks r u,
      v≠w ∧ ProbeGraph.axisOf e.1 e.2=ProbeGraph.axisOf v w ∧
      ((e.1=v ∨ e.1=w) ∨ (e.2≠v ∧ e.2≠w)) := by
  intro T
  have restore (X : List GridPoint) : markSet (X.map loc)=X.toFinset := by
    simp only [markSet,List.map_map,show point ∘ loc=id from rfl,List.map_id]
  have ok : PaperCompatible n (R n) (markSet (oldMarks r u)) (markSet (newMarks r u)) := by
    unfold oldMarks newMarks;rw [restore,restore];exact legal.2.2.1
  obtain ⟨e,he,v,hv,w,hw,rest⟩:=moving_witness _ _ ok _ bad
  exact ⟨e,he,demand_retained r u nz he,v,hv,w,hw,rest⟩

/-- A signed entry whose demanded axis was already occupied by its
compulsory opposite-label marks contributes exactly zero physically. -/
theorem physical_obstruction_zero {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n) (u : ∀i,Entry (r i))
    (A : Finset Axis) (forced : ¬freeAxes n (R n) (oldMarks r u) (newMarks r u) A.toList) :
    coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) A=0 := by
  rw [forced_family_zero E _ _ A forced,mul_zero]

end
end NoFourCircle.FrozenLine
