import NoFourOnACircleV3_3_HostMergedGeometry
import NoFourOnACircleV3_3_HostMovingOuterBudget
import NoFourOnACircleV3_2_CandidateCrossing
import NoFourOnACircleV3_2_MovingCellCover

/-! # Pure query geometry transported without changing any physical mark -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine
open PaperScale HostFrozenLine.Local MomentVacancy FixedOrder LocalProbeLoss PopulationTransfer SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

export FrozenLine (Corner)
export MergedRootLines (tableCells anchorPool inventoryCells inventory_length retained_two indexes)

def labelled {r n host p q U V} (F : @Table r n host p q U V) (tag : Bool) (z : Site) :=
  MergedRootLines.labelled (ambientTable F) tag z

def sourced {r n host p q U V} (F : @Table r n host p q U V) (x z : Site) :=
  MergedRootLines.sourced (ambientTable F) x z

def query {r n host p q U V} (F : @Table r n host p q U V) (a : Axis) :=
  MergedRootLines.query (ambientTable F) a

def charged {r n host p q U V} (P F : @Table r n host p q U V) :=
  MergedRootLines.charged (ambientTable P) (ambientTable F)

def profileHit {r n host p q U V} (P F : @Table r n host p q U V)
    (holes : Finset Corner) (addr : Corner→Option (Slots p q U V)) (anchor : Corner→Site) :=
  MergedRootLines.profileHit (ambientTable P) (ambientTable F) holes addr anchor

theorem ambient_needed {r n host p q U V} (P F : @Table r n host p q U V) :
    FrozenLine.needed (MergedRootLines.demands n p q U V (ambientTable P)) (ambientTable F)=
      needed (demands n host p q U V P) F := by
  exact @Geometry.needed_entries (Slots p q U V) _ n host (demands n host p q U V P) F

theorem ambient_oldMarks {r n host p q U V} (P F : @Table r n host p q U V) :
    FrozenLine.oldMarks (MergedRootLines.demands n p q U V (ambientTable P)) (ambientTable F)=
      oldMarks (demands n host p q U V P) F := by
  simp [FrozenLine.oldMarks,oldMarks,RegularDensity.totalFirst,HostRegularDensity.totalFirst,
    FrozenLine.patternBlocks,patternBlocks,List.flatMap_map,FrozenLine.block,block,ambientTable]
  congr 2
  funext i
  exact Geometry.points_map (F i).1

theorem ambient_newMarks {r n host p q U V} (P F : @Table r n host p q U V) :
    FrozenLine.newMarks (MergedRootLines.demands n p q U V (ambientTable P)) (ambientTable F)=
      newMarks (demands n host p q U V P) F := by
  simp [FrozenLine.newMarks,newMarks,RegularDensity.totalSecond,HostRegularDensity.totalSecond,
    FrozenLine.patternBlocks,patternBlocks,List.flatMap_map,FrozenLine.block,block,ambientTable]
  congr 2
  funext i
  exact Geometry.points_map (F i).2

theorem ambient_leaves {r n host p q U V} (F : @Table r n host p q U V)
    (T : List (Selector r)) (A : List Axis) :
    MergedRootLines.leaves (ambientTable F) T A=leaves F T A := by
  induction T generalizing A with
  | nil=>rfl
  | cons s T ih=>rw [MergedRootLines.leaves,leaves,ih,ih,ambient_selected]

theorem based_query {r n host p q U V} (F : @Table r n host p q U V) (x : Site)
    (roots : x=p ∨x=q) (D : List (Index r)) : ∀a∈tableAxes F x D,query F a := by
  simpa only [ambient_axes] using MergedRootLines.based_query (ambientTable F) x roots D

theorem leaf_queries {r n host p q U V} (F : @Table r n host p q U V)
    (T : List (Selector r)) (roots : ∀s∈T,s.root=p ∨s.root=q) (A : List Axis)
    (base : ∀a∈A,query F a) : ∀C∈leaves F T A,∀a∈C,query F a := by
  simpa only [ambient_leaves] using MergedRootLines.leaf_queries (ambientTable F) T roots A base

theorem ambient_clean_table {r n host p q U V} (F : @Table r n host p q U V)
    (good : CleanDemands (demands n host p q U V F)) :
    FrozenLine.Local.CleanDemands (MergedRootLines.demands n p q U V (ambientTable F)) := by
  rw [←ambient_demands]
  exact ambient_clean _ good

theorem ambient_prescribedEntry {r n host p q U V} (F : @Table r n host p q U V) :
    FrozenLine.prescribedEntry (MergedRootLines.demands n p q U V (ambientTable F))=ambientTable F := rfl

theorem root_is_crossing {r n host p U V} (pg : p∈grid n)
    (k l : @Slots r p p U V) (distinct : k≠l) (F : Table n host p p U V)
    (good : CleanDemands (demands n host p p U V F)) : p∉desired (demands n host p p U V F) := by
  simpa only [ambient_desired] using MergedRootLines.root_is_crossing pg k l distinct
    (ambientTable F) (ambient_clean_table F good)

theorem single_root_free {n host p U V} (F : @Table (R n) n host p p U V)
    (clean : CleanDemands (demands n host p p U V F)) (newRoot : p∉desired (demands n host p p U V F))
    (C : Finset Axis) (queries : ∀a∈C,query F a) :
    let D:=demands n host p p U V F
    freeAxes n (R n) (oldMarks D (prescribedEntry D)) (newMarks D (prescribedEntry D)) C.toList := by
  have h:=MergedRootLines.single_root_free (ambientTable F) (ambient_clean_table F clean)
    (by simpa only [ambient_desired] using newRoot) C queries
  dsimp only at h
  rw [ambient_prescribedEntry,ambient_oldMarks,ambient_newMarks] at h
  exact h

theorem inventory_found {r n host p q U V} (P F : @Table r n host p q U V)
    (holes : Finset Corner) (addr : Corner→Option (Slots p q U V)) (anchor : Corner→Site)
    (non : holes.Nonempty) (h : ∀k,anchor k∈anchorPool p q (desired (demands n host p q U V P)))
    (hit : profileHit P F holes addr anchor) : let D:=demands n host p q U V P
    ∃C∈inventoryCells n p q U V (desired D),C.found (desired D) (needed D F) := by
  have old:=MergedRootLines.inventory_found (ambientTable P) (ambientTable F) holes addr anchor non
    (by simpa only [ambient_desired] using h) hit
  simpa only [ambient_desired,ambient_needed] using old

theorem clean_leaf_dichotomy {r n host p q U V} (eq : r=R n) (rp : 1≤r) (b : Direction)
    (P F : @Table r n host p q U V) (pg : p∈grid n) (qg : q∈grid n)
    (left : ∀i∈indexes r (keepForced b),i∈U) (right : ∀i∈indexes r (keepForced b),i∈V)
    (clean : CleanDemands (demands n host p q U V F)) (two : (desired (demands n host p q U V P)).card≤2)
    (T : List (Selector r)) (roots : ∀s∈T,s.root=p ∨s.root=q)
    (A : List Axis) (base : ∀a∈A,query F a) (C : Finset Axis) (hc : C∈leaves F T A) :
    let D:=demands n host p q U V F
    freeAxes n r (oldMarks D (prescribedEntry D)) (newMarks D (prescribedEntry D)) C.toList ∨ charged P F := by
  have h:=MergedRootLines.clean_leaf_dichotomy eq rp b (ambientTable P) (ambientTable F) pg qg left right
    (ambient_clean_table F clean) (by simpa only [ambient_desired] using two) T roots A base C
    (by simpa only [ambient_leaves] using hc)
  dsimp only at h
  rw [ambient_prescribedEntry,ambient_oldMarks,ambient_newMarks] at h
  exact h

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
