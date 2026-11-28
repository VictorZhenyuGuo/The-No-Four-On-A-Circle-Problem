import NoFourOnACircleV3_3_HostMovingGeometry
import NoFourOnACircleV3_2_MergedIntersections

/-! # Clean full-board carriers restrict to clean host carriers -/
namespace NoFourCircle.HostFrozenLine.Local
open RootTestGeometry FirstSource
noncomputable section
attribute [local instance] Classical.propDecidable

theorem of_ambient_clean {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host)
    (C : FrozenLine.Local.CleanDemands (Geometry.family r)) : CleanDemands r := by
  refine ⟨C.distinctLines,?_,?_⟩
  · intro i j ne x hx hy pin
    have one (k) (h : x∈supp r k) : x∈FrozenLine.Local.supp (Geometry.family r) k :=
      (Geometry.point ⟨x,h⟩).prop
    exact C.freeIntersections i j ne x (one i hx) (one j hy) (by simpa only [Geometry.desired_family] using pin)
  · simpa only [Geometry.prescribed_entries,Geometry.obstruction_entries] using C.positiveMarks
end
end NoFourCircle.HostFrozenLine.Local

namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine
open PaperScale HostFrozenLine.Local PopulationTransfer MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
export MergedRootLines (sharedSites anchors_avoid_shared)

theorem clean_merged {r n host p q U V} (F : @Table r n host p q U V)
    (cross : Disjoint (desired (demands n host p q U V F)) ((sharedSites n p q U V).image loc))
    (base : ¬HostFrozenLine.obstruction (demands n host p q U V F) (prescribedEntry (demands n host p q U V F))) :
    CleanDemands (demands n host p q U V F) := by
  apply of_ambient_clean
  rw [ambient_demands]
  apply MergedRootLines.clean_merged (ambientTable F)
  · simpa only [ambient_desired] using cross
  · simpa only [←ambient_demands,Geometry.prescribed_entries,Geometry.obstruction_entries] using base

theorem clean_candidate {r n host p q U V} (F : @Table r n host p q U V) (cl : CleanDemands (demands n host p q U V F))
    (x : Site) (xg : x∈grid n) (i j : Index r) (ne : i≠j)
    (iIn : key x i∈merged p q U V) (jIn : key x j∈merged p q U V) :
    x∉desired (demands n host p q U V F) := by
  simpa only [ambient_desired] using MergedRootLines.clean_candidate (ambientTable F)
    (ambient_clean_table F cl) x xg i j ne iIn jIn
end
end NoFourCircle.ThirdLayer.HostMergedRootLines
