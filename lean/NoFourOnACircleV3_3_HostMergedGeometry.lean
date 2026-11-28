import NoFourOnACircleV3_3_HostGeometryEmbedding
import NoFourOnACircleV3_3_HostOrdinaryTableGates
import NoFourOnACircleV3_3_HostRootTableWeights

/-! # Forgetting host membership preserves the physical merged table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstSource HostFrozenLine RootTestGeometry
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

/-- This embedding enlarges only the option carrier; every selected mark
and every physical line key is retained unchanged. -/
def ambientTable {r n host p q U V} (F : @Table r n host p q U V) : MergedRootLines.Table n p q U V :=
  fun k=>((F k).1.map HostFrozenLine.Geometry.point,(F k).2.map HostFrozenLine.Geometry.point)

theorem ambient_demands {r n host p q U V} (F : @Table r n host p q U V) :
    HostFrozenLine.Geometry.family (demands n host p q U V F)=
      MergedRootLines.demands n p q U V (ambientTable F) := rfl

theorem ambient_entries {r n host p q U V} (P F : @Table r n host p q U V) :
    @HostFrozenLine.Geometry.entries _ n host (demands n host p q U V P) F=ambientTable F := rfl

theorem ambient_desired {r n host p q U V} (F : @Table r n host p q U V) :
    FrozenLine.desired (MergedRootLines.demands n p q U V (ambientTable F))=
      HostFrozenLine.desired (demands n host p q U V F) := by
  rw [←ambient_demands F]
  exact HostFrozenLine.Geometry.desired_family _

theorem ambient_prescribed {r n host p q U V} (F : @Table r n host p q U V) :
    FrozenLine.prescribed (MergedRootLines.demands n p q U V (ambientTable F))=
      HostFrozenLine.prescribed (demands n host p q U V F) := by
  rw [←ambient_demands F]
  exact HostFrozenLine.Geometry.prescribed_family _

private theorem ambient_record {n host d p} (x y : Option (HostFrozenLine.line n host d p)) :
    siteRecord (x.map HostFrozenLine.Geometry.point,y.map HostFrozenLine.Geometry.point)=siteRecord (x,y) := by
  cases x <;> cases y <;> rfl

theorem ambient_read {r n host p q U V} (F : @Table r n host p q U V) (x : Site) (i : Index r) :
    MergedRootLines.readLine (ambientTable F) x i=readLine F x i := by
  by_cases h:key x i∈merged p q U V
  · rw [MergedRootLines.readLine,readLine,dif_pos h,dif_pos h]
    exact ambient_record _ _
  · rw [MergedRootLines.readLine,readLine,dif_neg h,dif_neg h]

theorem ambient_axes {r n host p q U V} (F : @Table r n host p q U V) (x : Site) (D : List (Index r)) :
    MergedRootLines.tableAxes (ambientTable F) x D=tableAxes F x D := by
  simp only [MergedRootLines.tableAxes,tableAxes,ambient_read]

theorem ambient_selected {r n host p q U V} (F : @Table r n host p q U V) (s : Selector r) :
    MergedRootLines.selectedAxes (ambientTable F) s=selectedAxes F s := by
  simp only [MergedRootLines.selectedAxes,selectedAxes,ambient_read]

theorem ambient_signed {r n host p q U V} (F : @Table r n host p q U V)
    (f : Finset Axis→ℚ) (T : List (Selector r)) (A : List Axis) :
    MergedRootLines.signedLeaves (ambientTable F) f T A=signedLeaves F f T A := by
  induction T generalizing A with
  | nil=>rfl
  | cons s T ih=>rw [MergedRootLines.signedLeaves,signedLeaves,ih,ih,ambient_selected]

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
