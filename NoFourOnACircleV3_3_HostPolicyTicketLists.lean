import NoFourOnACircleV3_3_HostSharedTrialResponse
import NoFourOnACircleV3_3_HostMovingGeometry
import NoFourOnACircleV3_2_PolicyTicketLists

/-! # The same ordered ticket inventory on host line records -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots FixedOrder
noncomputable section
export MergedRootLines (taggedList tagged_mem tags_ticket_nd)

theorem policy_list {r n host p q U V} (F : @Table r n host p q U V) (x : Site)
    (D : List (Index r)) (skipTag : Index r→Option Bool) :
    policyAxes F x D skipTag=(taggedList x D skipTag).flatMap (selectedAxes F) := by
  have h:=MergedRootLines.policy_list (ambientTable F) x D skipTag
  rw [show MergedRootLines.selectedAxes (ambientTable F)=selectedAxes F from funext (ambient_selected F)] at h
  simpa only [MergedRootLines.policyAxes,policyAxes,ambient_read] using h

theorem table_policy_list {r n host p q U V} (F : @Table r n host p q U V) (x : Site) (D : List (Index r)) :
    tableAxes F x D=(taggedList x D (fun _=>none)).flatMap (selectedAxes F) := by
  have h:=MergedRootLines.table_policy_list (ambientTable F) x D
  rw [show MergedRootLines.selectedAxes (ambientTable F)=selectedAxes F from funext (ambient_selected F)] at h
  simpa only [ambient_axes] using h

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
