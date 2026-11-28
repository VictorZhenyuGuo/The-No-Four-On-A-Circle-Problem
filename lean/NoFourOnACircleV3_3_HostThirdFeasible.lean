import NoFourOnACircleV3_3_HostThirdModel
import NoFourOnACircleV3_2_PaperRecordEncoding

/-! # The literal feasible frozen records of a host line -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.SquareReference ThirdLayer.FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

def feasibleHostLine (D : Data) (d p : Site) (F : LineRecords.Record Site) : Prop :=
  supportedRecord (D.sites.toFinset.filter (fun x=>aligned d p x=true)) F ∧
    ThirdLayer.MergedRootLines.distinctRecord F

end
end NoFourCircle.HostThird
