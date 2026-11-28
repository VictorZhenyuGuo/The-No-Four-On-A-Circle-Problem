import NoFourOnACircleV3_2_RecordPoly

namespace NoFourCircle.ThirdLayer.MergedRootLines
open FixedOrder
/-- The marked site list used in the original finite model's normalization. -/
def recordMarks : LineRecords.Record Site → List (Bool × Site)
  | .empty => []
  | .first u => [(false,u)]
  | .second v => [(true,v)]
  | .both u v => [(false,u),(true,v)]

theorem mark_scale (n : ℕ) (F : LineRecords.Record Site) :
    (1/(n:ℚ))^(recordMarks F).length = 1/(n:ℚ)^recordSize F := by
  cases F <;> simp [recordMarks,recordSize,one_div]

end NoFourCircle.ThirdLayer.MergedRootLines
