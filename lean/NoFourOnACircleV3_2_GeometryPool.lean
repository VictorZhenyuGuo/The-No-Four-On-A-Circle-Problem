import NoFourOnACircleV3_2_ChordProfiles
import NoFourOnACircleV3_2_LineDiagonal
import NoFourOnACircleV3_2_ReferenceProjection
import NoFourOnACircleV3_2_RecordWitnesses

namespace NoFourCircle.FrozenLine.Local
structure Family (n : ℕ) (T : Finset ThirdLayer.Site) where
  grade : ℕ
  low : 1≤grade
  high : grade≤4
  witnesses : Finset (Finset ThirdLayer.Site)
  proper : ∀w∈witnesses,Disjoint T w ∧ w.card=grade
  bound : witnesses.card≤n^(grade-1)

end NoFourCircle.FrozenLine.Local
