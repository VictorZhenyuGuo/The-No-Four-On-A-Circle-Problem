import NoFourOnACircleV3_2_MovingOuterBudget
import NoFourOnACircleV3_2_TableProfileWitness

/-! # A bounded cell cover depending only on the two roots and prescribed pins -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy MomentVacancy
open PaperScale FrozenLine FrozenLine.Local TwoColourPopulation RootTestVariance FixedOrder SquareReference LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000

abbrev Masks:={h : Finset Corner // h.Nonempty}
abbrev CoverIndex {r} (p q : Site) (U V : Finset (Index r)) (pins : Finset Site) :=
  Masks×(Corner→Option (Slots p q U V))×(Corner→anchorPool p q pins)

def toMovingCell {r n p q U V pins} (idx : @CoverIndex r p q U V pins) : MovingCell n where
  cells:=tableCells idx.2.1
  holes:=idx.1.val
  fixed:=fun k=>point (idx.2.2 k).val
  nonempty:=idx.1.prop
  short:=fun k _=>short_cells idx.2.1 k

def inventoryCells {r} (n : ℕ) (p q : Site) (U V : Finset (Index r)) (pins : Finset Site) : List (MovingCell n) :=
  (Finset.univ : Finset (CoverIndex p q U V pins)).toList.map toMovingCell

theorem inventory_length {r} (n : ℕ) (p q : Site) (U V : Finset (Index r)) (pins : Finset Site) :
    (inventoryCells n p q U V pins).length≤16*((Fintype.card (Slots p q U V)+1)^4*(pins.card+2)^4) :=by
  have mask : Fintype.card Masks≤16:=(Fintype.card_le_of_injective (fun h : Masks=>h.val) Subtype.val_injective).trans (by rw [Fintype.card_finset,show Fintype.card Corner=4 by decide];decide : Fintype.card (Finset Corner)≤16)
  simp only [inventoryCells,List.length_map,Finset.length_toList,Finset.card_univ,CoverIndex,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_coe]
  norm_num only [Fintype.card_bool,Nat.reduceMul]
  exact Nat.mul_le_mul mask (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (anchor_size p q pins) _))

theorem inventory_found {r n p q U V} (P F : @Table r n p q U V) (holes : Finset Corner) (addr : Corner→Option (Slots p q U V))
    (anchor : Corner→Site) (non : holes.Nonempty) (h : ∀k,anchor k∈anchorPool p q (desired (demands n p q U V P)))
    (hit : profileHit P F holes addr anchor) : let D:=demands n p q U V P
    ∃C∈inventoryCells n p q U V (desired D),C.found (desired D) (needed D F) :=by
  intro D
  let idx : CoverIndex p q U V (desired D):=(⟨holes,non⟩,addr,fun k=>⟨anchor k,h k⟩)
  exact ⟨toMovingCell idx,List.mem_map.mpr ⟨idx,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,hit⟩

end
end NoFourCircle.ThirdLayer.MergedRootLines
