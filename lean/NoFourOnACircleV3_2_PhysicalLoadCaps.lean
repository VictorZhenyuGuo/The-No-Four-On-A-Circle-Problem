import NoFourOnACircleV3_2_AxisLoadCap
import NoFourOnACircleV3_2_ObservedExcess
/-! # Unconditional load caps of the graph used in the final sampler -/
namespace NoFourCircle.ThirdGraph
open FirstDirections FirstSource FirstLineGraph SecondGraph PaperScale TwoColourPopulation ThirdLayer
open ThirdLayer.MergedRootLines ThirdLayer.SquareReference ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
noncomputable section

theorem square_load_caps {c n} (E : Construction c n) (w:MomentPaperWindow E) : LoadCaps E (2/(n:ℚ)):=by
  have n0:(0:ℚ)<n:=by exact_mod_cast E.positive
  have unit:2/(n:ℚ)≤1:=(div_le_one n0).mpr (by exact_mod_cast ((by decide : 2≤3).trans (at_least_three E)))
  have bound (v:ℚ):min 1 v+2/(n:ℚ)≤2:=by linarith only [min_le_left (1:ℚ) v,unit]
  constructor
  · intro i p F feasible
    have h:=line_capacity E w (direction (R n) i) (coordinates p) (List.get_mem (inventory (R n)) i) F feasible.1
    apply le_min (h.trans (bound _))
    simpa only [coeff,slot,Equiv.symm_apply_apply,if_pos rfl] using h
  · intro i s _ _ _
    have h:=axis_capacity E w i s
    apply le_min (h.trans (bound _))
    simpa only [coeff,slot,Equiv.symm_apply_apply,Fin.isValue,Fin.reduceEq,if_false] using h

end
end NoFourCircle.ThirdGraph
