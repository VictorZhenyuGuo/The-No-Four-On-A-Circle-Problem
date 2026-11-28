import NoFourOnACircleV3_2_RowIntegral
import NoFourOnACircleV3_3_HostThirdUnionSpread
import NoFourOnACircleV3_3_HostOrdinaryOldSpread

/-! # Exact physical expectation associated with the marked recurrence -/
namespace NoFourCircle.ThirdLayer.HostThirdSpread
open ThirdSpread HostMergedRootLines TwoColourPopulation PaperScale SquareReference TwoAxisRoots FixedOrder AxisVacancy PopulationTransfer JointPattern JointPattern.History
noncomputable section
attribute [local instance] Classical.propDecidable

export ThirdSpread (Row Row.slot Row.value norm_eval list_value)

theorem norm_integral {c n host} (E : HostPopulation.Construction c n host) (hn : 0<(n:ℚ)) (A : Finset Site) (rows : List Row) :
    markedNorm n (marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E)) A rows=
    (n:ℚ)^A.card*∑j∈(HostTransfer.atoms E),E.population.mass j*event (HostTransfer.oldUnion E j) A*(rows.map (fun r=>r.value (HostTransfer.oldUnion E j))).prod:=by
  rw [norm_eval n hn,joint_weight]
  simp_rw [list_value]

theorem finite_old_bases {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (rank : 20≤R n)
    (C : ℚ) (c4 : 4≤C) (cw : 2*SecondGraph.W E.H≤C) :
    let prob:=marginal (HostTransfer.atoms E) E.population.mass (HostTransfer.oldUnion E)
    (∀A : Finset Site,A.card≤20→(n:ℚ)^A.card*prob A≤C^(A.card+1)) ∧
    ∀A : Finset Site,A.card≤20→nonSpecial A→(n:ℚ)^A.card*prob A≤2^(A.card+1):=by
  intro prob
  have hn : 0<(n:ℚ):=by exact_mod_cast E.positive
  have scale (b t v : ℚ) (s : ℕ) (h : v≤t*(b/(n:ℚ))^s) : (n:ℚ)^s*v≤b^s*t:=by
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg hn.le _)).trans_eq
    rw [div_pow];field_simp
  constructor
  · intro A size
    apply (scale _ _ _ _ (old_spread_twenty E w A (by omega))).trans
    rw [pow_succ]
    have pos : 0≤2*SecondGraph.W E.H:=by unfold SecondGraph.W;positivity
    exact mul_le_mul (pow_le_pow_left₀ pos cw A.card) c4 (by norm_num) (pow_nonneg (pos.trans cw) _)
  · intro A size safe
    exact (scale _ _ _ _ (old_regular E law w rank A size safe)).trans_eq (pow_succ (2:ℚ) A.card).symm

end
end NoFourCircle.ThirdLayer.HostThirdSpread
