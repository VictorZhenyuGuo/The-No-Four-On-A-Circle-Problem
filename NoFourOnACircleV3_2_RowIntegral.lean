import NoFourOnACircleV3_2_MarkedRecursion

/-! # Exact physical expectation associated with the marked recurrence -/
namespace NoFourCircle.ThirdLayer.ThirdSpread
open TwoColourPopulation PaperScale SquareReference TwoAxisRoots FixedOrder AxisVacancy PopulationTransfer JointPattern JointPattern.History
noncomputable section
attribute [local instance] Classical.propDecidable

def Row.slot (r : Row) : Slot Site:=⟨r.carrier,r.cost⟩
def Row.value (r : Row) (D : Finset Site) :=1+∑u∈r.carrier,if u∈D then r.cost u else 0

theorem norm_eval (n : ℕ) (hn : 0<(n:ℚ)) (prob : Finset Site→ℚ) (A : Finset Site) (rows : List Row) :
    markedNorm n prob A rows=(n:ℚ)^A.card*eval prob (rows.map Row.slot) A:=by
  induction rows generalizing A with
  | nil=>rfl
  | cons r rs ih=>
    simp only [markedNorm,List.map_cons,JointPattern.eval,ih,mul_add,Finset.mul_sum,add_right_inj]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h:x∈A
    · rw [if_pos h,Finset.insert_eq_of_mem h,div_one];change _=(n:ℚ)^A.card*(r.cost x*_);ring
    · rw [if_neg h,Finset.card_insert_of_notMem h,pow_succ];change _=(n:ℚ)^A.card*(r.cost x*_);field_simp

theorem list_value (D : Finset Site) (rows : List Row) : JointPattern.weight D (rows.map Row.slot)=(rows.map (fun r=>r.value D)).prod:=by
  induction rows with
  | nil=>rfl
  | cons r rs ih=>
    simp only [List.map_cons,JointPattern.weight,List.prod_cons,ih]
    congr 1
    unfold Row.value
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx:x∈D <;> simp [event,hx,Row.slot]

theorem norm_integral {n} (X : Experiment n) (hn : 0<(n:ℚ)) (A : Finset Site) (rows : List Row) :
    markedNorm n (marginal X.atoms X.law.mass (oldUnion X)) A rows=
    (n:ℚ)^A.card*∑j∈X.atoms,X.law.mass j*event (oldUnion X j) A*(rows.map (fun r=>r.value (oldUnion X j))).prod:=by
  rw [norm_eval n hn,joint_weight]
  simp_rw [list_value]

theorem finite_old_bases {c n} (E : Construction c n) (law : PatternLaw E) (w : MomentPaperWindow E) (rank : 20≤R n)
    (C : ℚ) (c4 : 4≤C) (cw : 2*SecondGraph.W E.H≤C) :
    let X:=asExperiment E
    let prob:=marginal X.atoms X.law.mass (oldUnion X)
    (∀A : Finset Site,A.card≤20→(n:ℚ)^A.card*prob A≤C^(A.card+1)) ∧
    ∀A : Finset Site,A.card≤20→nonSpecial A→(n:ℚ)^A.card*prob A≤2^(A.card+1):=by
  intro X prob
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
end NoFourCircle.ThirdLayer.ThirdSpread
