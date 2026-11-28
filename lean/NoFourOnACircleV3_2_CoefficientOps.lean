import NoFourOnACircleV3_2_SpecialRecords
import NoFourOnACircleV3_2_OrderBudget
/-! # Absolute coefficient estimates with a prescribed polynomial continuation -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open TwoAxisRoots AxisVacancy
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem mul_assoc_monomial (x y z : Monomial) : mulMon (mulMon x y) z=mulMon x (mulMon y z) := by
  simp [mulMon,Finset.union_assoc,mul_assoc]

theorem times_assoc (P Q U : Poly) : times (times P Q) U=times P (times Q U) := by
  have app (x y : Monomial) : mulMon (mulMon x y)=fun z=>mulMon x (mulMon y z) := funext (mul_assoc_monomial x y)
  simp [times,List.flatMap_assoc,List.flatMap_map,List.map_flatMap,Function.comp_def,app]

def rightCash (n : ℕ) (P : Poly) (x : Monomial) := listWeight P (fun y=>cash n (mulMon y x))

theorem insert_cash (n : ℕ) (P Q : Poly) : cost (times P Q) n=listWeight Q (rightCash n P) := by
  change listWeight (P.flatMap (fun t=>Q.map (mulMon t))) (cash n)=_
  rw [distribute]
  have h (t) : listWeight (Q.map (mulMon t)) (cash n)=listWeight Q (fun q=>cash n (mulMon t q)) := by
    simp [listWeight,Function.comp_def]
  simp_rw [h]
  exact swap_lists _ _ _

theorem cash_estimate (n : ℕ) (P Q : Poly) (C : ℚ) (each : ∀ t∈Q,rightCash n P t≤C*cash n t) :
    cost (times P Q) n≤C*cost Q n := by
  rw [insert_cash]
  change _≤C*listWeight Q (cash n)
  rw [←factor_list]
  exact list_mono _ _ _ each

theorem scalar_cash (n : ℕ) (c : ℚ) (Q : Poly) : cost (times (mon ∅ ∅ c) Q) n=|c| * cost Q n := by
  rw [insert_cash]
  change _=|c| * listWeight Q (cash n)
  rw [←factor_list]
  apply congrArg (listWeight Q)
  funext t
  simp [rightCash,mon,listWeight,cash,mulMon,charge,abs_mul,mul_div_assoc]

theorem read_vacancy_cost (n : ℕ) (np : 0<n) (hb : Site→Site→Bool) (a : Axis) (Q : Poly) (r : ℕ) (size : bounded Q r) :
    cost (times (vacancyPoly (grid n) hb a) Q) n≤((r:ℚ)+2)*cost Q n := by
  apply cash_estimate
  intro t ht
  let b:=1/(n:ℚ)
  have self : cash n t=|t.coeff| * b^(charge t) := by simp [cash,b,div_eq_mul_inv]
  have entry (e : Chord) : cash n (mulMon ⟨{e.1},{e.2},-(1:ℚ)⟩ t)=
      |t.coeff| * b^((insert e.1 t.first).card+(insert e.2 t.second).card) := by
    simp [cash,mulMon,charge,b,div_eq_mul_inv]
  have read : rightCash n (vacancyPoly (grid n) hb a) t=cash n t+
      |t.coeff| * (∑e∈reflectedPairs (grid n) hb a,b^((insert e.1 t.first).card+(insert e.2 t.second).card)) := by
    simp only [rightCash,vacancyPoly,mon,neg,occupancyPoly,listWeight,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,entry]
    rw [←List.sum_toFinset _ (reflectedPairs _ _ _).nodup_toList,Finset.toList_toFinset,Finset.mul_sum]
    congr 1
    simp [cash,mulMon,charge]
  rw [read,self]
  have upper:=mul_le_mul_of_nonneg_left (reflection_cost n np hb a t.first t.second) (abs_nonneg t.coeff)
  change |t.coeff| * (_)≤|t.coeff| * ((1+(t.first.card:ℚ)+t.second.card)*b^(charge t)) at upper
  have card : (t.first.card:ℚ)+t.second.card≤r := by exact_mod_cast size t ht
  have nonneg : 0≤|t.coeff| * b^(charge t) := by positivity
  nlinarith only [upper,mul_le_mul_of_nonneg_right card nonneg]

theorem read_gate_cost (n : ℕ) (np : 0<n) (hb : Site→Site→Bool) (A : List Axis) (Q : Poly) (r K : ℕ)
    (size : bounded Q r) (limit : r+2*A.length≤K) :
    cost (gatePoly (grid n) hb A Q) n≤((K:ℚ)+2)^A.length*cost Q n := by
  induction A with
  | nil => simp [gatePoly]
  | cons a A ih =>
    have old:=ih (by simp only [List.length_cons] at limit;omega)
    have ins:=read_vacancy_cost n np hb a _ _ (gate_degree (grid n) hb A Q r size)
    have bound : ((r+2*A.length:ℕ):ℚ)+2≤(K:ℚ)+2 := by
      exact_mod_cast (show r+2*A.length+2≤K+2 by simp only [List.length_cons] at limit;omega)
    have merged:=ins.trans ((mul_le_mul_of_nonneg_right bound (budget_nonneg _ n)).trans
      (mul_le_mul_of_nonneg_left old (by positivity)))
    exact merged.trans_eq (by simp [pow_succ];ring)

end
end NoFourCircle.ThirdLayer.FixedOrder
