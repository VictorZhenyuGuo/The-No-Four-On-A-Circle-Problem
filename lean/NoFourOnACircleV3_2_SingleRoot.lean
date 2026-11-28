import NoFourOnACircleV3_2_FrozenSourceCost
/-! # The three physical one-root experiments at a common finite cutoff -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

inductive RootCondition
  | free
  | record (base : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site)
  | old (u : ThirdLayer.Site)

def RootCondition.seed (cond : RootCondition) (n : ℕ) (b : Direction) : Poly :=
  match cond with
  | .free=>mon ∅ ∅ 1
  | .record x F=>recordPoly ((grid n).filter (fun y=>aligned b x y=true)) F
  | .old u=>oldPoly u

def RootCondition.size : RootCondition→ℕ
  | .free=>0
  | .record _ F=>recordSize F
  | .old _=>1

def RootCondition.support (cond : RootCondition) (n : ℕ) (b : Direction) : Prop :=
  match cond with
  | .record x F=>supportedRecord ((grid n).filter (fun y=>aligned b x y=true)) F
  | _=>True

def RootCondition.event (cond : RootCondition) (b : Direction) (S T : List ThirdLayer.Site) : Prop :=
  match cond with
  | .free=>True
  | .record x F=>actualRecord b x S T=F
  | .old u=>u∈S++T

def singleBase (m : Model) (n : ℕ) (p : ThirdLayer.Site) (b : Direction) (v : RootCondition) (absolute : Bool) : Poly :=
  times (selectedFree m n p b absolute) (v.seed n b)

def singlePoly (m : Model) (n : ℕ) (p : ThirdLayer.Site) (b : Direction) (v : RootCondition) (k : ℕ) (next : Bool) : Poly :=
  let P:=singleBase m n p b v next
  let J:=remainingSlots p (keepForced b) m.dirs
  if next then orderPoly (grid n) m.heavy P J k else truncPoly (grid n) m.heavy P J k

theorem seed_eval {n} {m : Model} {S T : List ThirdLayer.Site} (h : History n m S T) (b : Direction) (hb : b∈m.dirs)
    (v : RootCondition) (ok : v.support n b) :
    eval S T (v.seed n b)=if v.event b S T then 1 else 0 := by
  cases v with
  | free=>simp [RootCondition.seed,RootCondition.event,scalar_eval]
  | record x F=>exact eval_record _ _ _ b x h.first h.second (h.line₁ _ _ hb) (h.line₂ _ _ hb) F ok
  | old u=>rw [RootCondition.seed,old_eval];by_cases h : u∈S++T <;> simp [RootCondition.event,h]

theorem seed_degree (n : ℕ) (b : Direction) (v : RootCondition) : bounded (v.seed n b) 2 := by
  cases v with
  | free=>intro t ht;exact (scalar_degree _ _ ht).trans (by decide)
  | record x F=>exact record_degree _ _
  | old u=>exact old_degree u

theorem seed_budget {c n} (E : Construction c n) (b) (hb : b∈(model E).dirs) (v : RootCondition) :
    cost (v.seed n b) n≤4/(n:ℚ)^v.size := by
  have np : (1:ℚ)≤n:=by exact_mod_cast E.positive
  have n0:=zero_lt_one.trans_le np
  cases v with
  | free=>simp [RootCondition.seed,RootCondition.size,cost,mon,charge]
  | record x F=>exact record_cost_bound _ n E.positive (row_length E x b hb) _
  | old u=>
    change cost (oldPoly u) n≤4/(n:ℚ)^1
    rw [old_cost,pow_one]
    have h : 1/(n:ℚ)^2≤1/(n:ℚ):=by gcongr;nlinarith only [mul_nonneg (sub_nonneg.mpr np) n0.le]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h,inv_nonneg.mpr n0.le]

theorem base_source_degree {c n} (E : Construction c n) (p : ThirdLayer.Site) (b : Direction) (v : RootCondition) (a : Bool) :
    bounded (singleBase (model E) n p b v a) 34 := by
  have sz : bounded (selectedFree (model E) n p b a) 32 := by
    cases a
    · exact (free_degrees (model E) rfl p b).1
    · exact (free_degrees (model E) rfl p b).2
  exact times_degree sz (seed_degree n b v)

theorem single_physical {c n} (E : Construction c n) (b : Direction) (hb : b∈(model E).dirs)
    (v : RootCondition) (ok : v.support n b) (p : ThirdLayer.Site) (k : ℕ) :
    let X:=asExperiment E
    let m:=model E
    let Z:=∑o∈X.atoms,X.law.mass o*(if v.event b (X.first o) (X.second o) then m.actual (X.first o) (X.second o) p else 0)
    let P:=singlePoly m n p b v k
    |Z-predicted (P false) (conditionalCylinder X)|≤predicted (P true) (conditionalCylinder X) := by
  intro X m Z P
  let J:=remainingSlots p (keepForced b) m.dirs
  let B:=singleBase m n p b v
  have each (o : X.law.Ω) :
      let S:=X.first o
      let T:=X.second o
      |(if v.event b S T then m.actual S T p else 0)-eval S T (P false)|≤eval S T (P true) := by
    intro S T
    have h : History n m S T:=physical_history X m rfl E.support o
    have binary (t) (ht : t∈J) : obstruction (grid n) m.heavy S T t=0 ∨ obstruction (grid n) m.heavy S T t=1 := by
      have d:=rem_dir _ _ m.dirs t ht
      apply obstruction_zero_or_one
      · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.first | exact h.second
      · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.line₁ _ _ d | exact h.line₂ _ _ d
    have s:=seed_eval h b hb v ok
    have real : (if v.event b S T then m.actual S T p else 0)=eval S T (B false)*noObstructions (grid n) m.heavy S T J := by
      rw [free_split h p b];simp only [B,singleBase,selectedFree,Bool.false_eq_true,ite_false,eval_times,s]
      split <;> ring
    have pos : eval S T (B true)=|eval S T (B false)| := by
      simp only [B,singleBase,selectedFree,Bool.false_eq_true,ite_false,ite_true,eval_times,s,free_abs h]
      split <;> simp
    rw [real]
    apply (cutoff_error_signed _ _ (B false) J k S T h.first h.second h.axes binary).trans_eq
    change |eval S T (orderPoly (grid n) m.heavy (B false) J k)|=eval S T (orderPoly (grid n) m.heavy (B true) J k)
    rw [order_eval _ _ _ _ _ _ _ h.first h.second h.axes,order_eval _ _ _ _ _ _ _ h.first h.second h.axes,abs_mul,
      elementary_choose _ _ binary,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) _),pos]
  dsimp only [Z]
  rw [←polynomial_joint_mean,←polynomial_joint_mean,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro o _
  rw [←mul_sub,abs_mul,abs_of_nonneg (X.law.nonneg o)]
  exact mul_le_mul_of_nonneg_left (each o) (X.law.nonneg o)

theorem single_leading {c n} (E : Construction c n) (law : PatternLaw E) (b : Direction) (hb : b∈(model E).dirs)
    (v : RootCondition) (ok : v.support n b) (p : ThirdLayer.Site) (k : ℕ) (rank : 68+3*k≤R n) :
    let X:=asExperiment E
    let m:=model E
    let Z:=∑o∈X.atoms,X.law.mass o*(if v.event b (X.first o) (X.second o) then m.actual (X.first o) (X.second o) p else 0)
    let P:=singlePoly m n p b v k
    let L:=PopulationTransfer.leading n E.α E.β E.H
    |(Z:ℝ)-(predicted (P false) L:ℝ)|≤(predicted (P true) L:ℝ)+envelope n E.H (68+3*k)*((cost (P false) n:ℝ)+(cost (P true) n:ℝ)) := by
  intro X m Z P L
  have er (s : Bool): |(predicted (P s) (conditionalCylinder X):ℝ)-(predicted (P s) L:ℝ)|≤envelope n E.H (68+3*k)*(cost (P s) n:ℝ) := by
    have h : bounded (P s) (68+3*k) := by
      have sz : bounded (singleBase m n p b v s) 68:=fun a ha=>(base_source_degree E p b v s a ha).trans (by decide)
      cases s
      · exact trunc_degree _ _ _ _ sz _ _
      · exact order_degree _ _ _ _ sz _ _
    exact_mod_cast conditional_to_leading E law (P s) _ h rank
  have phys:=single_physical E b hb v ok p k
  change |Z-predicted (P false) (conditionalCylinder X)|≤predicted (P true) (conditionalCylinder X) at phys
  have trueC:= (Rat.cast_le (K:=ℝ)).mpr phys
  rw [Rat.cast_abs,Rat.cast_sub] at trueC
  have a:=er false;have r:=er true
  have z:=le_abs_self ((predicted (P true) (conditionalCylinder X):ℝ)-(predicted (P true) L:ℝ))
  have t:=abs_sub_le (Z:ℝ) (predicted (P false) (conditionalCylinder X):ℝ) (predicted (P false) L:ℝ)
  rw [mul_add]
  linarith only [a,r,t,z,trueC]

end
end NoFourCircle.ThirdLayer.SquareReference
