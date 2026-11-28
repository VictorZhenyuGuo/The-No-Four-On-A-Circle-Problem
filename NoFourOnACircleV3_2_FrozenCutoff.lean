import NoFourOnACircleV3_2_CutoffLeading
/-! # Physical two-root line moments with one complete frozen record -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph
open RootTestGeometry JointPattern.Grid PaperScale SecondGeometry FirstDirections RowConditional SecondGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def freeKept (m : Model) (n : ℕ) (p : ThirdLayer.Site) (b : Direction) : Poly :=
  times (mon ∅ ∅ ((2*m.G p)⁻¹)) (times (recordPoly {p} .empty) (lineProduct m (grid n) p (m.dirs.filter (keepForced b))))

def freeAbs (m : Model) (n : ℕ) (p : ThirdLayer.Site) (b : Direction) : Poly :=
  times (mon ∅ ∅ |(2*m.G p)⁻¹|) (times (recordPoly {p} .empty) (absLines m n p (m.dirs.filter (keepForced b))))

theorem free_split {n : ℕ} {m : Model} {S T : List ThirdLayer.Site} (h : History n m S T)
    (p : ThirdLayer.Site) (b : Direction) :
    m.actual S T p=eval S T (freeKept m n p b)*noObstructions (grid n) m.heavy S T (remainingSlots p (keepForced b) m.dirs) := by
  rw [actual_truncated_base m _ _ _ _ h.first h.second h.axes (keepForced b) (fun d _=>keepForced_full b d) (h.line₁ p) (h.line₂ p)]
  simp only [freeKept,eval_times,scalar_eval,eval_singleton_empty,div_eq_mul_inv]
  ring

theorem free_abs {n : ℕ} {m : Model} {S T : List ThirdLayer.Site} (h : History n m S T)
    (p : ThirdLayer.Site) (b : Direction) :
    eval S T (freeAbs m n p b)=|eval S T (freeKept m n p b)| := by
  simp only [freeKept,freeAbs,eval_times,scalar_eval,eval_singleton_empty]
  rw [abs_lines h _ _ (fun d hd=>(List.mem_filter.mp hd).1)]
  split <;> simp [abs_mul]

def frozenBase (n : ℕ) (b : Direction) (p : ThirdLayer.Site) (F : LineRecords.Record ThirdLayer.Site)
    (P Q : Poly) : Poly := times (recordPoly ((grid n).filter (fun x=>aligned b p x=true)) F) (times P Q)

def frozenSlots (m : Model) (b : Direction) (p q : ThirdLayer.Site) :=
  remainingSlots p (keepForced b) m.dirs++remainingSlots q (keepForced b) m.dirs

/-- The shared line event is represented by one factor at both roots.
The identity applies also on the diagonal p=q. -/
theorem frozen_pair_split {n : ℕ} {m : Model} {S T : List ThirdLayer.Site} (h : History n m S T)
    (base p q : ThirdLayer.Site) (b : Direction) (db : b∈m.dirs) (F : LineRecords.Record ThirdLayer.Site)
    (ok : supportedRecord ((grid n).filter (fun x=>aligned b base x=true)) F) :
    (if actualRecord b base S T=F then m.actual S T p*m.actual S T q else 0)=
    eval S T (frozenBase n b base F (freeKept m n p b) (freeKept m n q b))*
      noObstructions (grid n) m.heavy S T (frozenSlots m b p q) := by
  unfold frozenBase
  rw [eval_times,eval_times,eval_record _ _ _ b base h.first h.second (h.line₁ base b db) (h.line₂ base b db) F ok,
    free_split h p b,free_split h q b]
  simp only [frozenSlots,noObstructions,List.map_append,List.prod_append]
  split <;> ring

theorem frozen_pair_abs {n : ℕ} {m : Model} {S T : List ThirdLayer.Site} (h : History n m S T)
    (base p q : ThirdLayer.Site) (b : Direction) (db : b∈m.dirs) (F : LineRecords.Record ThirdLayer.Site)
    (ok : supportedRecord ((grid n).filter (fun x=>aligned b base x=true)) F) :
    eval S T (frozenBase n b base F (freeAbs m n p b) (freeAbs m n q b))=
    |eval S T (frozenBase n b base F (freeKept m n p b) (freeKept m n q b))| := by
  simp only [frozenBase,eval_times,eval_record _ _ _ b base h.first h.second (h.line₁ base b db) (h.line₂ base b db) F ok,
    free_abs h]
  split <;> simp [abs_mul]

/-- A true physical certificate for every pair of roots with the
common complete record prescribed. No conditioning divides by its mass. -/
theorem frozen_pair_cutoff {n : ℕ} (X : Experiment n) (m : Model) (dm : m.dirs=inventory (R n))
    (support : ∀o∈X.prior.outcomes,gridOK n (dirs (R n)) o=true) (base p q : ThirdLayer.Site) (b : Direction)
    (db : b∈m.dirs) (F : LineRecords.Record ThirdLayer.Site) (ok : supportedRecord ((grid n).filter (fun x=>aligned b base x=true)) F) (k : ℕ) :
    let P:=frozenBase n b base F (freeKept m n p b) (freeKept m n q b)
    let A:=frozenBase n b base F (freeAbs m n p b) (freeAbs m n q b)
    let J:=frozenSlots m b p q
    let Z:=∑j∈X.atoms,X.law.mass j*(if actualRecord b base (X.first j) (X.second j)=F then
      m.actual (X.first j) (X.second j) p*m.actual (X.first j) (X.second j) q else 0)
    |Z-predicted (truncPoly (grid n) m.heavy P J k) (conditionalCylinder X)|≤
      predicted (orderPoly (grid n) m.heavy A J k) (conditionalCylinder X) := by
  intro P A J Z
  have each (j : X.law.Ω) :
      let S:=X.first j
      let T:=X.second j
      |(if actualRecord b base S T=F then m.actual S T p*m.actual S T q else 0)-eval S T (truncPoly (grid n) m.heavy P J k)|≤
        eval S T (orderPoly (grid n) m.heavy A J k) := by
    intro S T
    have h:=physical_history X m dm support j
    have binary (t) (ht : t∈J) : obstruction (grid n) m.heavy S T t=0 ∨ obstruction (grid n) m.heavy S T t=1 := by
      have d:t.dir∈m.dirs := (List.mem_append.mp ht).elim (rem_dir _ _ _ t) (rem_dir _ _ _ t)
      apply obstruction_zero_or_one
      · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.first | exact h.second
      · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.line₁ _ _ d | exact h.line₂ _ _ d
    rw [frozen_pair_split h base p q b db F ok]
    apply (cutoff_error_signed _ _ P J k S T h.first h.second h.axes binary).trans_eq
    rw [order_eval _ _ P _ _ _ _ h.first h.second h.axes,order_eval _ _ A _ _ _ _ h.first h.second h.axes,abs_mul,
      elementary_choose _ _ binary,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) _),frozen_pair_abs h base p q b db F ok]
  dsimp only [Z]
  rw [←polynomial_joint_mean,←polynomial_joint_mean,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_sub,abs_mul,abs_of_nonneg (X.law.nonneg j)]
  exact mul_le_mul_of_nonneg_left (each j) (X.law.nonneg j)

theorem free_degrees {n : ℕ} (m : Model) (dm : m.dirs=inventory (R n)) (p : ThirdLayer.Site) (b : Direction) :
    bounded (freeKept m n p b) 32 ∧ bounded (freeAbs m n p b) 32 := by
  have cap : (m.dirs.filter (keepForced b)).length≤5 := dm ▸ kept_count (R n) b
  have left:=times_degree (scalar_degree ((2*m.G p)⁻¹)) (times_degree (record_degree {p} .empty)
    (line_product_degree m (grid n) p (m.dirs.filter (keepForced b))))
  have right:=times_degree (scalar_degree |(2*m.G p)⁻¹|) (times_degree (record_degree {p} .empty)
    (abs_lines_degree m n p (m.dirs.filter (keepForced b))))
  constructor
  · intro t ht;have val:=left t ht;omega
  · intro t ht;have val:=right t ht;omega

theorem frozen_leading {c n} (E : Construction c n) (law : PatternLaw E) (m : Model) (dm : m.dirs=inventory (R n))
    (base p q : ThirdLayer.Site) (b : Direction) (db : b∈m.dirs) (F : LineRecords.Record ThirdLayer.Site)
    (ok : supportedRecord ((grid n).filter (fun x=>aligned b base x=true)) F) (k : ℕ) (rank : 66+3*k≤R n) :
    let X:=asExperiment E
    let J:=frozenSlots m b p q
    let P:=truncPoly (grid n) m.heavy (frozenBase n b base F (freeKept m n p b) (freeKept m n q b)) J k
    let A:=orderPoly (grid n) m.heavy (frozenBase n b base F (freeAbs m n p b) (freeAbs m n q b)) J k
    let L:=leading n E.α E.β E.H
    let Z:=∑j∈X.atoms,X.law.mass j*(if actualRecord b base (X.first j) (X.second j)=F then
      m.actual (X.first j) (X.second j) p*m.actual (X.first j) (X.second j) q else 0)
    ((|Z-predicted P L|:ℚ):ℝ)≤(predicted A L:ℝ)+envelope n E.H (66+3*k)*((cost P n:ℝ)+(cost A n:ℝ)) := by
  intro X J P A L Z
  let B:=conditionalCylinder X
  have size (Y V : Poly) (y : bounded Y 32) (v : bounded V 32) : bounded (frozenBase n b base F Y V) 66 :=
    times_degree (record_degree _ F) (times_degree y v)
  have pSize : bounded P (66+3*k) := trunc_degree _ _ _ _ (size _ _ (free_degrees m dm p b).1 (free_degrees m dm q b).1) J k
  have aSize : bounded A (66+3*k) := order_degree _ _ _ _ (size _ _ (free_degrees m dm p b).2 (free_degrees m dm q b).2) J k
  have t : ((|Z-predicted P B|:ℚ):ℝ)≤(predicted A B:ℝ) := by
    exact_mod_cast (frozen_pair_cutoff X m dm E.support base p q b db F ok k)
  have pe:=conditional_to_leading E law P _ pSize rank
  have ae:=conditional_to_leading E law A _ aSize rank
  change ((|predicted P B-predicted P L|:ℚ):ℝ)≤_ at pe
  change ((|predicted A B-predicted A L|:ℚ):ℝ)≤_ at ae
  have under : ((predicted A B-predicted A L:ℚ):ℝ)≤((|predicted A B-predicted A L|:ℚ):ℝ) := by exact_mod_cast (le_abs_self _)
  have tri : ((|Z-predicted P L|:ℚ):ℝ)≤((|Z-predicted P B|:ℚ):ℝ)+((|predicted P B-predicted P L|:ℚ):ℝ) := by
    exact_mod_cast (abs_sub_le Z (predicted P B) (predicted P L))
  rw [Rat.cast_sub] at under
  linarith only [tri,t,pe,ae,under]

end
end NoFourCircle.ThirdLayer.PopulationTransfer
