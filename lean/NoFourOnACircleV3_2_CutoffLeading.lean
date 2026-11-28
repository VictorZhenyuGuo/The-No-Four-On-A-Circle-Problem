import NoFourOnACircleV3_2_CutoffMoment
import NoFourOnACircleV3_2_PhysicalLeading
/-! # A deterministic finite leading polynomial for the physical two-root cutoff -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph
open RootTestGeometry JointPattern.Grid PaperScale SecondGeometry FirstDirections RowConditional SecondGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def absLines (m : Model) (n : ℕ) (p : ThirdLayer.Site) (ds : List Direction) :=
  ds.foldr (fun d P=>times (fullLinePoly (grid n) m.heavy d p (fun r=>|m.response d p r false none|)) P) (mon ∅ ∅ 1)

theorem abs_lines {n : ℕ} {m : Model} {S T : List ThirdLayer.Site} (h : History n m S T)
    (p : ThirdLayer.Site) (ds : List Direction) (inside : ∀d∈ds,d∈m.dirs) :
    eval S T (absLines m n p ds)=|eval S T (lineProduct m (grid n) p ds)| := by
  induction ds with
  | nil => simp only [absLines,lineProduct,List.foldr_nil,scalar_eval,abs_one]
  | cons d ds ih =>
    have hm:=inside d List.mem_cons_self
    let r:=actualRecord d p S T
    let V:=((axisList p r).map (vacancy m.heavy S T)).prod
    have prodpos (xs : List Axis) : 0≤(xs.map (vacancy m.heavy S T)).prod := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        apply mul_nonneg _ ih
        unfold vacancy
        split <;> norm_num
    have pos : 0≤V := prodpos _
    change eval S T (times _ (absLines m n p ds))=|eval S T (times _ (lineProduct m (grid n) p ds))|
    rw [eval_times,eval_times,ih (fun e he=>inside e (List.mem_cons_of_mem d he)),
      eval_full_line _ _ d p _ _ _ h.first h.second (h.line₁ p d hm) (h.line₂ p d hm) h.axes,
      eval_full_line _ _ d p _ _ _ h.first h.second (h.line₁ p d hm) (h.line₂ p d hm) h.axes]
    change |m.response d p r false none| * V * _=|m.response d p r false none*V*_|
    rw [abs_mul,abs_mul,abs_of_nonneg pos]

def absoluteRoot (m : Model) (n : ℕ) (e : Chord) (keep : Direction→Bool) : Poly :=
  times (mon ∅ ∅ |(2*m.G e.1)⁻¹|)
    (times (oldPoly e.2) (times (recordPoly {e.1} .empty) (absLines m n e.1 (m.dirs.filter keep))))

theorem absolute_root_eval {n : ℕ} {m : Model} {S T : List ThirdLayer.Site} (h : History n m S T) (e : Chord)
    (keep : Direction→Bool) : eval S T (absoluteRoot m n e keep)=|eval S T (keptRoot m n e keep)| := by
  simp only [absoluteRoot,keptRoot,eval_times,scalar_eval,old_eval,eval_singleton_empty]
  rw [abs_lines h _ _ (fun d hd=>(List.mem_filter.mp hd).1)]
  split <;> split <;> simp [abs_mul]

theorem abs_lines_degree (m : Model) (n : ℕ) (p : ThirdLayer.Site) (ds : List Direction) :
    bounded (absLines m n p ds) (6*ds.length) := by
  induction ds with
  | nil => simpa only [absLines,List.foldr_nil,List.length_nil,Nat.mul_zero] using scalar_degree 1
  | cons d ds ih =>
    simpa only [absLines,List.foldr_cons,List.length_cons,Nat.mul_succ,Nat.add_comm] using
      times_degree (full_line_degree (grid n) m.heavy d p (fun r=>|m.response d p r false none|)) ih

theorem absolute_degree (m : Model) (n : ℕ) (e : Chord) (keep : Direction→Bool) :
    bounded (absoluteRoot m n e keep) (4+6*(m.dirs.filter keep).length) := by
  have two:=old_degree e.2
  simpa only [zero_add,←Nat.add_assoc] using times_degree (scalar_degree |(2*m.G e.1)⁻¹|)
    (times_degree two (times_degree (record_degree {e.1} .empty) (abs_lines_degree m n e.1 (m.dirs.filter keep))))

theorem conditional_to_leading {c n} (E : Construction c n) (law : PatternLaw E) (P : Poly) (t : ℕ)
    (bound : bounded P t) (small : t≤R n) :
    ((|predicted P (conditionalCylinder (asExperiment E))-predicted P (leading n E.α E.β E.H)|:ℚ):ℝ)≤
      envelope n E.H t*(cost P n:ℝ) := by
  apply signed_error
  intro z hz
  rw [←all_joint_probabilities]
  exact physical_leading E law z.first z.second (bound z hz) small

theorem next_absolute {n : ℕ} {m : Model} {S T : List ThirdLayer.Site} (h : History n m S T)
    (e f : Chord) (u v : Direction→Bool) (k : ℕ) :
    let P:=times (keptRoot m n e u) (keptRoot m n f v)
    let A:=times (absoluteRoot m n e u) (absoluteRoot m n f v)
    let J:=pairSlots m e f u v
    |eval S T (orderPoly (grid n) m.heavy P J k)|=eval S T (orderPoly (grid n) m.heavy A J k) := by
  intro P A J
  have elem0 (ds : List Test) (r : ℕ)
      (dsOK : ∀t∈ds,t.dir∈m.dirs) : 0≤elementary (obstruction (grid n) m.heavy S T) ds r := by
    rw [elementary_choose]
    · positivity
    · intro t ht
      apply obstruction_zero_or_one
      · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.first | exact h.second
      · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.line₁ _ _ (dsOK t ht) | exact h.line₂ _ _ (dsOK t ht)
  have inc (p : ThirdLayer.Site) (keep : Direction→Bool) (t : Test) (ht : t∈remainingSlots p keep m.dirs) : t.dir∈m.dirs := by
    obtain ⟨d,hd,tag⟩:=List.mem_flatMap.mp ht
    cases q:keep d with
    | true => simp [q] at tag
    | false => simp only [q,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at tag
               rcases tag with rfl|rfl <;> exact hd
  have all (t) (ht : t∈J) := (List.mem_append.mp ht).elim (inc _ _ t) (inc _ _ t)
  rw [order_eval _ _ _ _ _ _ _ h.first h.second h.axes,order_eval _ _ _ _ _ _ _ h.first h.second h.axes,
    abs_mul,abs_of_nonneg (elem0 _ _ all)]
  simp only [P,A,eval_times,absolute_root_eval h,abs_mul]

/-- The physical two-root contribution is bounded entirely by deterministic
leading polynomials and the proven source-law error. No unknown higher
moment occurs on the right. -/
theorem leading_pair_truncation {c n} (E : Construction c n) (law : PatternLaw E) (m : Model)
    (dm : m.dirs=inventory (R n)) (a : Axis) (e f : Chord)
    (he : e∈reflectedPairs (grid n) m.heavy a) (hf : f∈reflectedPairs (grid n) m.heavy a)
    (b d : Direction) (k : ℕ) (rk : 68+3*k≤R n) :
    let X:=asExperiment E
    let u:=keepForced b
    let v:=keepForced d
    let J:=pairSlots m e f u v
    let P:=truncPoly (grid n) m.heavy (times (keptRoot m n e u) (keptRoot m n f v)) J k
    let A:=orderPoly (grid n) m.heavy (times (absoluteRoot m n e u) (absoluteRoot m n f v)) J k
    let L:=leading n E.α E.β E.H
    let Z:=∑j∈X.atoms,X.law.mass j*(summand m a (X.first j) (X.second j) e*summand m a (X.first j) (X.second j) f)
    ((|Z-predicted P L|:ℚ):ℝ)≤(predicted A L:ℝ)+envelope n E.H (68+3*k)*((cost P n:ℝ)+(cost A n:ℝ)) := by
  intro X u v J P A L Z
  let B:=conditionalCylinder X
  have l₁ : (m.dirs.filter u).length≤5 := dm ▸ kept_count (R n) b
  have l₂ : (m.dirs.filter v).length≤5 := dm ▸ kept_count (R n) d
  have pSize : bounded P (68+3*k) := (paper_pair_rank m dm e f b d k).1
  have aSize : bounded A (68+3*k) := by
    have both:=times_degree (absolute_degree m n e u) (absolute_degree m n f v)
    intro z hz
    have val:=order_degree (grid n) m.heavy _ _ both J k z hz
    omega
  have ht:=physical_pair_truncation X m dm E.support a e f he hf u v (fun x _=>keepForced_full b x) (fun x _=>keepForced_full d x) k
  change |Z-predicted P B|≤_ at ht
  have rewriteTail : (∑j∈X.atoms,X.law.mass j*|eval (X.first j) (X.second j)
      (orderPoly (grid n) m.heavy (times (keptRoot m n e u) (keptRoot m n f v)) J k)|)=predicted A B := by
    rw [←polynomial_joint_mean]
    apply Finset.sum_congr rfl
    intro j _
    rw [next_absolute (physical_history X m dm E.support j) e f u v k]
  rw [rewriteTail] at ht
  have t : ((|Z-predicted P B|:ℚ):ℝ)≤(predicted A B:ℝ) := by exact_mod_cast ht
  have p:=conditional_to_leading E law P _ pSize rk
  have h:=conditional_to_leading E law A _ aSize rk
  have ha : ((predicted A B-predicted A L:ℚ):ℝ)≤((|predicted A B-predicted A L|:ℚ):ℝ) := by exact_mod_cast (le_abs_self _)
  have triangle : ((|Z-predicted P L|:ℚ):ℝ)≤((|Z-predicted P B|:ℚ):ℝ)+((|predicted P B-predicted P L|:ℚ):ℝ) := by
    exact_mod_cast (abs_sub_le Z (predicted P B) (predicted P L))
  change ((|predicted P B-predicted P L|:ℚ):ℝ)≤_ at p
  change ((|predicted A B-predicted A L|:ℚ):ℝ)≤_ at h
  rw [Rat.cast_sub] at ha
  linarith only [triangle,t,p,h,ha]

end
end NoFourCircle.ThirdLayer.PopulationTransfer
