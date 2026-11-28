import NoFourOnACircleV3_3_HostHistory

/-! # Two-root Bonferroni truncation for the actual host population -/
namespace NoFourCircle.HostTransfer
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder
open HostPopulation TwoColourPopulation FirstSource FirstDirections FirstLineGraph PaperScale SecondGeometry SecondGraph
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem root_pair_cutoff {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n))
    (a : Axis)
    (e f : Chord) (he : e∈reflectedPairs (grid n) m.heavy a) (hf : f∈reflectedPairs (grid n) m.heavy a)
    (u v : Direction→Bool) (keep₁ : ∀d∈m.dirs,u d=false→special d=false) (keep₂ : ∀d∈m.dirs,v d=false→special d=false)
    (k : ℕ) (j : E.population.Ω) :
    let P:=times (keptRoot m n e u) (keptRoot m n f v)
    let J:=pairSlots m e f u v
    let S:=(first E) j
    let T:=(second E) j
    |summand m a S T e*summand m a S T f-eval S T (truncPoly (grid n) m.heavy P J k)|≤
      |eval S T (orderPoly (grid n) m.heavy P J k)| := by
  intro P J S T
  have h:=physical_history E m dm j
  have binary (t) (ht : t∈J) : obstruction (grid n) m.heavy S T t=0 ∨ obstruction (grid n) m.heavy S T t=1 := by
    have d : t.dir∈m.dirs := (List.mem_append.mp ht).elim (rem_dir _ _ _ t) (rem_dir _ _ _ t)
    apply obstruction_zero_or_one
    · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.first | exact h.second
    · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.line₁ _ _ d | exact h.line₂ _ _ d
  have eq : summand m a S T e*summand m a S T f=eval S T P*noObstructions (grid n) m.heavy S T J := by
    rw [actual_root_term E m dm a e he j,actual_root_term E m dm a f hf j,
      split_reflection h e u keep₁,split_reflection h f v keep₂]
    simp only [P,eval_times,J,pairSlots,noObstructions,List.map_append,List.prod_append]
    ring
  rw [eq]
  exact cutoff_error_signed _ _ _ _ _ _ _ h.first h.second h.axes binary

/-- Taking the expectation of the truncation on the genuine two-stage
population yields the conditional cylinder polynomial from Section 3. -/
theorem physical_pair_truncation {c n host} (E : HostPopulation.Construction c n host) (m : Model) (dm : m.dirs=inventory (R n))
    (a : Axis)
    (e f : Chord) (he : e∈reflectedPairs (grid n) m.heavy a) (hf : f∈reflectedPairs (grid n) m.heavy a)
    (u v : Direction→Bool) (keep₁ : ∀d∈m.dirs,u d=false→special d=false) (keep₂ : ∀d∈m.dirs,v d=false→special d=false)
    (k : ℕ) :
    let P:=times (keptRoot m n e u) (keptRoot m n f v)
    let J:=pairSlots m e f u v
    |(∑j∈(atoms E),E.population.mass j*(summand m a ((first E) j) ((second E) j) e*summand m a ((first E) j) ((second E) j) f))
      -predicted (truncPoly (grid n) m.heavy P J k) (cylinder E)|≤
      ∑j∈(atoms E),E.population.mass j*|eval ((first E) j) ((second E) j) (orderPoly (grid n) m.heavy P J k)| := by
  intro P J
  rw [←polynomial_joint_mean,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_sub,abs_mul,abs_of_nonneg (E.population.nonneg j)]
  exact mul_le_mul_of_nonneg_left (root_pair_cutoff E m dm a e f he hf u v keep₁ keep₂ k j) (E.population.nonneg j)


theorem conditional_to_leading {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (P : Poly) (t : ℕ)
    (bound : bounded P t) (small : t≤R n) :
    ((|predicted P (cylinder E)-predicted P (leading n host E.α E.β E.H)|:ℚ):ℝ)≤
      envelope n E.H t*(cost P n:ℝ) := by
  apply signed_error
  intro z hz
  exact physical_leading E law z.first z.second (bound z hz) small

theorem leading_pair_truncation {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (m : Model)
    (dm : m.dirs=inventory (R n)) (a : Axis) (e f : Chord)
    (he : e∈reflectedPairs (grid n) m.heavy a) (hf : f∈reflectedPairs (grid n) m.heavy a)
    (b d : Direction) (k : ℕ) (rk : 68+3*k≤R n) :
    let u:=keepForced b
    let v:=keepForced d
    let J:=pairSlots m e f u v
    let P:=truncPoly (grid n) m.heavy (times (keptRoot m n e u) (keptRoot m n f v)) J k
    let A:=orderPoly (grid n) m.heavy (times (absoluteRoot m n e u) (absoluteRoot m n f v)) J k
    let L:=leading n host E.α E.β E.H
    let Z:=∑j∈(atoms E),E.population.mass j*(summand m a ((first E) j) ((second E) j) e*summand m a ((first E) j) ((second E) j) f)
    ((|Z-predicted P L|:ℚ):ℝ)≤(predicted A L:ℝ)+envelope n E.H (68+3*k)*((cost P n:ℝ)+(cost A n:ℝ)) := by
  intro u v J P A L Z
  let B:=cylinder E
  have l₁ : (m.dirs.filter u).length≤5 := dm ▸ kept_count (R n) b
  have l₂ : (m.dirs.filter v).length≤5 := dm ▸ kept_count (R n) d
  have pSize : bounded P (68+3*k) := (paper_pair_rank m dm e f b d k).1
  have aSize : bounded A (68+3*k) := by
    have both:=times_degree (absolute_degree m n e u) (absolute_degree m n f v)
    intro z hz
    have val:=order_degree (grid n) m.heavy _ _ both J k z hz
    omega
  have ht:=physical_pair_truncation E m dm a e f he hf u v (fun x _=>keepForced_full b x) (fun x _=>keepForced_full d x) k
  change |Z-predicted P B|≤_ at ht
  have rewriteTail : (∑j∈(atoms E),E.population.mass j*|eval ((first E) j) ((second E) j)
      (orderPoly (grid n) m.heavy (times (keptRoot m n e u) (keptRoot m n f v)) J k)|)=predicted A B := by
    rw [←polynomial_joint_mean]
    apply Finset.sum_congr rfl
    intro j _
    rw [next_absolute (physical_history E m dm j) e f u v k]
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
end NoFourCircle.HostTransfer
