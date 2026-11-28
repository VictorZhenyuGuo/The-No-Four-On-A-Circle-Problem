import NoFourOnACircleV3_2_WeightedPairIdentity
import NoFourOnACircleV3_2_CutoffPolynomial
/-! # Two-root Bonferroni truncation under the physical law -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph
open RootTestGeometry JointPattern.Grid PaperScale SecondGeometry FirstDirections RowConditional SecondGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The polynomial for a reflected root with only the selected directions
expanded. The remaining slots will be tested by inclusion–exclusion. -/
def keptRoot (m : Model) (n : ℕ) (e : Chord) (keep : Direction→Bool) : Poly :=
  times (mon ∅ ∅ ((2*m.G e.1)⁻¹))
    (times (oldPoly e.2) (times (recordPoly {e.1} .empty) (lineProduct m (grid n) e.1 (m.dirs.filter keep))))

theorem kept_degree (m : Model) (n : ℕ) (e : Chord) (keep : Direction→Bool) :
    bounded (keptRoot m n e keep) (4+6*(m.dirs.filter keep).length) := by
  have two:=old_degree e.2
  have bound:=times_degree (scalar_degree ((2*m.G e.1)⁻¹))
    (times_degree two (times_degree (record_degree {e.1} .empty) (line_product_degree m (grid n) e.1 (m.dirs.filter keep))))
  simpa only [zero_add,←Nat.add_assoc] using bound

theorem rem_dir (p : ThirdLayer.Site) (k : Direction→Bool) (ds : List Direction) :
    ∀t∈remainingSlots p k ds,t.dir∈ds := by
  intro t ht
  obtain ⟨d,hd,h⟩:=List.mem_flatMap.mp ht
  cases q : k d with
  | true => simp [q] at h
  | false =>
    simp only [q,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact hd

structure History (n : ℕ) (m : Model) (S T : List ThirdLayer.Site) : Prop where
  first : ∀x∈S,x∈grid n
  second : ∀x∈T,x∈grid n
  axes : ∀a,∀e∈reflectedPairs (grid n) m.heavy a,∀f∈reflectedPairs (grid n) m.heavy a,
    e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f
  line₁ : ∀p,∀d∈m.dirs,∀u∈S,aligned d p u=true→∀v∈S,aligned d p v=true→u=v
  line₂ : ∀p,∀d∈m.dirs,∀u∈T,aligned d p u=true→∀v∈T,aligned d p v=true→u=v

theorem physical_history {n : ℕ} (E : Experiment n) (m : Model) (dm : m.dirs=inventory (R n))
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true) (j : E.law.Ω) :
    History n m (E.first j) (E.second j) := by
  have h:=joint_support E.window E.nonempty E.prior E.height E.threshold E.height_pos E.degree_lo E.degree_hi support j
  have mem (d : Direction) (hd : d∈m.dirs) : d∈angleSet n := List.mem_toFinset.mpr (dm ▸ hd)
  refine ⟨first_in_grid E (on_board E support) j,second_in_grid E j,?_,
    fun p d hd=>actual_line_unique _ h.2.1 d (mem d hd) p,fun p d hd=>actual_line_unique _ h.2.2.1 d (mem d hd) p⟩
  rw [heavy_eq m dm]
  exact all_axes_unique E support j

theorem split_reflection {n : ℕ} {m : Model} {S T : List ThirdLayer.Site} (h : History n m S T)
    (e : Chord) (k : Direction→Bool) (full : ∀d∈m.dirs,k d=false→special d=false) :
    eval S T (reflectedRootPoly m n e)=eval S T (keptRoot m n e k)*noObstructions (grid n) m.heavy S T (remainingSlots e.1 k m.dirs) := by
  unfold reflectedRootPoly keptRoot
  simp only [eval_times]
  rw [split_line_product m (grid n) e.1 S T h.first h.second h.axes k m.dirs full (h.line₁ e.1) (h.line₂ e.1)]
  ring

def pairSlots (m : Model) (e f : Chord) (u v : Direction→Bool) :=
  remainingSlots e.1 u m.dirs++remainingSlots f.1 v m.dirs

/-- Genuine physical termwise Bonferroni estimate for the square of one
axis load. Equal roots, equal partners and shared ordinary probes are allowed. -/
theorem root_pair_cutoff {n : ℕ} (E : Experiment n) (m : Model) (dm : m.dirs=inventory (R n))
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true) (a : Axis)
    (e f : Chord) (he : e∈reflectedPairs (grid n) m.heavy a) (hf : f∈reflectedPairs (grid n) m.heavy a)
    (u v : Direction→Bool) (keep₁ : ∀d∈m.dirs,u d=false→special d=false) (keep₂ : ∀d∈m.dirs,v d=false→special d=false)
    (k : ℕ) (j : E.law.Ω) :
    let P:=times (keptRoot m n e u) (keptRoot m n f v)
    let J:=pairSlots m e f u v
    let S:=E.first j
    let T:=E.second j
    |summand m a S T e*summand m a S T f-eval S T (truncPoly (grid n) m.heavy P J k)|≤
      |eval S T (orderPoly (grid n) m.heavy P J k)| := by
  intro P J S T
  have h:=physical_history E m dm support j
  have binary (t) (ht : t∈J) : obstruction (grid n) m.heavy S T t=0 ∨ obstruction (grid n) m.heavy S T t=1 := by
    have d : t.dir∈m.dirs := (List.mem_append.mp ht).elim (rem_dir _ _ _ t) (rem_dir _ _ _ t)
    apply obstruction_zero_or_one
    · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.first | exact h.second
    · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.line₁ _ _ d | exact h.line₂ _ _ d
  have eq : summand m a S T e*summand m a S T f=eval S T P*noObstructions (grid n) m.heavy S T J := by
    rw [actual_root_term E m dm support a e he j,actual_root_term E m dm support a f hf j,
      split_reflection h e u keep₁,split_reflection h f v keep₂]
    simp only [P,eval_times,J,pairSlots,noObstructions,List.map_append,List.prod_append]
    ring
  rw [eq]
  exact cutoff_error_signed _ _ _ _ _ _ _ h.first h.second h.axes binary

/-- Taking the expectation of the truncation on the genuine two-stage
population yields the conditional cylinder polynomial from Section 3. -/
theorem physical_pair_truncation {n : ℕ} (E : Experiment n) (m : Model) (dm : m.dirs=inventory (R n))
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true) (a : Axis)
    (e f : Chord) (he : e∈reflectedPairs (grid n) m.heavy a) (hf : f∈reflectedPairs (grid n) m.heavy a)
    (u v : Direction→Bool) (keep₁ : ∀d∈m.dirs,u d=false→special d=false) (keep₂ : ∀d∈m.dirs,v d=false→special d=false)
    (k : ℕ) :
    let P:=times (keptRoot m n e u) (keptRoot m n f v)
    let J:=pairSlots m e f u v
    |(∑j∈E.atoms,E.law.mass j*(summand m a (E.first j) (E.second j) e*summand m a (E.first j) (E.second j) f))
      -predicted (truncPoly (grid n) m.heavy P J k) (conditionalCylinder E)|≤
      ∑j∈E.atoms,E.law.mass j*|eval (E.first j) (E.second j) (orderPoly (grid n) m.heavy P J k)| := by
  intro P J
  rw [←polynomial_joint_mean,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [←mul_sub,abs_mul,abs_of_nonneg (E.law.nonneg j)]
  exact mul_le_mul_of_nonneg_left (root_pair_cutoff E m dm support a e f he hf u v keep₁ keep₂ k j) (E.law.nonneg j)

/-- Only the retained direction count and the truncation order contribute
to the rank of the true two-root polynomials. -/
theorem pair_truncation_rank (n : ℕ) (m : Model) (e f : Chord) (u v : Direction→Bool) (k : ℕ) :
    let r:=8+6*((m.dirs.filter u).length+(m.dirs.filter v).length)+3*k
    let P:=times (keptRoot m n e u) (keptRoot m n f v)
    let J:=pairSlots m e f u v
    bounded (truncPoly (grid n) m.heavy P J k) r ∧ bounded (orderPoly (grid n) m.heavy P J k) r := by
  intro r P J
  have pair:=times_degree (kept_degree m n e u) (kept_degree m n f v)
  have size : bounded P (8+6*((m.dirs.filter u).length+(m.dirs.filter v).length)) := by
    intro t ht
    have val:=pair t ht
    omega
  exact ⟨trunc_degree _ _ P _ size J k,order_degree _ _ P _ size J k⟩

/-- Keep the four special directions and the forced chord direction. -/
def keepForced (b d : Direction) := special d || decide (d=b)

theorem keepForced_full (b d : Direction) (no : keepForced b d=false) : special d=false := by
  simp only [keepForced,Bool.or_eq_false_iff] at no
  exact no.1

theorem kept_count (r : ℕ) (b : Direction) : ((inventory r).filter (keepForced b)).length≤5 := by
  have nd : (inventory r).Nodup := Finset.nodup_toList _
  rw [←List.toFinset_card_of_nodup (nd.filter (keepForced b))]
  have inside : ((inventory r).filter (keepForced b)).toFinset⊆insert b (FirstDirections.heavy 1) := by
    intro d hd
    obtain ⟨old,kept⟩:=List.mem_filter.mp (List.mem_toFinset.mp hd)
    have hm:=Finset.mem_toList.mp old
    have branches : special d=true ∨ d=b := by simpa [keepForced] using kept
    rcases branches with sp|eq
    · apply Finset.mem_insert_of_mem
      have level:=of_decide_eq_true sp
      have ide : FirstLineGraph.height d=1 := level
      exact Finset.mem_filter.mpr ⟨(FirstDirections.mem_box 1 d).mpr ide.le,(Finset.mem_filter.mp hm).2⟩
    · exact Finset.mem_insert.mpr (Or.inl eq)
  apply (Finset.card_le_card inside).trans
  have four : (FirstDirections.heavy 1).card=4 := by decide
  exact (Finset.card_insert_le ..).trans (by omega)

/-- An explicit absolute constant valid for two roots at the original
inventory of heavy directions, with the forced reflection line retained. -/
theorem paper_pair_rank {n : ℕ} (m : Model) (dm : m.dirs=inventory (R n)) (e f : Chord) (b d : Direction) (k : ℕ) :
    let P:=times (keptRoot m n e (keepForced b)) (keptRoot m n f (keepForced d))
    let J:=pairSlots m e f (keepForced b) (keepForced d)
    bounded (truncPoly (grid n) m.heavy P J k) (68+3*k) ∧
      bounded (orderPoly (grid n) m.heavy P J k) (68+3*k) := by
  obtain ⟨l,r⟩:=pair_truncation_rank n m e f (keepForced b) (keepForced d) k
  have l₁ : (m.dirs.filter (keepForced b)).length≤5 := dm ▸ kept_count (R n) b
  have l₂ : (m.dirs.filter (keepForced d)).length≤5 := dm ▸ kept_count (R n) d
  constructor
  · intro t ht;have h:=l t ht;omega
  · intro t ht;have h:=r t ht;omega

end
end NoFourCircle.ThirdLayer.PopulationTransfer
