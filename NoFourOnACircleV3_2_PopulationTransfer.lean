import NoFourOnACircleV3_2_JointPopulation
import NoFourOnACircleV3_2_RecordPoly
/-! # The concrete two-layer law as the input of the signed probe expansions -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open TwoColourPopulation PaperScale SecondGraph SourceMatching RootTestVariance RowConditional
open FirstSource TwoAxisRoots FirstLineGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

structure Experiment (n : ℕ) where
  window : Window n
  nonempty : 1≤n
  prior : FiniteLaw GridPoint
  height : ℚ
  threshold : ℚ
  height_pos : 2<height
  degree_lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n height threshold:ℝ)
  degree_hi : (D₂ n height threshold:ℝ)≤2*n

def Experiment.law {n} (E : Experiment n) :=
  joint E.window E.nonempty E.prior E.height E.threshold E.height_pos E.degree_lo E.degree_hi

def loc (x : GridPoint) : ThirdLayer.Site := (x.x,x.y)

def Experiment.first {n} (E : Experiment n) (i : E.law.Ω) : List ThirdLayer.Site := (E.law.outcome i).1.map loc
def Experiment.second {n} (E : Experiment n) (i : E.law.Ω) : List ThirdLayer.Site := (E.law.outcome i).2.map loc

def Experiment.val {n} (E : Experiment n) (o : List GridPoint) (Q : List (FirstLineGraph.Site n)) :=
  actualProb E.window E.nonempty (oldSites n o) E.height E.threshold E.height_pos E.degree_lo E.degree_hi Q

def Experiment.atoms {n} (E : Experiment n) : Finset E.law.Ω := Finset.univ.filter (fun i=>0<E.law.mass i)

private theorem occurs_sites (g : List GridPoint) (I : Finset ThirdLayer.Site) :
    occurs (I.toList.map point) g=(if ∀x∈I,x∈g.map loc then 1 else 0) := by
  have mem (x : ThirdLayer.Site) : point x∈g ↔ x∈g.map loc := by
    constructor
    · intro h;exact List.mem_map.mpr ⟨point x,h,rfl⟩
    · rintro h;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h;exact hp
  simp [occurs,mem]

private theorem occurs_coordinates {n} (g : List GridPoint) (Q : List (FirstLineGraph.Site n)) :
    occurs (Q.map label) g=(if ∀x∈(Q.map coordinates).toFinset,x∈g.map loc then 1 else 0) := by
  have mem (x : FirstLineGraph.Site n) : label x∈g ↔ coordinates x∈g.map loc := by
    constructor
    · intro h;exact List.mem_map.mpr ⟨label x,h,rfl⟩
    · intro h;obtain ⟨p,hp,e⟩:=List.mem_map.mp h
      have eq : p=label x := congrArg point e
      rwa [←eq]
  simp [occurs,mem]

/-- A physical finite set of queried sites gives exactly the conditional
event previously analyzed in Lemma 3.1. The finite population is independent
of every query. Atoms of zero mass are dropped once and for all. -/
theorem joint_probability {n} (E : Experiment n) (I : Finset ThirdLayer.Site) (Q : List (FirstLineGraph.Site n)) :
    SharedProbe.prob E.atoms E.law.mass E.first E.second I (Q.map coordinates).toFinset =
      mean E.prior (fun o=>occurs (I.toList.map point) o*E.val o Q) := by
  have exactlaw := joint_event E.window E.nonempty E.prior E.height E.threshold E.height_pos E.degree_lo E.degree_hi (I.toList.map point) Q
  change E.law.average _=_ at exactlaw
  unfold Experiment.val
  rw [←exactlaw,Population.average]
  change (∑i∈E.atoms,@ite ℚ ((∀x∈I,x∈E.first i) ∧ (∀x∈(Q.map coordinates).toFinset,x∈E.second i))
    (Classical.propDecidable _) (E.law.mass i) 0)=_
  rw [Experiment.atoms,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [occurs_sites,occurs_coordinates]
  change (if 0<E.law.mass i then (@ite ℚ ((∀x∈I,x∈E.first i) ∧ (∀x∈(Q.map coordinates).toFinset,x∈E.second i)) (Classical.propDecidable _) (E.law.mass i) 0) else 0)= E.law.mass i*((if ∀x∈I,x∈E.first i then 1 else 0)*
    (if ∀x∈(Q.map coordinates).toFinset,x∈E.second i then 1 else 0))
  by_cases m : 0<E.law.mass i
  · rw [if_pos m]
    by_cases f : ∀x∈I,x∈E.first i
    · by_cases s : ∀x∈(Q.map coordinates).toFinset,x∈E.second i
      · rw [if_pos ⟨f,s⟩,if_pos f,if_pos s,mul_one,mul_one]
      · rw [if_neg (fun h=>s h.2),if_neg s,mul_zero,mul_zero]
    · rw [if_neg (fun h=>f h.1),if_neg f,zero_mul,mul_zero]
  · have z:=le_antisymm (le_of_not_gt m) (E.law.nonneg i)
    simp [z]

private theorem coords_in_grid {n} (p : FirstLineGraph.Site n) : coordinates p∈grid n := by
  let v := (finProdFinEquiv.symm p : Fin n × Fin n)
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨v.1.val,Finset.mem_range.mpr v.1.isLt,rfl⟩,
    Finset.mem_image.mpr ⟨v.2.val,Finset.mem_range.mpr v.2.isLt,rfl⟩⟩

theorem coords_cover {n} {x : ThirdLayer.Site} (h : x∈grid n) : ∃p : FirstLineGraph.Site n,coordinates p=x := by
  obtain ⟨a,b⟩ := Finset.mem_product.mp h
  obtain ⟨i,hi,ei⟩:=Finset.mem_image.mp a
  obtain ⟨j,hj,ej⟩:=Finset.mem_image.mp b
  let v : Fin n×Fin n:=(⟨i,Finset.mem_range.mp hi⟩,⟨j,Finset.mem_range.mp hj⟩)
  exact ⟨finProdFinEquiv v,by simpa only [coordinates,Equiv.symm_apply_apply,v] using Prod.ext ei ej⟩

def indices (n : ℕ) (Q : Finset ThirdLayer.Site) : List (FirstLineGraph.Site n) :=
  (Finset.univ.filter (fun p=>coordinates p∈Q)).toList

theorem index_label {n} {Q : Finset ThirdLayer.Site} (h : Q⊆grid n) :
    ((indices n Q).map coordinates).toFinset=Q := by
  ext x; simp only [indices,List.mem_toFinset,List.mem_map,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,mem,rfl⟩;exact mem
  · intro mem; obtain ⟨p,rfl⟩:=coords_cover (h mem);exact ⟨p,mem,rfl⟩

theorem second_in_grid {n} (E : Experiment n) (i : E.law.Ω) : ∀x∈E.second i,x∈grid n := by
  obtain ⟨i,j⟩ := i
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact coords_in_grid q

/-- The stage-one outcome stays in its original support. Here membership
is pointwise, so it continues to hold under conditional use at stage two. -/
theorem first_in_grid {n} (E : Experiment n) (valid : ∀o∈E.prior.outcomes,∀p∈o,p∈squarePoints n)
    (i : E.law.Ω) : ∀x∈E.first i,x∈grid n := by
  obtain ⟨i,j⟩ := i
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have gridmem := valid _ (List.get_mem E.prior.outcomes i) p hp
  obtain ⟨q,rfl⟩ := (board_label n p).1 gridmem
  exact coords_in_grid q

def conditionalCylinder {n} (E : Experiment n) (I Q : Finset ThirdLayer.Site) : ℚ :=
  if Q⊆grid n then mean E.prior (fun o=>occurs (I.toList.map point) o*E.val o (indices n Q)) else 0

theorem all_joint_probabilities {n} (E : Experiment n) (I Q : Finset ThirdLayer.Site) :
    SharedProbe.prob E.atoms E.law.mass E.first E.second I Q=conditionalCylinder E I Q := by
  by_cases h : Q⊆grid n
  · rw [conditionalCylinder,if_pos h]
    have e:=joint_probability E I (indices n Q)
    rwa [index_label h] at e
  · rw [conditionalCylinder,if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro evt; exact h (fun x hx=>second_in_grid E i x (evt.2 x hx))

/-- Exact transfer of every signed polynomial from the actual joint
experiment to the conditional inclusion probabilities of Sections 2--3. -/
theorem polynomial_joint_mean {n} (E : Experiment n) (F : FixedOrder.Poly) :
    (∑i∈E.atoms,E.law.mass i*FixedOrder.eval (E.first i) (E.second i) F)=
      FixedOrder.predicted F (conditionalCylinder E) := by
  rw [FixedOrder.eval_mean]
  congr 1
  funext I Q
  exact all_joint_probabilities E I Q

theorem first_probability {n} (E : Experiment n) (I : Finset ThirdLayer.Site) :
    SharedProbe.prob E.atoms E.law.mass E.first E.second I ∅ = inclusion E.prior (I.toList.map point) := by
  have e:=joint_probability E I []
  have unit (o : List GridPoint) : E.val o []=1 := by
    let K:=layer E.window E.nonempty (oldSites n o) E.height E.threshold E.height_pos E.degree_lo E.degree_hi
    have h:=layer_event E.window E.nonempty (oldSites n o) E.height E.threshold E.height_pos E.degree_lo E.degree_hi []
    change K.average (occurs [])=E.val o [] at h
    rw [←h,Population.average]
    simpa [occurs] using K.total
  simpa [unit,inclusion] using e

private theorem eligible_new {n} (E : Experiment n) (o : List GridPoint) (u : FirstLineGraph.Site n)
    (h : u∈eligible (oldSites n o) E.height E.threshold) : u∉oldSites n o := by
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2

theorem overlapping_zero {n} (E : Experiment n) (x : ThirdLayer.Site) :
    SharedProbe.prob E.atoms E.law.mass E.first E.second {x} {x}=0 := by
  by_cases mem : x∈grid n
  · obtain ⟨p,rfl⟩:=coords_cover mem
    have law:=joint_probability E {coordinates p} [p]
    simp only [List.map_cons,List.map_nil,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty] at law
    rw [law,←PaperPattern.as_mean]
    apply Finset.sum_eq_zero
    intro i _
    let o:=E.prior.outcomes.get i
    have event : occurs (List.map point ({coordinates p}:Finset _).toList) o=if label p∈o then 1 else 0 := by
      rw [occurs_sites];simp only [Finset.mem_singleton,forall_eq]
      by_cases h : label p∈o
      · have yes : coordinates p∈o.map loc:=List.mem_map.mpr ⟨label p,h,rfl⟩
        rw [if_pos yes,if_pos h]
      · have no : coordinates p∉o.map loc := by
          intro y;obtain ⟨q,hq,c⟩:=List.mem_map.mp y
          have e : q=label p:=congrArg point c;exact h (e ▸ hq)
        rw [if_neg no,if_neg h]
    change _*(occurs _ o*E.val o [p])=0
    rw [event]
    by_cases h : label p∈o
    · have reject : commonGood (oldSites n o) E.height E.threshold [p]=false := by
        apply decide_eq_false
        rintro ⟨_,_,all⟩
        exact eligible_new E o p (all p List.mem_cons_self) (old_mem.mpr h)
      rw [show E.val o [p]=0 from rejected_zero E.window E.nonempty _ E.height E.threshold E.height_pos
        E.degree_lo E.degree_hi [p] (by simp) (by simp) reject,mul_zero,mul_zero]
    · rw [if_neg h,zero_mul,mul_zero]
  · rw [all_joint_probabilities,conditionalCylinder,if_neg (fun sub=>mem (sub (Finset.mem_singleton_self x)))]

/-- Every positive-mass outcome separates the two site labels.
The result is obtained from the actual eligibility filter. -/
theorem labels_disjoint {n} (E : Experiment n) (i : E.law.Ω) (hi : i∈E.atoms) (x : ThirdLayer.Site)
    (old : x∈E.first i) : x∉E.second i := by
  intro new
  let f (j : E.law.Ω) : ℚ := if x∈E.first j ∧ x∈E.second j then E.law.mass j else 0
  have nonneg (j) (_ : j∈E.atoms) : 0≤f j := by dsimp [f]; split <;> first | exact E.law.nonneg j | rfl
  have ac : E.atoms.sum f=SharedProbe.prob E.atoms E.law.mass E.first E.second {x} {x} := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x∈E.first j ∧ x∈E.second j
    · rw [show f j=E.law.mass j from if_pos h,if_pos (by simpa using h)]
    · rw [show f j=0 from if_neg h,if_neg (by simpa using h)]
  have incl := Finset.single_le_sum nonneg hi
  rw [ac,overlapping_zero,show f i=E.law.mass i from if_pos ⟨old,new⟩] at incl
  exact (not_lt_of_ge incl) (Finset.mem_filter.mp hi).2

theorem spread_from_first {n} (E : Experiment n) (hs : 0≤E.threshold) (I : Finset ThirdLayer.Site)
    (Q : List (FirstLineGraph.Site n)) (nd : Q.Nodup) (ne : Q≠[]) (degree : Q.length≤(B n)^10001) :
    SharedProbe.prob E.atoms E.law.mass E.first E.second I (Q.map coordinates).toFinset ≤
      inclusion E.prior (I.toList.map point)*(2*(W E.height/n)^Q.length) := by
  rw [joint_probability,inclusion,←PaperPattern.as_mean,←PaperPattern.as_mean,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let o:=E.prior.outcomes.get i
  have e:=all_histories_upper E.window E.nonempty (oldSites n o) E.height E.threshold E.height_pos hs
    E.degree_lo E.degree_hi Q nd ne degree
  have nonneg : 0≤occurs (I.toList.map point) o := by unfold occurs; split <;> norm_num
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e nonneg) (E.prior.nonnegative _ (List.get_mem _ i))).trans_eq (mul_assoc _ _ _).symm

end
end NoFourCircle.ThirdLayer.PopulationTransfer
