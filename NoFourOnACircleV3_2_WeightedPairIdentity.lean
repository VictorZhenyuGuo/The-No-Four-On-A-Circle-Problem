import NoFourOnACircleV3_2_ConcreteRecords
import NoFourOnACircleV3_2_RootExpansion
/-! # Exact two-root weighted second moment on the physical finite population -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots PaperScale SecondGraph SecondGeometry FirstSource FirstDirections FirstLineGraph
open RootTestGeometry JointPattern.Grid TwoColourPopulation FixedOrder RowConditional
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem scalar_eval (S T : List ThirdLayer.Site) (c : ℚ) : eval S T (mon ∅ ∅ c)=c := by
  simp only [eval,mon,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  unfold score
  split
  · rfl
  · rename_i err
    change ¬ ((∀p∈(∅:Finset ThirdLayer.Site),p∈S) ∧ (∀p∈(∅:Finset ThirdLayer.Site),p∈T)) at err
    simp at err

/-- Inclusion–exclusion for the forced partner. Every monomial genuinely
requires this site, including when both lists contain it. -/
def oldPoly (u : ThirdLayer.Site) : Poly :=
  mon {u} ∅ 1 ++ mon ∅ {u} 1 ++ mon {u} {u} (-1)

theorem old_eval (S T : List ThirdLayer.Site) (u : ThirdLayer.Site) :
    eval S T (oldPoly u)=if u∈S++T then 1 else 0 := by
  have sc (I Q : Finset ThirdLayer.Site) (c : ℚ) : score S T ⟨I,Q,c⟩=
      if (∀p∈I,p∈S) ∧ (∀p∈Q,p∈T) then c else 0 := by
    unfold score
    split <;> rename_i h
    · change (∀p∈I,p∈S) ∧ (∀p∈Q,p∈T) at h
      rw [if_pos h]
    · change ¬((∀p∈I,p∈S) ∧ (∀p∈Q,p∈T)) at h
      rw [if_neg h]
  by_cases a:u∈S <;> by_cases b:u∈T <;> simp [oldPoly,eval,mon,sc,a,b]

theorem old_degree (u : ThirdLayer.Site) : bounded (oldPoly u) 2 := by
  intro t ht
  simp only [oldPoly,mon,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> simp [charge]

theorem forced_partner (u : ThirdLayer.Site) (t : Monomial) (ht : t∈oldPoly u) : u∈t.first ∪t.second := by
  simp only [oldPoly,mon,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> simp

/-- A reflected root must be new, its reflected partner must be old,
and all actual record multipliers and queried vacancies survive. -/
def reflectedRootPoly (m : Model) (n : ℕ) (e : Chord) : Poly :=
  times (mon ∅ ∅ ((2*m.G e.1)⁻¹))
    (times (oldPoly e.2) (times (recordPoly {e.1} .empty) (lineProduct m (grid n) e.1 m.dirs)))

theorem scalar_degree (c : ℚ) : bounded (mon ∅ ∅ c) 0 := by
  intro t ht;obtain rfl:=List.mem_singleton.mp ht;simp [charge]

theorem reflected_root_degree (m : Model) (n : ℕ) (e : Chord) :
    bounded (reflectedRootPoly m n e) (4+6*m.dirs.length) := by
  have two:=old_degree e.2
  have bound:=times_degree (scalar_degree ((2*m.G e.1)⁻¹))
    (times_degree two (times_degree (record_degree {e.1} .empty) (line_product_degree m (grid n) e.1 m.dirs)))
  simpa only [zero_add,←Nat.add_assoc] using bound

theorem heavy_eq {n : ℕ} (m : Model) (directions : m.dirs=inventory (R n)) :
    m.heavy=MomentVacancy.heavyB (R n) := by
  funext p q
  rw [Model.heavy,MomentVacancy.heavyB,directions,dirs,List.any_map]
  rfl

theorem on_board {n : ℕ} (E : Experiment n)
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true)
    (o) (ho : o∈E.prior.outcomes) (u) (hu : u∈o) : u∈squarePoints n :=
  List.mem_toFinset.mp (((PaperPattern.as_ok n _ o).mpr (support o ho)).1 (List.mem_toFinset.mpr hu))

theorem actual_root_term {n : ℕ} (E : Experiment n) (m : Model) (dirsM : m.dirs=inventory (R n))
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true) (a : Axis)
    (e : Chord) (he : e∈reflectedPairs (grid n) m.heavy a) (j : E.law.Ω) :
    summand m a (E.first j) (E.second j) e=eval (E.first j) (E.second j) (reflectedRootPoly m n e) := by
  have info:=(mem_pairs _ _ _ _).1 he
  have hist:=joint_support E.window E.nonempty E.prior E.height E.threshold E.height_pos E.degree_lo E.degree_hi support j
  let S:=E.first j
  let T:=E.second j
  have gate : requiresAxis m.heavy (S++T) e.1 a ↔ e.2∈S++T := by
    constructor
    · rintro ⟨u,hu,_,_,ax⟩
      exact (ProbeGraph.opposite_unique (ax.trans info.2.2.2.2.symm)) ▸ hu
    · intro h;exact ⟨e.2,h,info.2.2.1.symm,info.2.2.2.1,info.2.2.2.2⟩
  have uniq : ∀b,∀g∈reflectedPairs (grid n) m.heavy b,∀f∈reflectedPairs (grid n) m.heavy b,
      g.1∈S→g.2∈T→f.1∈S→f.2∈T→g=f := by
    rw [heavy_eq m dirsM]
    exact all_axes_unique E support j
  have dm (d) (hd : d∈m.dirs) : d∈angleSet n := List.mem_toFinset.mpr (dirsM ▸ hd)
  have eq := actual_as_polynomial m (grid n) e.1 S T (first_in_grid E (on_board E support) j)
    (second_in_grid E j) uniq (fun d hd=>actual_line_unique _ hist.2.1 d (dm _ hd) e.1)
    (fun d hd=>actual_line_unique _ hist.2.2.1 d (dm _ hd) e.1)
  change summand m a S T e=eval S T _
  rw [reflectedRootPoly,eval_times,scalar_eval,eval_times,old_eval,eval_times,eval_singleton_empty]
  unfold summand
  by_cases present : e.2∈S++T
  · rw [if_pos (gate.mpr present),if_pos present,one_mul,eq,div_eq_mul_inv,mul_comm]
  · rw [if_neg (fun x=>present (gate.mp x)),if_neg present,zero_mul,mul_zero]

/-- Both labels, all special and ordinary directions, all diagonal
terms, and shared old chords are included in this exact equality. -/
theorem physical_weighted_second_moment {n : ℕ} (E : Experiment n) (m : Model)
    (dirsM : m.dirs=inventory (R n)) (nd : m.grid.Nodup) (box : m.grid.toFinset=grid n)
    (support : ∀o∈E.prior.outcomes,gridOK n (dirs (R n)) o=true) (a : Axis) :
    let A:=reflectedPairs (grid n) m.heavy a
    (∑j∈E.atoms,E.law.mass j*(axisLoad m.heavy (E.first j) (E.second j) m.grid (m.raw (E.first j) (E.second j)) a/(n:ℚ))^2)=
      (∑e∈A,∑f∈A,predicted (times (reflectedRootPoly m n e) (reflectedRootPoly m n f)) (conditionalCylinder E))/(n:ℚ)^2 := by
  intro A
  have old (j : E.law.Ω) (_ : j∈E.atoms) (x : ThirdLayer.Site) (hx : x∈E.first j++E.second j) : x∈grid n := by
    rcases List.mem_append.mp hx with h|h
    · exact first_in_grid E (on_board E support) j x h
    · exact second_in_grid E j x h
  rw [second_moment_eq E.atoms E.law.mass E.first E.second m a n nd box old]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  rw [←polynomial_joint_mean]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_times,←actual_root_term E m dirsM support a e he,←actual_root_term E m dirsM support a f hf]

end
end NoFourCircle.ThirdLayer.PopulationTransfer
