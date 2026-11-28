import NoFourOnACircleV3_3_GeometricChordStatistics

/-! # The manuscript's row-multiplicity formula and sufficient endpoint cap -/
namespace NoFourCircle.GeometricChords
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def rowSize (X : Finset GridPoint) (y : ℤ) : ℕ := (X.filter (fun p=>p.y=y)).card

def column (X : Finset GridPoint) (j : ℤ) : Finset GridPoint := X.filter (fun p=>p.x=j)

private theorem ordered_endpoint (p q : GridPoint) (j : ℤ) :
    (if p.y=q.y ∧ p.x<q.x then (if p.x=j then 1 else 0) else 0)+
      (if q.y=p.y ∧ q.x<p.x then (if p.x=j then 1 else 0) else 0)=
      (if p.x=j then (if q.y=p.y ∧ q≠p then 1 else 0) else 0) := by
  by_cases xj : p.x=j
  · by_cases yy : p.y=q.y
    · by_cases xx : p.x=q.x
      · have eq : p=q:=by cases p;cases q;simp_all
        subst q
        simp
      · have neq : q≠p:=by intro h;exact xx (congrArg GridPoint.x h.symm)
        rcases lt_or_gt_of_ne xx with lt|lt <;> simp_all <;> omega
    · have ne : q.y≠p.y:=Ne.symm yy
      simp [yy,ne,xj]
  · simp [xj]

/-- The endpoint count equals exactly the paper's sum of r_y-1 over selected
points in the specified column. -/
theorem endpointWeight_eq_row_sum (X : Finset GridPoint) (j : ℤ) :
    endpointWeight X j=∑p∈column X j,(rowSize X p.y-1) := by
  unfold endpointWeight chords
  rw [Finset.sum_filter,Finset.sum_product]
  have split (p q : GridPoint) :
      (if p.y=q.y ∧ p.x<q.x then (if p.x=j then 1 else 0)+(if q.x=j then 1 else 0) else 0)=
        (if p.y=q.y ∧ p.x<q.x then (if p.x=j then 1 else 0) else 0)+
        (if p.y=q.y ∧ p.x<q.x then (if q.x=j then 1 else 0) else 0) := by
    split <;> rfl
  simp_rw [split,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=X) (t:=X) (f:=fun p q=>if p.y=q.y ∧ p.x<q.x then (if q.x=j then 1 else 0) else 0)]
  rw [←Finset.sum_add_distrib]
  unfold column
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  rw [←Finset.sum_add_distrib]
  simp_rw [ordered_endpoint]
  by_cases pj : p.x=j
  · simp only [pj,ite_true]
    have eq : X.filter (fun q=>q.y=p.y ∧ q≠p)=(X.filter (fun q=>q.y=p.y)).erase p := by
      ext q
      simp [and_comm,and_left_comm,and_assoc]
    have mem : p∈X.filter (fun q=>q.y=p.y):=Finset.mem_filter.mpr ⟨hp,rfl⟩
    rw [←Finset.card_filter,eq,Finset.card_erase_of_mem mem]
    rfl
  · simp [pj]

private theorem line_capacity (X : Finset GridPoint) (legal : IsAdmissible X.toList) :
    (∀y,rowSize X y≤3) ∧ (∀j,(column X j).card≤3) := by
  have law:=(EuclideanSemantics.admissible_iff_capacity X.toList).mp legal
  constructor
  · intro y
    have bound:=law.2.1 0 1 (y:ℝ) (by right;norm_num)
    have eq : X.toList.toFinset.filter (EuclideanSemantics.OnRealLine 0 1 (y:ℝ))=X.filter (fun p=>p.y=y) := by
      ext p
      simp [EuclideanSemantics.OnRealLine]
    rw [eq] at bound
    exact bound
  · intro j
    have bound:=law.2.1 1 0 (j:ℝ) (by left;norm_num)
    have eq : X.toList.toFinset.filter (EuclideanSemantics.OnRealLine 1 0 (j:ℝ))=column X j := by
      ext p
      simp [column,EuclideanSemantics.OnRealLine]
    rw [eq] at bound
    exact bound

/-- Every three-point column meets at most one three-point row, exactly as in
the parenthetical sufficient condition in the manuscript. -/
def SparseTripleIntersections (X : Finset GridPoint) : Prop :=
  ∀j : ℤ,(column X j).card=3 → ((column X j).filter (fun p=>rowSize X p.y=3)).card≤1

/-- The manuscript's sufficient condition indeed implies w_j<=4. -/
theorem endpointWeight_le_four (X : Finset GridPoint) (legal : IsAdmissible X.toList)
    (sparse : SparseTripleIntersections X) (j : ℤ) : endpointWeight X j≤4 := by
  rw [endpointWeight_eq_row_sum]
  have caps:=line_capacity X legal
  by_cases triple : (column X j).card=3
  · have one (p : GridPoint) : rowSize X p.y-1≤1+(if rowSize X p.y=3 then 1 else 0) := by
      have cap:=caps.1 p.y
      split <;> omega
    have h:=Finset.sum_le_sum (s:=column X j) (fun p _=>one p)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,←Finset.card_filter] at h
    have low:=sparse j triple
    omega
  · have card : (column X j).card≤2:=by have h:=caps.2 j;omega
    have h:=Finset.sum_le_sum (s:=column X j) (f:=fun p=>rowSize X p.y-1) (g:=fun _=>(2:ℕ))
      (fun p _=>by dsimp only;have h:=caps.1 p.y;omega)
    simp only [Finset.sum_const,Nat.nsmul_eq_mul] at h
    omega

end
end NoFourCircle.GeometricChords
