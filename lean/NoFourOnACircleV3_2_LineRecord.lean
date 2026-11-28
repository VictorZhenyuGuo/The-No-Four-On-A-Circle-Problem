import NoFourOnACircleV3_2_Timetable
/-! # Complete common-line records in Section 5

A record has two optional labels. Actual and reference record laws can
assign different masses to the diagonal of the two-mark table. -/
namespace NoFourCircle.LineRecordTransfer
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem triangle_sub (a b : ℚ) : |a-b| ≤ |a|+|b| := by
  simpa [sub_eq_add_neg] using abs_add_le a (-b)

omit [DecidableEq ι] in
private theorem abs_sum_bound (f : ι→ℚ) (U : ℚ) (h : ∀x, |f x|≤U) :
    |∑x, f x| ≤ (Fintype.card ι:ℚ)*U := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s:=Finset.univ) (fun x _=>h x)).trans_eq (by simp))

private theorem one_diagonal (f : ι→ℚ) (x : ι) (e d : ℚ) (e0 : 0≤e)
    (off : ∀y, y≠x → |f y|≤e) (diag : |f x|≤d) :
    |∑y, f y| ≤ (Fintype.card ι:ℚ)*e + d := by
  have a : ∀ y, |f y| ≤ e + if y=x then d else 0 := by
    intro y
    by_cases hy : y=x
    · subst y; simpa using (show |f x|≤e+d by linarith)
    · simpa [hy] using off y hy
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s:=Finset.univ) (fun y _=>a y)).trans_eq (by simp [Finset.sum_add_distrib]))

/-- p is the actual probability table of the two optional marks on a fixed
line. m₁ and m₂ bound the errors of its one-point marginals, e bounds a
two-point off-diagonal error, and d bounds the missing formal diagonal. -/
theorem common_line_record
    (p : Option ι→Option ι→ℚ) (a b : ℚ) (K : ι→ι→ℚ) (m₁ m₂ e d : ℚ)
    (e0 : 0≤e)
    (normalized : ∑i, ∑j, p i j=1)
    (rowK : ∀i, ∑j, K i j=(Fintype.card ι:ℚ))
    (colK : ∀j, ∑i, K i j=(Fintype.card ι:ℚ))
    (first : ∀i, |(∑j, p (some i) j)-a|≤m₁)
    (second : ∀j, |(∑i, p i (some j))-b|≤m₂)
    (pair : ∀i j, i≠j → |p (some i) (some j)-a*b*K i j|≤e)
    (diag : ∀i, |p (some i) (some i)-a*b*K i i|≤d) :
    let N := (Fintype.card ι:ℚ)
    (∀i, |p (some i) none - a*(1-b*N)|≤m₁+N*e+d) ∧
    (∀j, |p none (some j) - b*(1-a*N)|≤m₂+N*e+d) ∧
    |p none none - (1-a*N)*(1-b*N)| ≤ N*(m₁+m₂+N*e+d) := by
  dsimp only
  let N : ℚ := Fintype.card ι
  let δ := fun i j=>p (some i) (some j)-a*b*K i j
  have row (i) : |∑j, δ i j|≤N*e+d :=
    one_diagonal _ i _ _ e0 (fun j ne => pair i j ne.symm) (diag i)
  have col (j) : |∑i, δ i j|≤N*e+d :=
    one_diagonal _ j _ _ e0 (fun i ne => pair i j ne) (diag j)
  have sumrow (i) : ∑j,δ i j = (∑j, p (some i) (some j))-a*b*N := by
    simp only [δ,Finset.sum_sub_distrib,←Finset.mul_sum,rowK,N]
  have sumcol (j) : ∑i,δ i j = (∑i, p (some i) (some j))-a*b*N := by
    simp only [δ,Finset.sum_sub_distrib,←Finset.mul_sum,colK,N]
  have singleF (i) : |p (some i) none-a*(1-b*N)|≤m₁+N*e+d := by
    have eqn : p (some i) none-a*(1-b*N)=((∑j, p (some i) j)-a)-(∑j,δ i j) := by
      rw [Fintype.sum_option,sumrow]; ring
    rw [eqn]
    exact (triangle_sub ..).trans (by linarith [first i,row i])
  have singleS (j) : |p none (some j)-b*(1-a*N)|≤m₂+N*e+d := by
    have eqn : p none (some j)-b*(1-a*N)=((∑i, p i (some j))-b)-(∑i,δ i j) := by
      rw [Fintype.sum_option,sumcol]; ring
    rw [eqn]
    exact (triangle_sub ..).trans (by linarith [second j,col j])
  refine ⟨singleF,singleS,?_⟩
  have total := normalized
  rw [Fintype.sum_option,Fintype.sum_option] at total
  let f := fun i=>(∑j,p (some i) j)-a
  let g := fun j=>p none (some j)-b*(1-a*N)
  have sumf : (∑i,f i)=(∑i,∑j,p (some i) j)-N*a := by simp [f,Finset.sum_sub_distrib,N]
  have sumg : (∑j,g j)=(∑j,p none (some j))-N*(b*(1-a*N)) := by simp [g,Finset.sum_sub_distrib,N]
  have eqn : p none none-(1-a*N)*(1-b*N)= -((∑i,f i)+(∑j,g j)) := by rw [sumf,sumg]; nlinarith
  change |p none none-(1-a*N)*(1-b*N)|≤_
  rw [eqn,abs_neg]
  have hf := abs_sum_bound f _ first
  have hg := abs_sum_bound g _ singleS
  apply (abs_add_le ..).trans
  change _ ≤ N*(m₁+m₂+N*e+d)
  change _ ≤ N*m₁ at hf
  change _ ≤ N*(m₂+N*e+d) at hg
  linarith

/-- Record probability on a finite sample space; r₁,r₂ may be the actual
first and second marks returned by the two matchings. -/
def table {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (r₁ r₂ : Ω→Option ι)
    (i j : Option ι) : ℚ := ∑o ∈ out, if r₁ o=i ∧ r₂ o=j then w o else 0

theorem table_normalized {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (r₁ r₂ : Ω→Option ι)
    (norm : ∑o∈out,w o=1) : ∑i, ∑j, table out w r₁ r₂ i j=1 := by
  classical
  unfold table
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=out)]
  convert norm using 1
  apply Finset.sum_congr rfl
  intro o _
  simp [ite_and]

end NoFourCircle.LineRecordTransfer
