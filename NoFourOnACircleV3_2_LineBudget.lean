import NoFourOnACircleV3_2_RecordBudget
/-! # Uniform budget for an entire vacancy-gated response with arbitrary continuations -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open AxisVacancy TwoAxisRoots
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem gate_times (board : Finset Site) (hb : Site→Site→Bool) (A : List Axis) (P Q : Poly) :
    times (gatePoly board hb A P) Q=gatePoly board hb A (times P Q) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change times (times _ (gatePoly board hb A P)) Q=times _ (gatePoly board hb A (times P Q))
    rw [times_assoc,ih]

private theorem flatten_cost {ι : Type} (D : Finset ι) (F : ι→Poly) (Q : Poly) (n : ℕ) :
    cost (times (D.toList.flatMap F) Q) n=∑x∈D,cost (times (F x) Q) n := by
  change listWeight ((D.toList.flatMap F).flatMap (fun x=>Q.map (mulMon x))) (cash n)=_
  rw [List.flatMap_assoc,distribute]
  rw [listWeight,←List.sum_toFinset _ D.nodup_toList,Finset.toList_toFinset]
  rfl

/-- Summing all complete records and up to two associated old-axis tests
costs a polynomial in the previous query rank and one bound on the response.
The estimate preserves the normalization of every initial forced site. -/
theorem full_line_budget (n : ℕ) (np : 0<n) (hb : Site→Site→Bool) (d : Direction) (p : Site)
    (f : LineRecords.Record Site→ℚ) (D : ℚ) (response : ∀r,|f r|≤D)
    (len : ((grid n).filter (fun x=>aligned d p x=true)).card≤n) (Q : Poly) (r : ℕ) (size : bounded Q r) :
    cost (times (fullLinePoly (grid n) hb d p f) Q) n≤
      D*((r:ℚ)+8)^2*(3+2*((r:ℚ)+1))*(3+2*(r:ℚ))*cost Q n := by
  let line:=(grid n).filter (fun x=>aligned d p x=true)
  let records:=choices line
  let W:=D*((r:ℚ)+8)^2
  let B (q : Option Site×Option Site):=times (recordPoly line (packRecord q)) Q
  let G (q : Option Site×Option Site):=gatePoly (grid n) hb (axisList p (packRecord q)) (B q)
  have d0 : 0≤D := (abs_nonneg _).trans (response .empty)
  have w0 : 0≤W:=mul_nonneg d0 (sq_nonneg _)
  have row (q : Option Site×Option Site) :
      |f (packRecord q)| * cost (G q) n≤W*cost (B q) n := by
    let A:=axisList p (packRecord q)
    have sz : bounded (B q) (2+r) := times_degree (record_degree _ _) size
    have al:=axis_length p (packRecord q)
    have small : 2+r+2*A.length≤r+6 :=by dsimp [A];omega
    have bound:=read_gate_cost n np hb A (B q) (2+r) (r+6) sz small
    have eq : (((r+6:ℕ):ℚ)+2)=(r:ℚ)+8 := by push_cast;ring
    rw [eq] at bound
    have exp:=pow_le_pow_right₀ (show 1≤(r:ℚ)+8 by linarith only [Nat.cast_nonneg (α:=ℚ) r]) al
    have upper:=bound.trans (mul_le_mul_of_nonneg_right exp (budget_nonneg _ n))
    exact (mul_le_mul (response _) upper (budget_nonneg _ n) d0).trans_eq (by dsimp [W];ring)
  unfold fullLinePoly
  rw [flatten_cost]
  change (∑q∈records,cost (times (times (mon ∅ ∅ (f (packRecord q))) (gatePoly (grid n) hb (axisList p (packRecord q)) (recordPoly line (packRecord q)))) Q) n)≤_
  simp_rw [times_assoc,gate_times,scalar_cash]
  apply (Finset.sum_le_sum (s:=records) (fun q _=>row q)).trans
  rw [←Finset.mul_sum]
  have recordsTotal:=all_record_budget n np line len Q r size
  exact (mul_le_mul_of_nonneg_left recordsTotal w0).trans_eq (by dsimp [W];ring)

end
end NoFourCircle.ThirdLayer.FixedOrder
