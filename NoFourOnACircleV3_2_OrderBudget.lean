import NoFourOnACircleV3_2_CutoffPolynomial
/-! # Absolute source-law budget at each Bonferroni order -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open AxisVacancy TwoAxisRoots
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem budget_nonneg (P : Poly) (n : ℕ) : 0≤cost P n := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨t,_,rfl⟩:=List.mem_map.mp hz
  positivity

/-- All k-subsets are summed with the source error for distinct tagged
sites. The binomial coefficient records the exact number of index choices. -/
theorem order_budget (n : ℕ) (np : 0<n) (heavy : Site→Site→Bool) (P : Poly) (r K : ℕ)
    (degree : bounded P r) (J : List Test)
    (lengths : ∀t∈J,((grid n).filter (fun u=>u≠t.root ∧ aligned t.dir t.root u=true)).card≤n) (k : ℕ) (cut : k≤K) :
    let C:=((r+3*K+2:ℕ):ℚ)^2
    cost (orderPoly (grid n) heavy P J k) n≤(Bonferroni.binom J.length k:ℕ)*C^k*cost P n := by
  intro C
  induction J generalizing k with
  | nil => cases k <;> simp [orderPoly,cost,Bonferroni.binom]
  | cons t J ih => cases k with
    | zero => simp [orderPoly,Bonferroni.binom]
    | succ k =>
      have len:=fun z hz=>lengths z (List.mem_cons_of_mem t hz)
      have big:=ih len (k+1) cut
      have small:=ih len k (by omega)
      let Q:=orderPoly (grid n) heavy P J k
      have insert:=block_cost n np heavy t.root t.dir t.label Q (r+3*k)
        (order_degree _ _ P r degree J k) (lengths t List.mem_cons_self)
      have c₀ : 0≤C :=sq_nonneg _
      have cap : (((r+3*k:ℕ):ℚ)+1)*(((r+3*k:ℕ):ℚ)+2)≤C := by
        have d : ((r+3*k:ℕ):ℚ)+2≤((r+3*K+2:ℕ):ℚ) := by exact_mod_cast (show r+3*k+2≤r+3*K+2 by omega)
        change _≤_^2
        rw [sq]
        exact mul_le_mul (by linarith only [d]) d (by positivity) (Nat.cast_nonneg _)
      have inner:=insert.trans ((mul_le_mul_of_nonneg_right cap (budget_nonneg Q n)).trans (mul_le_mul_of_nonneg_left small c₀))
      have app (X Y : Poly) : cost (X++Y) n=cost X n+cost Y n :=by simp [cost]
      rw [orderPoly,app]
      apply (add_le_add big inner).trans_eq
      simp only [List.length_cons,Bonferroni.binom,Nat.cast_add,pow_succ]
      ring

theorem cost_signed (P : Poly) (n k : ℕ) :
    cost (times (mon ∅ ∅ ((-1:ℚ)^k)) P) n=cost P n := by
  simp [cost,times,mon,mulMon,charge,Function.comp_def,abs_mul]

theorem trunc_budget (n : ℕ) (np : 0<n) (heavy : Site→Site→Bool) (P : Poly) (r K : ℕ)
    (degree : bounded P r) (J : List Test)
    (lengths : ∀t∈J,((grid n).filter (fun u=>u≠t.root ∧ aligned t.dir t.root u=true)).card≤n) (k : ℕ) (cut : k≤K) :
    let C:=((r+3*K+2:ℕ):ℚ)^2
    cost (truncPoly (grid n) heavy P J k) n≤
      (∑v∈Finset.range k,(Bonferroni.binom J.length v:ℕ)*C^v)*cost P n := by
  intro C
  induction k with
  | zero => simp [truncPoly,cost]
  | succ k ih =>
    have b : k≤K := by omega
    have app (X Y : Poly) : cost (X++Y) n=cost X n+cost Y n :=by simp [cost]
    rw [truncPoly,app,cost_signed,Finset.sum_range_succ,add_mul]
    exact add_le_add (ih b) (order_budget n np heavy P r K degree J lengths k b)

end
end NoFourCircle.ThirdLayer.FixedOrder
