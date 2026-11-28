import NoFourOnACircleV3_2_SquareReferenceSlots
/-! # Product Bonferroni inequality on arbitrary rational Bernoulli masses -/
namespace NoFourCircle.Bonferroni
noncomputable section

def alternate (xs : List ℚ) : ℕ→ℚ
  | 0 => 0
  | k+1 => alternate xs k+(-1:ℚ)^k*elementary xs k

def survive (xs : List ℚ) := (xs.map (fun x=>1-x)).prod

private theorem alternate_cons (x : ℚ) (xs : List ℚ) (k : ℕ) :
    alternate (x::xs) (k+1)=alternate xs (k+1)-x*alternate xs k := by
  induction k with
  | zero=>simp [alternate,elementary]
  | succ k ih=>
    rw [alternate,ih]
    simp only [elementary,alternate,pow_succ]
    ring

private theorem nil_alternate (k : ℕ) : alternate [] (k+1)=1 := by
  induction k with
  | zero=>simp [alternate,elementary]
  | succ k ih=>rw [alternate,ih];simp [elementary]

/-- The first omitted elementary symmetric sum controls the entire
alternating-product error, uniformly from k=0 through k above the list length. -/
theorem independent_remainder (xs : List ℚ) (range : ∀x∈xs,0≤x ∧ x≤1) (k : ℕ) :
    |survive xs-alternate xs k|≤elementary xs k := by
  have survival (ys : List ℚ) (inc : ∀y∈ys,y∈xs) : |survive ys|≤1 := by
    induction ys with
    | nil=>simp [survive]
    | cons u us ih=>
      have g:=range u (inc u List.mem_cons_self)
      have cap : |1-u|≤1:=by rw [abs_of_nonneg (sub_nonneg.mpr g.2)];linarith only [g.1]
      change |(1-u)*survive us|≤1
      rw [abs_mul]
      exact (mul_le_mul cap (ih (fun y hy=>inc y (List.mem_cons_of_mem u hy))) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  induction xs generalizing k with
  | nil=>cases k with
    | zero=>simp [survive,alternate,elementary]
    | succ k=>simp [survive,nil_alternate,elementary]
  | cons x xs ih=>
    have t:=range x List.mem_cons_self
    have tail:=fun v hv=>range v (List.mem_cons_of_mem x hv)
    cases k with
    | zero=> simpa only [alternate,sub_zero,elementary] using survival (x::xs) (fun _ h=>h)
    | succ k=>
      rw [alternate_cons]
      change |(1-x)*survive xs-(alternate xs (k+1)-x*alternate xs k)|≤_
      rw [show (1-x)*survive xs-(alternate xs (k+1)-x*alternate xs k)=
          (survive xs-alternate xs (k+1))-x*(survive xs-alternate xs k) by ring]
      apply (abs_sub ..).trans
      rw [abs_mul,abs_of_nonneg t.1]
      exact add_le_add (ih tail (k+1) (fun ys inc=>survival ys (fun v hv=>List.mem_cons_of_mem x (inc v hv))))
        (mul_le_mul_of_nonneg_left (ih tail k (fun ys inc=>survival ys (fun v hv=>List.mem_cons_of_mem x (inc v hv)))) t.1)

end
end NoFourCircle.Bonferroni
