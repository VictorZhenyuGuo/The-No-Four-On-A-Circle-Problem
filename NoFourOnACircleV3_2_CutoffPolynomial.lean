import NoFourOnACircleV3_2_OrdinaryRecord
/-! # The actual fixed-order polynomials and the Bonferroni remainder -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open TwoAxisRoots AxisVacancy
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def countSlots (value : Test→ℚ) (J : List Test) : ℕ :=
  (J.filter (fun t=>decide (value t=1))).length

def elementary (value : Test→ℚ) : List Test→ℕ→ℚ
  | _,0 => 1
  | [],_+1 => 0
  | t::J,k+1 => elementary value J (k+1)+value t*elementary value J k

theorem elementary_choose (value : Test→ℚ) (J : List Test) (binary : ∀t∈J,value t=0 ∨ value t=1) (k : ℕ) :
    elementary value J k=(Bonferroni.binom (countSlots value J) k:ℕ) := by
  induction J generalizing k with
  | nil => cases k <;> simp [countSlots,elementary,Bonferroni.binom]
  | cons t J ih =>
    cases k with
    | zero => simp [elementary,Bonferroni.binom]
    | succ k =>
      have tail:=fun k=>ih (fun u hu=>binary u (List.mem_cons_of_mem t hu)) k
      rw [elementary,tail,tail]
      rcases binary t List.mem_cons_self with off|on'
      · have skip : countSlots value (t::J)=countSlots value J := by simp [countSlots,off]
        rw [skip,off,zero_mul,add_zero]
      · have hit : countSlots value (t::J)=countSlots value J+1 := by simp [countSlots,on']
        rw [hit,on',one_mul,Bonferroni.binom,Nat.cast_add]

private theorem all_zero (value : Test→ℚ) (J : List Test) (binary : ∀t∈J,value t=0 ∨ value t=1) :
    (J.map (fun t=>1-value t)).prod=(Bonferroni.vacant (countSlots value J):ℤ) := by
  induction J with
  | nil => simp [countSlots,Bonferroni.vacant]
  | cons t J ih =>
    have eq:=ih (fun u hu=>binary u (List.mem_cons_of_mem t hu))
    simp only [List.map_cons,List.prod_cons,eq]
    rcases binary t List.mem_cons_self with zero|one
    · simp [countSlots,zero]
    · simp [countSlots,one,Bonferroni.vacant]

def orderPoly (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) : List Test→ℕ→Poly
  | _,0 => P
  | [],_+1 => []
  | t::J,k+1 => orderPoly board heavy P J (k+1) ++ times (blockPoly board heavy t.root t.dir t.label)
      (orderPoly board heavy P J k)

theorem order_degree (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) (r : ℕ) (size : bounded P r)
    (J : List Test) (k : ℕ) : bounded (orderPoly board heavy P J k) (r+3*k) := by
  induction J generalizing k with
  | nil => cases k with
    | zero => simpa [orderPoly] using size
    | succ k => intro t ht;exact (List.not_mem_nil ht).elim
  | cons t J ih => cases k with
    | zero => simpa [orderPoly] using size
    | succ k =>
      intro z hz
      rcases List.mem_append.mp hz with ok|ok
      · exact ih _ z ok
      · have val:=times_degree (block_degree board heavy t.root t.dir t.label) (ih k) z ok
        omega

theorem order_eval (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) (J : List Test) (k : ℕ)
    (S T : List Site) (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) :
    eval S T (orderPoly board heavy P J k)=elementary (obstruction board heavy S T) J k*eval S T P := by
  have append (A B : Poly) : eval S T (A++B)=eval S T A+eval S T B := by simp [eval]
  induction J generalizing k with
  | nil => cases k <;> simp [eval,elementary,orderPoly]
  | cons t J ih =>
    cases k with
    | zero => simp only [orderPoly,elementary,one_mul]
    | succ k =>
      rw [orderPoly,append,eval_times,eval_block _ _ t.root t.dir t.label S T hS hT uniq,ih,ih,elementary]
      change _+obstruction board heavy S T t*_=_
      ring

def truncPoly (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) (J : List Test) : ℕ→Poly
  | 0 => []
  | k+1 => truncPoly board heavy P J k ++ times (mon ∅ ∅ ((-1:ℚ)^k)) (orderPoly board heavy P J k)

private theorem constant_eval (S T : List Site) (c : ℚ) : eval S T (mon ∅ ∅ c)=c := by
  simp only [eval,mon,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  unfold score
  split
  · rfl
  · rename_i no
    change ¬ ((∀p∈(∅:Finset Site),p∈S) ∧ (∀p∈(∅:Finset Site),p∈T)) at no
    simp at no

private theorem signed_step (b k : ℕ) :
    (Bonferroni.truncatedSum b (k+1):ℚ)=(Bonferroni.truncatedSum b k:ℚ)+(-1:ℚ)^k*(Bonferroni.binom b k:ℕ) := by
  rw [Bonferroni.truncatedSum]
  push_cast
  congr 2
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ]
    change ((-(_:ℤ):ℤ):ℚ)=_
    push_cast
    rw [ih]
    ring

theorem trunc_eval (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) (J : List Test) (k : ℕ)
    (S T : List Site) (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f)
    (binary : ∀t∈J,obstruction board heavy S T t=0 ∨ obstruction board heavy S T t=1) :
    eval S T (truncPoly board heavy P J k)=(Bonferroni.truncatedSum (countSlots (obstruction board heavy S T) J) k:ℤ)*eval S T P := by
  have append (A B : Poly) : eval S T (A++B)=eval S T A+eval S T B := by simp [eval]
  induction k with
  | zero => simp [truncPoly,eval,Bonferroni.truncatedSum]
  | succ k ih =>
    rw [truncPoly,append,eval_times,constant_eval,ih,order_eval _ _ _ _ _ _ _ hS hT uniq,
      elementary_choose _ _ binary,signed_step]
    ring

/-- The discarded physical mass is controlled by the next actual
fixed-order polynomial. The kept records and both roots can share slots. -/
theorem cutoff_error (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) (J : List Test) (k : ℕ)
    (S T : List Site) (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f)
    (binary : ∀t∈J,obstruction board heavy S T t=0 ∨ obstruction board heavy S T t=1)
    (positive : 0≤eval S T P) :
    |eval S T P * noObstructions board heavy S T J-eval S T (truncPoly board heavy P J k)|≤
      eval S T (orderPoly board heavy P J k) := by
  let b:=countSlots (obstruction board heavy S T) J
  rw [noObstructions,all_zero _ _ binary,trunc_eval _ _ _ _ _ _ _ hS hT uniq binary,
    order_eval _ _ _ _ _ _ _ hS hT uniq,elementary_choose _ _ binary]
  have lo : -((Bonferroni.binom b k:ℕ):ℚ)≤(Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ) := by
    exact_mod_cast (Bonferroni.binomial_remainder b k).1
  have hi : (Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ)≤((Bonferroni.binom b k:ℕ):ℚ) := by
    exact_mod_cast (Bonferroni.binomial_remainder b k).2
  have z:=mul_le_mul_of_nonneg_right (abs_le.mpr ⟨lo,hi⟩) positive
  change |eval S T P*(Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ)*eval S T P|≤_
  calc _ = |((Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ))*eval S T P| := by congr 1;ring
       _ = |(Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ)| * eval S T P := by rw [abs_mul,abs_of_nonneg positive]
       _ ≤ _ := z

theorem cutoff_error_signed (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) (J : List Test) (k : ℕ)
    (S T : List Site) (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f)
    (binary : ∀t∈J,obstruction board heavy S T t=0 ∨ obstruction board heavy S T t=1) :
    |eval S T P * noObstructions board heavy S T J-eval S T (truncPoly board heavy P J k)|≤
      |eval S T (orderPoly board heavy P J k)| := by
  let b:=countSlots (obstruction board heavy S T) J
  rw [noObstructions,all_zero _ _ binary,trunc_eval _ _ _ _ _ _ _ hS hT uniq binary,
    order_eval _ _ _ _ _ _ _ hS hT uniq,elementary_choose _ _ binary]
  have lo : -((Bonferroni.binom b k:ℕ):ℚ)≤(Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ) := by
    exact_mod_cast (Bonferroni.binomial_remainder b k).1
  have hi : (Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ)≤((Bonferroni.binom b k:ℕ):ℚ) := by
    exact_mod_cast (Bonferroni.binomial_remainder b k).2
  change |eval S T P*(Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ)*eval S T P|≤|(Bonferroni.binom b k:ℚ)*eval S T P|
  have eq : eval S T P*(Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ)*eval S T P=
      ((Bonferroni.vacant b:ℚ)-(Bonferroni.truncatedSum b k:ℚ))*eval S T P := by ring
  rw [eq,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) (Bonferroni.binom b k))]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨lo,hi⟩) (abs_nonneg _)

theorem trunc_degree (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) (r : ℕ) (size : bounded P r)
    (J : List Test) (k : ℕ) : bounded (truncPoly board heavy P J k) (r+3*k) := by
  induction k with
  | zero => intro t ht;exact (List.not_mem_nil ht).elim
  | succ k ih =>
    intro t ht
    rcases List.mem_append.mp ht with ok|ok
    · have h:=ih t ok;omega
    · have deg : bounded (mon ∅ ∅ ((-1:ℚ)^k)) 0 := by
        intro u hu;obtain rfl:=List.mem_singleton.mp hu;simp [charge]
      have val:=times_degree deg (order_degree board heavy P r size J k) t ok
      omega

end
end NoFourCircle.ThirdLayer.FixedOrder
