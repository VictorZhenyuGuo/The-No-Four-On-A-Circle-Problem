import NoFourOnACircleV3_2_JointRecords

/-! # Exact projection of unused marks in the independent line calculation -/
namespace NoFourCircle.FrozenLine
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

inductive Request (ι : Type*) where
  | absent
  | fixed (x : ι)
  | free
  deriving DecidableEq

def Request.allowed {ι : Type*} [Fintype ι] [DecidableEq ι] : Request ι→Finset (Option ι)
  | .absent => {none}
  | .fixed x => {some x}
  | .free => Finset.univ.image some

def Request.pins {ι : Type*} : Request ι→ℕ
  | .fixed _ => 1
  | _ => 0

def Request.mass {ι : Type*} [Fintype ι] (r : Request ι) (f : Option ι→ℚ) :=
  match r with
  | .absent => f none
  | .fixed x => f (some x)
  | .free => ∑i,f (some i)

theorem sum_allowed {ι : Type*} [Fintype ι] [DecidableEq ι] (r : Request ι) (f : Option ι→ℚ) :
    (∑x∈r.allowed,f x)=r.mass f := by
  cases r with
  | absent => simp [Request.allowed,Request.mass]
  | fixed i => simp [Request.allowed,Request.mass]
  | free => rw [Request.allowed,Finset.sum_image (fun _ _ _ _ h=>Option.some.inj h)];rfl

private theorem kernel_bounds {n d p} (H : ℚ) (hp : 2<H) (u v : line n d p) : 0≤K n H d u v ∧ K n H d u v≤H := by
  unfold K;split
  · exact AxisAssignments.AllLine.grid_kernel_bounds _ hp _ _ _
  · exact ⟨zero_le_one,by linarith⟩

/-- Unused partners sum out with factor at most one. The factor H is needed
only on a line for which both labels have been fixed. -/
theorem project_line {n d p} (α β H : ℚ) (a0 : 0≤α) (a1 : α≤1) (b0 : 0≤β) (b1 : β≤1)
    (hp : 2<H) (nn : 0<n) (nz : d.x≠0 ∨ d.y≠0) (s t : Request (line n d p)) :
    s.mass (fun x=>t.mass (fun y=>atom α β H x y)) ≤ H^(s.pins*t.pins)/(n:ℚ)^(s.pins+t.pins) := by
  let L:=line n d p
  let N:ℚ:=Fintype.card L
  let a:ℚ:=α/n
  let b:ℚ:=β/n
  have nr : (0:ℚ)<n := by exact_mod_cast nn
  have nCap : Fintype.card L≤n:=by rw [Fintype.card_coe];exact (List.toFinset_card_le _).trans (line_choice_count p d nz)
  have cap : N≤n:=by dsimp only [N];exact_mod_cast nCap
  have n0 : 0≤N:=by dsimp only [N];positivity
  have an : 0≤a:=div_nonneg a0 nr.le
  have bn : 0≤b:=div_nonneg b0 nr.le
  have aU : a≤1/n := div_le_div_of_nonneg_right a1 nr.le
  have bU : b≤1/n := div_le_div_of_nonneg_right b1 nr.le
  have aN : a*N≤1 := (mul_le_mul aU cap n0 (by positivity)).trans_eq (by field_simp)
  have bN : b*N≤1 := (mul_le_mul bU cap n0 (by positivity)).trans_eq (by field_simp)
  have sr (u : L) : (∑v : L,a*b*K n H d u v)=a*b*N := by rw [←Finset.mul_sum,row H hp u]
  have sc (v : L) : (∑u : L,a*b*K n H d u v)=a*b*N := by rw [←Finset.mul_sum,col H hp v]
  have single (a' : ℚ) : (∑_ : L,a')=N*a':=by simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,N]
  cases s with
  | absent =>
    cases t with
    | absent => norm_num [Request.mass,Request.pins,atom]
    | fixed v => simpa [Request.mass,Request.pins,atom] using bU
    | free => change (∑_ : L,b)≤H^0/(n:ℚ)^0;rw [single,mul_comm,pow_zero,pow_zero,div_one];exact bN
  | fixed u =>
    cases t with
    | absent => simpa [Request.mass,Request.pins,atom] using aU
    | fixed v =>
      change a*b*K n H d u v≤H^1/(n:ℚ)^2
      have h:=kernel_bounds H hp u v
      have ab := mul_le_mul aU bU bn (by positivity)
      apply (mul_le_mul ab h.2 h.1 (by positivity)).trans_eq
      rw [pow_one,pow_two,div_mul_div_comm];ring
    | free =>
      change (∑v : L,a*b*K n H d u v)≤H^0/(n:ℚ)^1
      rw [sr,mul_assoc,pow_zero,pow_one];exact (mul_le_mul_of_nonneg_left bN an).trans (by simpa using aU)
  | free =>
    cases t with
    | absent => change (∑_ : L,a)≤H^0/(n:ℚ)^0;rw [single,mul_comm,pow_zero,pow_zero,div_one];exact aN
    | fixed v =>
      change (∑u : L,a*b*K n H d u v)≤H^0/(n:ℚ)^1
      rw [sc,show a*b*N=b*(a*N) by ring,pow_zero,pow_one];exact (mul_le_mul_of_nonneg_left aN bn).trans (by simpa using bU)
    | free =>
      change (∑u : L,∑v : L,a*b*K n H d u v)≤H^0/(n:ℚ)^0
      simp_rw [sr,single];rw [pow_zero,pow_zero,div_one,show N*(a*b*N)=(a*N)*(b*N) by ring]
      exact (mul_le_mul aN bN (mul_nonneg bn n0) zero_le_one).trans_eq (by ring)

abbrev Requirements {n} (r : Demand n) := Request (line n r.d r.p) × Request (line n r.d r.p)

def requested {ι : Type*} [Fintype ι] {n} {r : ι→Demand n} (t : ∀i,Requirements (r i)) :=
  Fintype.piFinset (fun i=>(t i).1.allowed ×ˢ (t i).2.allowed)

/-- Every line is integrated with its own stochastic kernel, including both
endpoints of any retained witness. The result has one denominator n per pin. -/
theorem project_family {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (α β H : ℚ)
    (a0 : 0≤α) (a1 : α≤1) (b0 : 0≤β) (b1 : β≤1) (hp : 2<H) (nn : 0<n)
    (nz : ∀i,(r i).d.x≠0 ∨ (r i).d.y≠0) (t : ∀i,Requirements (r i)) :
    (∑u∈requested t,∏i,atom α β H (u i).1 (u i).2) ≤
      H^(∑i,(t i).1.pins*(t i).2.pins)/(n:ℚ)^(∑i,((t i).1.pins+(t i).2.pins)) := by
  let wt := fun i (v : Entry (r i))=>atom α β H v.1 v.2
  have pos i (v : Entry (r i)) : 0≤wt i v:=by
    rcases v with ⟨x,y⟩
    cases x with
    | none => cases y with
              | none => exact zero_le_one
              | some _ => exact div_nonneg b0 (Nat.cast_nonneg n)
    | some x => cases y with
                | none => exact div_nonneg a0 (Nat.cast_nonneg n)
                | some y => exact mul_nonneg (mul_nonneg (div_nonneg a0 (Nat.cast_nonneg n)) (div_nonneg b0 (Nat.cast_nonneg n))) (kernel_bounds H hp x y).1
  let options i := (t i).1.allowed ×ˢ (t i).2.allowed
  have entry i : (∑v∈options i,wt i v)≤H^((t i).1.pins*(t i).2.pins)/(n:ℚ)^((t i).1.pins+(t i).2.pins) := by
    rw [Finset.sum_product];simp_rw [sum_allowed];exact project_line α β H a0 a1 b0 b1 hp nn (nz i) _ _
  change (∑u∈Fintype.piFinset options,∏i,wt i (u i))≤_
  rw [←Finset.prod_univ_sum options wt]
  apply (Finset.prod_le_prod (fun i _=>Finset.sum_nonneg (fun v _=>pos i v)) (fun i _=>entry i)).trans_eq
  simp [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]

end
end NoFourCircle.FrozenLine
