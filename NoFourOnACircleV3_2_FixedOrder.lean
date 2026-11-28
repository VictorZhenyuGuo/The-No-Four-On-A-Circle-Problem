import NoFourOnACircleV3_2_SharedProbe
/-! # Fixed-order expansions for the actual occupied-axis probes

A monomial stores sets of tagged sites. Multiplication takes their unions,
so coincident occurrences of one tag cost only one inclusion probability.
-/
namespace NoFourCircle.ThirdLayer.FixedOrder
open AxisVacancy TwoAxisRoots
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

structure Monomial where
  first : Finset Site
  second : Finset Site
  coeff : ℚ

abbrev Poly := List Monomial
def mon (I Q : Finset Site) (c : ℚ) : Poly := [⟨I,Q,c⟩]
def mulMon (a b : Monomial) : Monomial :=
  ⟨a.first∪b.first,a.second∪b.second,a.coeff*b.coeff⟩
def times (P Q : Poly) := P.flatMap fun a=>Q.map (mulMon a)
def charge (t : Monomial) := t.first.card+t.second.card
private def on (S T : List Site) (t : Monomial) : Prop :=
  (∀p∈t.first,p∈S) ∧ (∀p∈t.second,p∈T)
def score (S T : List Site) (t : Monomial) : ℚ := if on S T t then t.coeff else 0
def eval (S T : List Site) (P : Poly) := (P.map (score S T)).sum

private theorem on_mul (S T : List Site) (a b : Monomial) : on S T (mulMon a b) ↔ on S T a ∧ on S T b := by
  simp [on,mulMon,Finset.mem_union,or_imp,forall_and]
  tauto
private theorem score_mul (S T : List Site) (a b : Monomial) :
    score S T (mulMon a b)=score S T a*score S T b := by
  by_cases x : on S T a <;> by_cases y : on S T b <;> simp only [score,on_mul,x,y,and_self,
    false_and,and_false,ite_true,ite_false,zero_mul,mul_zero]; rfl
private theorem scaled {A : Type} (L : List A) (g : A→ℚ) (c : ℚ) :
    (L.map (fun x=>c*g x)).sum=c*(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih,mul_add]

theorem eval_times (S T : List Site) (P Q : Poly) :
    eval S T (times P Q)=eval S T P*eval S T Q := by
  induction P with
  | nil => simp [times,eval]
  | cons x P ih =>
    simp only [times,eval,List.flatMap_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,
      score_mul,List.map_cons,List.sum_cons,scaled,add_mul] at ih ⊢
    rw [ih]

private theorem eval_sum {A : Type} (xs : List A) (g : A→Poly) (S T : List Site) :
    eval S T (xs.flatMap g)=(xs.map (fun a=>eval S T (g a))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,eval,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

def atom (label : Bool) (p : Site) : Poly := if label then mon ∅ {p} 1 else mon {p} ∅ 1
def occupancyPoly (board : Finset Site) (heavy : Site→Site→Bool) (a : Axis) : Poly :=
  (reflectedPairs board heavy a).toList.map (fun g=> ⟨{g.1},{g.2},1⟩)
def blockPoly (board : Finset Site) (heavy : Site→Site→Bool) (p : Site) (d : Direction)
    (label : Bool) : Poly :=
  ((board.filter (fun u=>u≠p ∧ aligned d p u=true)).toList).flatMap fun u=>
    times (atom label u) (occupancyPoly board heavy (ProbeGraph.axisOf p u))

def neg (P : Poly) := P.map (fun t=> {t with coeff := -t.coeff})
def vacancyPoly (board : Finset Site) (heavy : Site→Site→Bool) (a : Axis) :=
  (mon ∅ ∅ 1) ++ neg (occupancyPoly board heavy a)

theorem eval_occupancy (board : Finset Site) (heavy : Site→Site→Bool) (a : Axis) (S T : List Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) :
    eval S T (occupancyPoly board heavy a)=1-vacancy heavy S T a := by
  rw [one_minus_vacancy board heavy a S T hS hT uniq]
  have z (g : Chord) : score S T ⟨{g.1},{g.2},1⟩=singleHit S T g := by simp [on,score,singleHit]
  simp only [occupancyPoly,eval,List.map_map,Function.comp_def,z]
  simp

private theorem eval_neg (S T : List Site) (P : Poly) : eval S T (neg P)= -eval S T P := by
  induction P with
  | nil => simp [neg,eval]
  | cons t P ih =>
    have byTerm : score S T {t with coeff := -t.coeff}= -(score S T t) := by
      simp only [score,on]; split <;> simp
    simp only [neg,eval,List.map_cons,List.sum_cons,byTerm] at ih ⊢
    rw [ih];ring

theorem eval_vacancy (board : Finset Site) (heavy : Site→Site→Bool) (a : Axis) (S T : List Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) :
    eval S T (vacancyPoly board heavy a)=vacancy heavy S T a := by
  have append (P Q : Poly) : eval S T (P++Q)=eval S T P+eval S T Q := by simp [eval]
  rw [vacancyPoly,append,eval_neg,eval_occupancy board heavy a S T hS hT uniq]
  have one : eval S T (mon ∅ ∅ 1)=1 := by simp [eval,mon,score,on]
  rw [one];ring

/-- A single positive B_{p,d,i} expanded in the actual two-layer model. -/
theorem eval_block (board : Finset Site) (heavy : Site→Site→Bool) (p : Site) (d : Direction)
    (label : Bool) (S T : List Site) (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) :
    eval S T (blockPoly board heavy p d label) =
      ∑u∈board.filter (fun u=>u≠p ∧ aligned d p u=true),
        (if u∈(if label then T else S) then 1 else 0)*(1-vacancy heavy S T (ProbeGraph.axisOf p u)) := by
  have atq (u) : eval S T (atom label u) = (if u∈(if label then T else S) then 1 else 0) := by
    cases label <;> simp [atom,eval,mon,score,on]
  rw [blockPoly,eval_sum]
  simp_rw [eval_times,atq,eval_occupancy _ _ _ _ _ hS hT (uniq _)]
  simp

def bounded (P : Poly) (k : ℕ) := ∀t∈P,charge t≤k

theorem times_degree {P Q : Poly} {a b : ℕ} (p : bounded P a) (q : bounded Q b) :
    bounded (times P Q) (a+b) := by
  intro t ht
  obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp ht
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
  have card := Nat.add_le_add (Finset.card_union_le x.first y.first) (Finset.card_union_le x.second y.second)
  obtain xp := p _ hx; obtain yp := q _ hy
  simp only [charge,mulMon] at *
  omega

theorem block_degree (board : Finset Site) (heavy : Site→Site→Bool) (p : Site) (d : Direction)
    (label : Bool) : bounded (blockPoly board heavy p d label) 3 := by
  intro t ht
  obtain ⟨u,_,h⟩ := List.mem_flatMap.mp ht
  apply times_degree (a:=1) (b:=2) _ _ t h
  · intro z hz
    cases label <;> simp only [atom,mon,ite_true,ite_false,Bool.false_eq_true,List.mem_singleton] at hz <;> subst z <;> simp [charge]
  · intro z hz
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
    simp [charge]

structure Test where
  root : Site
  dir : Direction
  label : Bool

def fixedOrder (board : Finset Site) (heavy : Site→Site→Bool) (basePoly : Poly) (J : List Test) :=
  J.foldr (fun t P=>times (blockPoly board heavy t.root t.dir t.label) P) basePoly

theorem fixed_order_degree (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) (h : ℕ)
    (pre : bounded P h) (J : List Test) : bounded (fixedOrder board heavy P J) (h+3*J.length) := by
  induction J with
  | nil => simpa [fixedOrder] using pre
  | cons t J ih =>
    simpa only [fixedOrder,List.foldr_cons,List.length_cons, Nat.mul_succ,Nat.add_comm 3,
      Nat.add_assoc] using times_degree (block_degree board heavy t.root t.dir t.label) ih

def predicted (P : Poly) (L : Finset Site→Finset Site→ℚ) :=
  (P.map (fun t=>t.coeff*L t.first t.second)).sum

def cost (P : Poly) (n : ℕ) := (P.map (fun t=>|t.coeff|/(n:ℚ)^(charge t))).sum

theorem eval_mean {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site) (P : Poly) :
    (∑o∈O, μ o*eval (S o) (T o) P) = predicted P (SharedProbe.prob O μ S T) := by
  induction P with
  | nil => simp [eval,predicted]
  | cons t P ih =>
    have term (o) : μ o*score (S o) (T o) t = t.coeff*(if on (S o) (T o) t then μ o else 0) := by
      unfold score
      split <;> ring
    change (∑o∈O,μ o*(score (S o) (T o) t+eval (S o) (T o) P))=_
    simp only [mul_add,Finset.sum_add_distrib,ih,term,←Finset.mul_sum]
    rfl

private theorem pred_error (P : Poly) (L R : Finset Site→Finset Site→ℚ) (n : ℕ) (e : ℚ)
    (bound : ∀t∈P, |L t.first t.second-R t.first t.second|≤e/(n:ℚ)^(charge t)) :
    |predicted P L-predicted P R|≤e*cost P n := by
  induction P with
  | nil => simp [predicted,cost]
  | cons t P ih =>
    have tail := ih (fun u hu=>bound u (List.mem_cons_of_mem t hu))
    have cab := mul_le_mul_of_nonneg_left (bound t List.mem_cons_self) (abs_nonneg t.coeff)
    have front : |t.coeff*L t.first t.second-t.coeff*R t.first t.second| ≤ e*(|t.coeff|/(n:ℚ)^(charge t)) := by
      rw [←mul_sub,abs_mul]
      exact cab.trans_eq (by ring)
    calc
      _ = |(t.coeff*L t.first t.second-t.coeff*R t.first t.second)+(predicted P L-predicted P R)| := by
        congr 1
        change t.coeff*L t.first t.second+predicted P L-(t.coeff*R t.first t.second+predicted P R)=_
        ring
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add front tail).trans_eq (by
        change _=e*(|t.coeff|/(n:ℚ)^(charge t)+cost P n)
        ring))

/-- The actual fixed-order signed contribution from any chosen family of
ordinary tests at either root follows from the joint two-layer inclusion
estimate through order baseDegree+3|J|. The error retains the exact
weighted coefficient cost after merging repeated sites. -/
theorem fixed_order_transfer {Ω : Type*} (O : Finset Ω) (μ : Ω→ℚ) (S T : Ω→List Site)
    (board : Finset Site) (heavy : Site→Site→Bool) (P : Poly) (h : ℕ) (pre : bounded P h)
    (J : List Test) (L : Finset Site→Finset Site→ℚ) (n : ℕ) (e : ℚ)
    (inclusion : ∀I Q : Finset Site,I.card+Q.card≤h+3*J.length →
          |SharedProbe.prob O μ S T I Q-L I Q|≤e/(n:ℚ)^(I.card+Q.card)) :
    let F := fixedOrder board heavy P J
    |(∑o∈O,μ o*eval (S o) (T o) F)-predicted F L|≤e*cost F n := by
  dsimp only
  rw [eval_mean]
  exact pred_error _ _ _ _ _ (fun t ht=>inclusion _ _ (fixed_order_degree board heavy P h pre J t ht))

end
end NoFourCircle.ThirdLayer.FixedOrder
