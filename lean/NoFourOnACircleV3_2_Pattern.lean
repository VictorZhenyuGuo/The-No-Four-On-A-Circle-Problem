import NoFourOnACircleV3_1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace NoFourCircle.JointPattern
open Finset
variable {α Ω : Type*} [DecidableEq α]

/-- A supporting line, with the coefficient K−1 at each free site.
Using coefficient zero at an omitted root keeps the full geometric line. -/
structure Slot (α : Type*) where
  line : Finset α
  coeff : α → ℚ

def eval (P : Finset α → ℚ) : List (Slot α) → Finset α → ℚ
  | [], E => P E
  | l::ls, E => eval P ls E + ∑ x ∈ l.line, l.coeff x * eval P ls (insert x E)

def refProd (μ : ℚ) : List (Slot α) → ℚ
  | [] => 1
  | l::ls => (1+μ*∑ x ∈ l.line, l.coeff x)*refProd μ ls

def event (M E : Finset α) : ℚ := if E ⊆ M then 1 else 0

def marginal (out : Finset Ω) (w : Ω→ℚ) (chosen : Ω→Finset α) (E : Finset α) :=
  ∑ o ∈ out, w o * event (chosen o) E

def weight (M : Finset α) : List (Slot α) → ℚ
  | [] => 1
  | l::ls => (1+∑ x ∈ l.line, l.coeff x*event M {x}) * weight M ls

private theorem add_one_site (M E : Finset α) (x : α) :
    event M (insert x E)=event M {x}*event M E := by
  by_cases h : x∈M <;> by_cases e : E⊆M <;> simp [event,Finset.insert_subset_iff,h,e]

/-- Polynomial expansion on the same history for every requested root/direction. -/
theorem joint_weight (out : Finset Ω) (w : Ω→ℚ) (chosen : Ω→Finset α)
    (ls : List (Slot α)) (E : Finset α) :
    eval (marginal out w chosen) ls E=∑ o ∈ out,w o*event (chosen o) E*weight (chosen o) ls := by
  induction ls generalizing E with
  | nil => simp [eval,marginal,weight]
  | cons l ls ih =>
    simp only [eval,ih,weight,Finset.mul_sum]
    rw [Finset.sum_comm,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    simp only [add_one_site]
    rw [add_mul,mul_add,one_mul,Finset.sum_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring

/-- For one matching, the sum of all one-site extensions on a heavy line is
at most the probability of its prefix, including after an exceptional mark. -/
theorem line_mass (out : Finset Ω) (w : Ω→ℚ) (chosen : Ω→Finset α)
    (w0 : ∀o∈out,0≤w o) (l : Slot α)
    (matchLine : ∀o∈out, (l.line ∩ chosen o).card≤1) (E : Finset α) :
    (∑ x ∈ l.line, marginal out w chosen (insert x E))≤marginal out w chosen E := by
  classical
  simp only [marginal]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro o ho
  have count : (∑ x ∈ l.line, event (chosen o) {x})≤1 := by
    have eq : (∑ x ∈ l.line, event (chosen o) {x})= ((l.line ∩ chosen o).card : ℚ) := by
      simp [event]
    rw [eq]
    exact_mod_cast matchLine o ho
  simp only [add_one_site]
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul,←Finset.mul_sum]
  have e0 : 0≤event (chosen o) E := by unfold event;split <;> norm_num
  simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count (w0 _ ho)) e0

private theorem abs_eval (P : Finset α→ℚ) (p0 : ∀E,0≤P E) (H : ℚ) (hH : 0≤H)
    (ls : List (Slot α)) (coeff : ∀l∈ls,∀x∈l.line,|l.coeff x|≤H)
    (row : ∀l∈ls,∀E,(∑ x ∈ l.line, P (insert x E))≤P E) (E : Finset α) :
    |eval P ls E|≤(1+H)^ls.length*P E := by
  induction ls generalizing E with
  | nil => simp [eval, abs_of_nonneg (p0 E)]
  | cons l ls ih =>
    let B := (1+H)^ls.length
    have bp : 0≤B := by dsimp [B]; positivity
    have tail := ih (fun i hi=>coeff i (by simp [hi])) (fun i hi=>row i (by simp [hi]))
    have add : |∑ x ∈ l.line,l.coeff x*eval P ls (insert x E)| ≤ (H*B)*P E := by
      calc
        _ ≤ ∑ x ∈ l.line, |l.coeff x*eval P ls (insert x E)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ l.line,(H*B)*P (insert x E) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [abs_mul,mul_assoc]
          exact mul_le_mul (coeff _ (by simp) x hx) (tail _) (abs_nonneg _) hH
        _ = (H*B)*∑ x ∈ l.line,P (insert x E) := (Finset.mul_sum ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (row _ (by simp) E) (mul_nonneg hH bp)
    calc
      _ ≤ |eval P ls E|+|∑ x ∈ l.line,l.coeff x*eval P ls (insert x E)| := abs_add_le .. 
      _ ≤ B*P E+(H*B)*P E := add_le_add (tail _) add
      _ = _ := by simp [B,pow_succ];ring

omit [DecidableEq α] in
private theorem abs_ref (μ H : ℚ) (mp : 0≤μ) (hH : 0≤H)
    (ls : List (Slot α)) (coeff : ∀l∈ls,∀x∈l.line,|l.coeff x|≤H)
    (size : ∀l∈ls, (l.line.card:ℚ)*μ≤1) :
    |refProd μ ls|≤(1+H)^ls.length := by
  induction ls with
  | nil => simp [refProd]
  | cons l ls ih =>
    have cap : |(∑x∈l.line,l.coeff x)|≤l.line.card*H := by
      calc
        _ ≤ ∑x∈l.line,|l.coeff x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x∈l.line,H := Finset.sum_le_sum (fun x hx=>coeff _ (by simp) x hx)
        _ = _ := by simp
    have one : |1+μ*∑x∈l.line,l.coeff x| ≤ 1+H := by
      have m := mul_le_mul_of_nonneg_left cap mp
      have n := mul_le_mul_of_nonneg_right (size l (by simp)) hH
      have t := abs_add_le (1:ℚ) (μ*∑x∈l.line,l.coeff x)
      rw [abs_mul,abs_of_nonneg mp,abs_one] at t
      linarith only [t, le_trans m (show μ*(↑l.line.card*H) ≤ H by nlinarith only [n])]
    simp only [refProd,abs_mul,List.length_cons,pow_succ]
    rw [mul_comm ((1+H)^ls.length)]
    exact mul_le_mul one (ih (fun i hi=>coeff i (by simp [hi])) (fun i hi=>size i (by simp [hi]))) (abs_nonneg _) (by positivity)



/-- Marks selected on an earlier line must miss each complete later
carrier. This gives a fresh site at the first exceptional choice. -/
def Ready (ok : Finset α → Prop) (E : Finset α) (ls : List (Slot α)) :=
  ok E ∧ ∀l∈ls,Disjoint E l.line

private noncomputable def forbidden (rel : α→α→Prop) [DecidableRel rel] (E : Finset α)
    (l : Slot α) (ls : List (Slot α)) : Finset α := by
  letI : DecidableEq (Slot α) := Classical.decEq _
  exact E.biUnion (fun y => l.line.filter (rel y)) ∪
    ls.toFinset.biUnion (fun t => l.line ∩ t.line)

private theorem forbidden_bound (rel : α→α→Prop) [DecidableRel rel] (E : Finset α) (l : Slot α)
    (ls : List (Slot α)) (m : ℕ)
    (conflict : ∀y∈E, (l.line.filter (rel y)).card≤m)
    (cross : ∀t∈ls,(l.line ∩ t.line).card≤1) :
    (forbidden rel E l ls).card≤E.card*m+ls.length := by
  classical
  unfold forbidden
  refine (Finset.card_union_le ..).trans (Nat.add_le_add ?_ ?_)
  · apply Finset.card_biUnion_le_card_mul
    exact conflict
  · have h:=Finset.card_biUnion_le_card_mul ls.toFinset (fun t=>l.line ∩ t.line) 1
      (fun t ht=>cross t (List.mem_toFinset.mp ht))
    exact (by simpa using h : (ls.toFinset.biUnion (fun t=>l.line ∩ t.line)).card≤ls.toFinset.card).trans
      (List.toFinset_card_le _)

private theorem successor (rel : α→α→Prop) [DecidableRel rel] (ok : Finset α→Prop)
    (E : Finset α)
    (l : Slot α) (ls : List (Slot α)) (r : Ready ok E (l::ls)) (x : α) (hx : x∈l.line)
    (extend : ok E → (∀y∈E,¬rel y x) → ok (insert x E))
    (fresh : x∉forbidden rel E l ls) : Ready ok (insert x E) ls := by
  classical
  simp only [forbidden,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_inter,List.mem_toFinset] at fresh
  refine ⟨extend r.1 (fun y hy hyx=>fresh (.inl ⟨y,hy,hx,hyx⟩)),?_⟩
  intro t ht
  rw [Finset.disjoint_left]
  intro y hy hyt
  rcases Finset.mem_insert.mp hy with e|he
  · subst y
    exact fresh (.inr ⟨t,ht,hx,hyt⟩)
  · exact Finset.disjoint_left.mp (r.2 t (.tail _ ht)) he hyt

/-- Explicit signed simultaneous transfer for any number of distinct free
supporting lines. The conclusion follows from the usual first-layer joint
inclusion estimate on compatible sets and a one-point guard on intersections
with each old site's heavy lines. No independence between line factors is
assumed. -/
theorem free_product_error (P : Finset α→ℚ) (ok : Finset α→Prop) (rel : α→α→Prop)
    [DecidableRel rel] (cap m : ℕ) (μ H eps : ℚ) (mp : 0≤μ) (hp : 0≤H) (ep : 0≤eps)
    (p0 : ∀E,0≤P E)
    (envelope : ∀E : Finset α,E.card≤cap → P E≤2*μ^E.card)
    (matching : ∀E : Finset α,E.card≤cap → ok E → |P E-μ^E.card|≤eps*μ^E.card)
    (ambient : Finset α) (extend : ∀E x,x∈ambient → ok E → (∀y∈E,¬rel y x) → ok (insert x E))
    (ls : List (Slot α)) (E : Finset α) (ready : Ready ok E ls)
    (inside : ∀l∈ls,l.line⊆ambient) (limit : E.card+ls.length≤cap)
    (pairs : ls.Pairwise (fun l t => (l.line ∩ t.line).card≤1))
    (inc : ∀l∈ls,∀y∉l.line,(l.line.filter (rel y)).card≤m)
    (coeff : ∀l∈ls,∀x∈l.line,|l.coeff x|≤H)
    (size : ∀l∈ls,(l.line.card:ℚ)*μ≤1)
    (row : ∀l∈ls,∀F,(∑ x ∈ l.line,P (insert x F))≤P F) :
    |eval P ls E-μ^E.card*refProd μ ls| ≤
      μ^E.card*(1+H)^ls.length*(eps+ls.length*(3*(cap*(m+1):ℕ)*H*μ)) := by
  classical
  let charge : ℚ := 3*(cap*(m+1):ℕ)*H*μ
  have cp : 0≤charge := by dsimp [charge]; positivity
  induction ls generalizing E with
  | nil =>
    simpa only [eval,refProd,List.length_nil,pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero,
      mul_comm (μ^E.card) eps] using matching E (by simpa using limit) ready.1
  | cons l ls ih =>
    have pr := List.pairwise_cons.mp pairs
    have inc' := fun t ht=>inc t (List.mem_cons_of_mem l ht)
    have coeff' := fun t ht=>coeff t (List.mem_cons_of_mem l ht)
    have size' := fun t ht=>size t (List.mem_cons_of_mem l ht)
    have row' := fun t ht=>row t (List.mem_cons_of_mem l ht)
    have tail := fun F r lim=> ih F r (fun l hl=> inside l (.tail _ hl)) lim pr.2 inc' coeff' size' row'
    let A := μ^E.card
    let B := (1+H)^ls.length
    let K := eps+(ls.length:ℚ)*charge
    let X := forbidden rel E l ls
    have a0 : 0≤A := by dsimp [A]; positivity
    have b0 : 0≤B := by dsimp [B]; positivity
    have k0 : 0≤K := by dsimp [K]; positivity
    have ne (x) (hx : x∈l.line) : x∉E := fun h=>Finset.disjoint_left.mp (ready.2 l (.head _)) h hx
    have xn : X.card≤cap*(m+1) := by
      have cnt := forbidden_bound rel E l ls m
        (fun y hy=>inc l (.head _) y (fun z=>ne y z hy)) pr.1
      dsimp [X]
      refine cnt.trans ?_
      rw [Nat.mul_add,Nat.mul_one]
      have : E.card≤cap := by simp only [List.length_cons] at limit;omega
      exact Nat.add_le_add (Nat.mul_le_mul_right m this) (by simp only [List.length_cons] at limit;omega)
    have ca (x) (hx : x∈l.line) := Finset.card_insert_of_notMem (ne x hx)
    have la : |eval P ls E-A*refProd μ ls|≤A*B*K :=
      tail E ⟨ready.1,fun t ht=>ready.2 t (.tail _ ht)⟩ (by simp only [List.length_cons] at limit;omega)
    have term (x) (hx : x∈l.line) :
        |l.coeff x*(eval P ls (insert x E)-(A*μ)*refProd μ ls)| ≤
          H*(A*μ)*B*K + (if x∈X then 3*H*(A*μ)*B else 0) := by
      rw [abs_mul]
      have hX : (insert x E).card+ls.length≤cap := by rw [ca _ hx];simp only [List.length_cons] at limit;omega
      by_cases bad : x∈X
      · rw [if_pos bad]
        have p := envelope (insert x E) (by omega)
        rw [ca _ hx,pow_succ] at p
        have ae := abs_eval P p0 H hp ls coeff' row' (insert x E)
        have ar := abs_ref μ H mp hp ls coeff' size'
        have goal1 : |eval P ls (insert x E)| ≤ B*(2*(A*μ)) :=
          ae.trans (mul_le_mul_of_nonneg_left p b0)
        have goal2 : |(A*μ)*refProd μ ls| ≤ (A*μ)*B := by
          rw [abs_mul,abs_of_nonneg (mul_nonneg a0 mp)]
          exact mul_le_mul_of_nonneg_left ar (mul_nonneg a0 mp)
        have t := (abs_sub _ _).trans (add_le_add goal1 goal2)
        have m1 := mul_le_mul (coeff l (.head _) x hx) t (abs_nonneg _) hp
        have pos : 0≤H*(A*μ)*B*K := by positivity
        linarith only [m1,pos]
      · rw [if_neg bad,add_zero]
        have t := tail (insert x E) (successor rel ok E l ls ready x hx (extend E x (inside l (.head _) hx)) bad) hX
        rw [ca _ hx,pow_succ] at t
        have m1 := mul_le_mul (coeff l (.head _) x hx) t (abs_nonneg _) hp
        change |l.coeff x| * |eval P ls (insert x E)-(A*μ)*refProd μ ls| ≤ H*((A*μ)*B*K) at m1
        linarith only [m1]
    have bounds := Finset.sum_le_sum term
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_mem] at bounds
    have inter : (l.line ∩ X).card≤cap*(m+1) :=
      (Finset.card_le_card Finset.inter_subset_right).trans xn
    let T := refProd μ ls
    have eq : eval P (l::ls) E-μ^E.card*refProd μ (l::ls)=
        (eval P ls E-A*T) + ∑x∈l.line,l.coeff x*(eval P ls (insert x E)- (A*μ)*T) := by
      simp only [eval,refProd,T,A,mul_sub,Finset.sum_sub_distrib]
      rw [←Finset.sum_mul]
      ring
    rw [eq]
    have tri := (abs_add_le (eval P ls E-A*T) _).trans
      (add_le_add la ((Finset.abs_sum_le_sum_abs _ _).trans bounds))
    simp only [Finset.sum_const,nsmul_eq_mul] at tri
    have d := size l (.head _)
    have d1 := mul_le_mul_of_nonneg_right d (show 0≤H*A*B*K by positivity)
    have d2 := mul_le_mul_of_nonneg_right
      (show ((l.line ∩ X).card:ℚ)≤(cap*(m+1):ℕ) by exact_mod_cast inter)
      (show 0≤3*H*(A*μ)*B by positivity)
    change |eval P ls E-A*T+∑x∈l.line,l.coeff x*(eval P ls (insert x E)-A*μ*T)| ≤ _
    refine tri.trans ?_
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    change _ ≤ A*(B*(1+H))*(eps+(↑ls.length+1)*charge)
    have lhs : A*B*K + (↑l.line.card*(H*(A*μ)*B*K) + ↑(l.line ∩ X).card*(3*H*(A*μ)*B)) ≤
        A*B*(1+H)*K + A*B*charge := by
      dsimp only [charge]
      nlinarith only [d1,d2]
    refine lhs.trans ?_
    have extra : 0≤A*B*H*charge := by positivity
    dsimp only [K]
    nlinarith only [extra]

namespace Grid
open RootTestGeometry
open AxisAssignments
open AxisAssignments.AllLine

abbrev Dir := FourDirectionLaw.SpecialDirection

def dir : Dir → GridPoint
  | .row => ⟨1,0⟩
  | .column => ⟨0,1⟩
  | .rising => ⟨1,1⟩
  | .falling => ⟨1,-1⟩

theorem dir_nonzero (e : Dir) : (dir e).x≠0 ∨ (dir e).y≠0 := by cases e <;> decide

def board (n : ℕ) := (squarePoints n).toFinset

structure Line where
  root : GridPoint
  direction : Dir
  deriving DecidableEq

def Line.carrier (l : Line) (n : ℕ) := (lineSites n (dir l.direction) l.root).toFinset
def Line.slot (l : Line) (n : ℕ) (H : ℚ) : Slot GridPoint :=
  ⟨l.carrier n, fun x => if x=l.root then 0 else gridKernel n H l.root (dir l.direction) x-1⟩

theorem mem_carrier {l : Line} {n x} : x∈l.carrier n ↔ x∈board n ∧ parallel (dir l.direction) l.root x := by
  simp [Line.carrier,board,lineSites]

theorem carrier_size (l : Line) (n : ℕ) : (l.carrier n).card≤n :=
  (List.toFinset_card_le _).trans (line_choice_count l.root (dir _) (dir_nonzero _))

def distinctLines (a b : Line) := a.direction≠b.direction ∨ ¬parallel (dir a.direction) a.root b.root

theorem separated (a b : Line) (n : ℕ) (distinct : distinctLines a b) :
    ((a.carrier n) ∩ (b.carrier n)).card≤1 := by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨a₁,b₁⟩:=Finset.mem_inter.mp hx
  obtain ⟨a₂,b₂⟩:=Finset.mem_inter.mp hy
  have ax := (mem_carrier.mp a₁).2
  have ay := (mem_carrier.mp a₂).2
  have bx := (mem_carrier.mp b₁).2
  have by' := (mem_carrier.mp b₂).2
  by_cases eq : a.direction=b.direction
  · have off := distinct.resolve_left (fun h=>h eq)
    rw [←eq] at bx
    exfalso
    apply off
    unfold parallel at *
    linarith only [ax,bx]
  · apply line_intersection_unique _ ax ay bx by'
    cases e : a.direction <;> cases f : b.direction <;> simp_all [dir]

def heavy (n : ℕ) (ds : Finset GridPoint) (y x : GridPoint) :=
  y∈board n ∧ ∃d∈ds,parallel d y x

instance (n : ℕ) (ds : Finset GridPoint) : DecidableRel (heavy n ds) := by
  intro y x;unfold heavy;infer_instance

theorem conflict_count (n : ℕ) (ds : Finset GridPoint) (nonzero : ∀d∈ds,d.x≠0 ∨ d.y≠0)
    (l : Line) (y : GridPoint) (outside : y∉l.carrier n) :
    ((l.carrier n).filter (heavy n ds y)).card≤ds.card+1 := by
  by_cases hy : y∈board n
  · have off : ¬parallel (dir l.direction) l.root y := fun q=>outside (mem_carrier.mpr ⟨hy,q⟩)
    let choices (d : GridPoint) :=
      ((sites n l.root (dir l.direction)).filter (fun x=>decide (parallel d y x))).toFinset
    have cb (d) (hd : d∈ds) : (choices d).card≤1 :=
      (List.toFinset_card_le _).trans (off_line_choices n _ _ _ _ (nonzero _ hd) off)
    have sub : (l.carrier n).filter (heavy n ds y) ⊆ insert l.root (ds.biUnion choices) := by
      intro x hx
      obtain ⟨xc,_,d,hd,align⟩ := Finset.mem_filter.mp hx
      by_cases e : x=l.root
      · simp [e]
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        refine ⟨d,hd,?_⟩
        simpa only [choices,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,sites] using
          (show (x∈lineSites n (dir l.direction) l.root ∧ x≠l.root) ∧ parallel d y x from
            ⟨⟨List.mem_toFinset.mp xc,e⟩,align⟩)
    have h := Finset.card_biUnion_le_card_mul ds choices 1 cb
    have q := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
    omega
  · have zero : (l.carrier n).filter (heavy n ds y)=∅ := by ext x;simp [heavy,hy]
    simp [zero]

theorem coeff_bound (l : Line) (n : ℕ) {H : ℚ} (hp : 2<H) (x : GridPoint) :
    |(l.slot n H).coeff x|≤H := by
  unfold Line.slot
  by_cases eq : x=l.root
  · simp [eq];linarith
  · simp only [eq,if_false]
    have k := grid_kernel_bounds n hp l.root (dir l.direction) x
    rw [abs_le]
    constructor <;> linarith [k.1,k.2]

private theorem list_sum_finset {β : Type*} [DecidableEq β] (L : List β) (f : β→ℚ) (nd : L.Nodup) :
    ∑ x∈L.toFinset,f x=(L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨nh,h⟩:=List.nodup_cons.mp nd
    simp [nh,ih h]

private theorem gated_sum (n : ℕ) (l : Line) (H : ℚ) :
    (∑x∈(l.slot n H).line, (l.slot n H).coeff x)=
    RootTestVariance.sumF (sites n l.root (dir l.direction)) (fun x=>gridKernel n H l.root (dir l.direction) x-1) := by
  let L := lineSites n (dir l.direction) l.root
  have nd : L.Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
  change (∑x∈L.toFinset, if x=l.root then 0 else gridKernel n H l.root (dir l.direction) x-1)=_
  rw [list_sum_finset _ _ nd]
  change (L.map _).sum=((L.filter (fun x=>decide (x≠l.root))).map _).sum
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x=l.root <;> simp [eq,ih]

theorem slot_sum (l : Line) (n : ℕ) {H μ : ℚ} (hp : 2<H) (mu : 0≤μ) (root : l.root∈board n) :
    1-μ*H≤1+μ*∑x∈(l.slot n H).line,(l.slot n H).coeff x ∧
    1+μ*∑x∈(l.slot n H).line,(l.slot n H).coeff x≤1 := by
  rw [gated_sum]
  exact (grid_free_factor n hp mu (List.mem_toFinset.mp root) (dir l.direction)).2

theorem reference_product (n : ℕ) (ls : List Line) (roots : ∀l∈ls,l.root∈board n)
    {H μ : ℚ} (hp : 2<H) (mp : 0≤μ) (small : μ*H≤1) :
    let t := refProd μ (ls.map (fun l=>l.slot n H))
    0≤t ∧ t≤1 ∧ 1-t≤ls.length*(μ*H) := by
  induction ls with
  | nil => simp [refProd]
  | cons l ls ih =>
    obtain ⟨lp,lu,ld⟩ := ih (fun i hi=>roots i (.tail _ hi))
    obtain ⟨low,high⟩ := slot_sum l n hp mp (roots _ (.head _))
    have w : 0≤1+μ*∑x∈(l.slot n H).line,(l.slot n H).coeff x := by linarith
    simp only [List.map_cons,refProd,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨mul_nonneg w lp,?_,?_⟩
    · simpa using mul_le_mul high lu lp (by norm_num : (0:ℚ)≤1)
    · have pay := mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr lu)
      nlinarith only [pay,ld,low]


/-- Compatibility of one first-layer site set in the square. -/
def compatible (n : ℕ) (ds : Finset GridPoint) (E : Finset GridPoint) :=
  E⊆board n ∧ ∀u∈E,∀v∈E,u≠v → ¬heavy n ds u v

private theorem heavy_reverse {n ds p q} (hp : p∈board n) (h : heavy n ds q p) : heavy n ds p q := by
  obtain ⟨_,d,hd,par⟩ := h
  refine ⟨hp,d,hd,?_⟩
  unfold parallel at *
  linarith only [par]

private theorem compatible_insert {n ds E x} (grid : x∈board n) (ok : compatible n ds E)
    (free : ∀y∈E,¬heavy n ds y x) : compatible n ds (insert x E) := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨grid,ok.1⟩,?_⟩
  intro u hu v hv ne
  rcases Finset.mem_insert.mp hu with rfl|h <;> rcases Finset.mem_insert.mp hv with rfl|k
  · exact (ne rfl).elim
  · exact fun e=> free _ k (heavy_reverse (ok.1 k) e)
  · exact free _ h
  · exact ok.2 _ h _ k ne

private theorem monotone_compatible {n ds E F} (sub : E⊆F) (ok : compatible n ds F) : compatible n ds E :=
  ⟨Finset.Subset.trans sub ok.1,fun x hx y hy ne=>ok.2 x (sub hx) y (sub hy) ne⟩

theorem matched_carrier {n ds E} (l : Line) (heavyDir : dir l.direction∈ds) (ok : compatible n ds E) :
    (l.carrier n ∩ E).card≤1 := by
  apply Finset.card_le_one_iff.mpr
  intro u v hu hv
  obtain ⟨ua,ue⟩:=Finset.mem_inter.mp hu
  obtain ⟨va,ve⟩:=Finset.mem_inter.mp hv
  by_contra ne
  apply ok.2 u ue v ve ne
  have a := (mem_carrier.mp ua).2
  have b := (mem_carrier.mp va).2
  refine ⟨ok.1 ue,_,heavyDir,?_⟩
  unfold parallel at *
  linarith only [a,b]

private theorem nonnegative_event (M E : Finset GridPoint) : 0≤event M E := by
  unfold event;split <;> norm_num

/-- Finite error for the simultaneous free special-direction factors on
actual lattice lines. The only probabilistic input is the first matching's
uniform joint law for compatible prescribed sites. -/
theorem free_grid_joint (n cap : ℕ) (ds : Finset GridPoint)
    (nonzero : ∀d∈ds,d.x≠0 ∨ d.y≠0)
    (out : Finset Ω) (w : Ω→ℚ) (chosen : Ω→Finset GridPoint)
    (w0 : ∀o∈out,0≤w o) (valid : ∀o∈out,compatible n ds (chosen o))
    (μ H eps : ℚ) (mp : 0≤μ) (hp : 2<H) (ep : 0≤eps) (es : eps≤1)
    (sizeMu : (n:ℚ)*μ≤1) (small : μ*H≤1)
    (uniform : ∀E : Finset GridPoint,E.card≤cap → compatible n ds E →
      |marginal out w chosen E-μ^E.card|≤eps*μ^E.card)
    (ls : List Line) (roots : ∀l∈ls,l.root∈board n) (dirs : ∀l∈ls,dir l.direction∈ds)
    (pairs : ls.Pairwise distinctLines) (E : Finset GridPoint) (ok : compatible n ds E)
    (dis : ∀l∈ls,Disjoint E (l.carrier n)) (limit : E.card+ls.length≤cap) :
    |(∑o∈out,w o*event (chosen o) E*weight (chosen o) (ls.map (fun l=>l.slot n H)))-μ^E.card| ≤
      μ^E.card*((1+H)^ls.length*(eps+ls.length*(3*(cap*(ds.card+1+1):ℕ)*H*μ))+ls.length*(μ*H)) := by
  classical
  let P := marginal out w chosen
  have P0 (A) : 0≤P A := Finset.sum_nonneg (fun o ho=>mul_nonneg (w0 o ho) (nonnegative_event _ _))
  have upper (A : Finset GridPoint) (ha : A.card≤cap) : P A≤2*μ^A.card := by
    by_cases good : compatible n ds A
    · have b := (abs_le.mp (uniform A ha good)).2
      have u := mul_le_mul_of_nonneg_right es (pow_nonneg mp A.card)
      change marginal out w chosen A≤_
      linarith
    · have z : P A=0 := Finset.sum_eq_zero (fun o ho=>by
        have ns : ¬A⊆chosen o := fun sub=>good (monotone_compatible sub (valid o ho))
        simp [event,ns])
      rw [z];positivity
  let slots := ls.map (fun l=>l.slot n H)
  have r : Ready (compatible n ds) E slots := by
    refine ⟨ok,?_⟩;intro s hs
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
    exact dis l hl
  have extd (A : Finset GridPoint) (x : GridPoint) (hx : x∈board n) (hA : compatible n ds A)
      (f : ∀y∈A,¬heavy n ds y x) := compatible_insert hx hA f
  have raw := free_product_error P (compatible n ds) (heavy n ds) cap (ds.card+1) μ H eps mp
    (by linarith) ep P0 upper uniform (board n) extd slots E r (by
      intro s hs;obtain ⟨l,_,rfl⟩ := List.mem_map.mp hs;exact fun x hx=>(mem_carrier.mp hx).1)
    (by simpa [slots] using limit)
    ((List.pairwise_map.mpr (pairs.imp (fun h=> separated _ _ n h))) : slots.Pairwise _)
    (by
      intro s hs y hy
      obtain ⟨l,_,rfl⟩:=List.mem_map.mp hs
      exact conflict_count n ds nonzero l y hy)
    (by
      intro s hs x _
      obtain ⟨l,_,rfl⟩:=List.mem_map.mp hs
      exact coeff_bound l n hp x)
    (by
      intro s hs
      obtain ⟨l,_,rfl⟩:=List.mem_map.mp hs
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast carrier_size l n) mp).trans sizeMu)
    (by
      intro s hs F
      obtain ⟨l,hl,rfl⟩:=List.mem_map.mp hs
      exact line_mass out w chosen w0 _ (fun o ho=>matched_carrier l (dirs l hl) (valid o ho)) F)
  obtain ⟨_,tu,td⟩:=reference_product n ls roots hp mp small
  have a := pow_nonneg mp E.card
  have rs : |μ^E.card*refProd μ slots-μ^E.card|≤μ^E.card*(ls.length*(μ*H)) := by
    rw [←mul_sub_one,abs_mul,abs_of_nonneg a,abs_of_nonpos (sub_nonpos.mpr tu)]
    exact mul_le_mul_of_nonneg_left (by linarith only [td]) a
  have res := (abs_sub_le (eval P slots E) (μ^E.card*refProd μ slots) (μ^E.card)).trans (add_le_add raw rs)
  simp only [slots,List.length_map] at res
  rw [←joint_weight]
  change |eval P _ E-μ^E.card|≤_
  exact res.trans_eq (by ring)


def allWeight (n : ℕ) (H : ℚ) (M : Finset GridPoint) (lines : List Line) :=
  weight M (lines.map (fun l=>l.slot n H))

def pinnedKernel (n : ℕ) (H : ℚ) : List (Line×GridPoint) → ℚ
  | [] => 1
  | (l,u)::ls => gridKernel n H l.root (dir l.direction) u * pinnedKernel n H ls

private theorem weight_perm (M : Finset GridPoint) {a b : List (Slot GridPoint)} (h : a.Perm b) :
    weight M a=weight M b := by
  induction h with
  | nil => rfl
  | cons l h ih => simp only [weight,ih]
  | swap l t ls => simp only [weight];ring
  | trans h g ih ig => exact ih.trans ig

private theorem frozen_line {n ds M} (l : Line) (H : ℚ) (u : GridPoint)
    (legal : compatible n ds M) (hd : dir l.direction∈ds) (hu : u∈l.carrier n) (um : u∈M) (ne : u≠l.root) :
    1+∑x∈(l.slot n H).line,(l.slot n H).coeff x*event M {x}=
      gridKernel n H l.root (dir l.direction) u := by
  have one {a b : GridPoint} (ha : a∈l.carrier n ∩ M) (hb : b∈l.carrier n ∩ M) : a=b :=
    Finset.card_le_one_iff.mp (matched_carrier l hd legal) ha hb
  change 1+∑x∈l.carrier n, (if x=l.root then 0 else gridKernel n H l.root (dir l.direction) x-1)*event M {x}=_
  rw [Finset.sum_eq_single_of_mem u hu]
  · simp [event,um,ne]
  · intro x hx hne
    have ex : x∉M := fun h=>hne (one (Finset.mem_inter.mpr ⟨hx,h⟩) (Finset.mem_inter.mpr ⟨hu,um⟩))
    simp [event,ex]

private theorem frozen_history {n ds M} (H : ℚ) (pinned : List (Line×GridPoint)) (free : List Line)
    (legal : compatible n ds M) (pins : ∀s∈pinned, dir s.1.direction∈ds ∧ s.2∈s.1.carrier n ∧ s.2∈M ∧ s.2≠s.1.root) :
    allWeight n H M (pinned.map Prod.fst ++free)=pinnedKernel n H pinned*allWeight n H M free := by
  induction pinned with
  | nil => simp [allWeight,pinnedKernel]
  | cons s ss ih =>
    obtain ⟨l,u⟩ := s
    obtain ⟨hd,hu,um,ne⟩:=pins _ (.head _)
    have t:=ih (fun s hs=>pins s (.tail _ hs))
    simp only [List.map_cons,List.cons_append,pinnedKernel,allWeight,weight] at t ⊢
    rw [frozen_line l H u legal hd hu um ne,t]
    ring

theorem pinning_identity (n : ℕ) (ds : Finset GridPoint) (out : Finset Ω) (w : Ω→ℚ)
    (chosen : Ω→Finset GridPoint) (legal : ∀o∈out,compatible n ds (chosen o)) (H : ℚ)
    (E : Finset GridPoint) (all free : List Line) (pinned : List (Line×GridPoint))
    (decomp : all.Perm (pinned.map Prod.fst ++ free))
    (pins : ∀s∈pinned,dir s.1.direction∈ds ∧ s.2∈s.1.carrier n ∧ s.2∈E ∧ s.2≠s.1.root) :
    (∑o∈out,w o*event (chosen o) E*allWeight n H (chosen o) all)=pinnedKernel n H pinned*
      (∑o∈out,w o*event (chosen o) E*allWeight n H (chosen o) free) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o ho
  by_cases h : E⊆chosen o
  · have perm := weight_perm (chosen o) (decomp.map (fun l=>l.slot n H))
    change allWeight n H (chosen o) all=allWeight n H (chosen o) _ at perm
    rw [perm,frozen_history H pinned free (legal o ho) (by
      intro s hs
      obtain ⟨ds,cs,e,ne⟩:=pins s hs
      exact ⟨ds,cs,h e,ne⟩)]
    ring
  · simp [event,h]

theorem pin_bounds (n : ℕ) {H : ℚ} (hp : 2<H) (pins : List (Line×GridPoint)) :
    0≤pinnedKernel n H pins ∧ pinnedKernel n H pins≤H^pins.length := by
  induction pins with
  | nil => simp [pinnedKernel]
  | cons s ss ih =>
    obtain ⟨l,u⟩:=s
    have ⟨nonneg,cap⟩:=grid_kernel_bounds n hp l.root (dir l.direction) u
    simp only [pinnedKernel,List.length_cons,pow_succ]
    refine ⟨mul_nonneg nonneg ih.1,?_⟩
    rw [mul_comm (H^ss.length)]
    exact mul_le_mul cap ih.2 ih.1 (by linarith)

def rootLines (p : GridPoint) : List Line := [.row,.column,.rising,.falling].map (fun d=>⟨p,d⟩)

noncomputable def splitLines (n : ℕ) (E : Finset GridPoint) (lines : List Line) :
    List (Line×GridPoint) × List Line := by
  classical
  exact lines.foldr (fun l acc=>
    if h : (l.carrier n ∩ E).Nonempty then ((l,h.choose)::acc.1,acc.2)
    else (acc.1,l::acc.2)) ([],[])

theorem split_spec (n : ℕ) (E : Finset GridPoint) (lines : List Line) :
    lines.Perm ((splitLines n E lines).1.map Prod.fst++(splitLines n E lines).2) ∧
    (∀s∈(splitLines n E lines).1,s.1∈lines ∧ s.2∈s.1.carrier n ∧ s.2∈E) ∧
    (∀l∈(splitLines n E lines).2,l∈lines ∧ Disjoint E (l.carrier n)) ∧
    (splitLines n E lines).2.Sublist lines := by
  classical
  induction lines with
  | nil => simp [splitLines]
  | cons l ls ih =>
    let ts := splitLines n E ls
    obtain ⟨perm,pins,fre,sub⟩:=ih
    by_cases h : (l.carrier n ∩ E).Nonempty
    · have zz : splitLines n E (l::ls)=((l,h.choose)::ts.1,ts.2) := by simp [splitLines,h,ts]
      rw [zz]
      obtain ⟨u,e⟩:=Finset.mem_inter.mp h.choose_spec
      refine ⟨by simpa only [List.map_cons,List.cons_append] using perm.cons l,?_,?_,sub.cons _⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl|k
        · exact ⟨.head _,u,e⟩
        · obtain ⟨mem,a,b⟩:=pins _ k;exact ⟨.tail _ mem,a,b⟩
      · intro r hr; obtain ⟨mem,d⟩:=fre r hr;exact ⟨.tail _ mem,d⟩
    · have zz : splitLines n E (l::ls)=(ts.1,l::ts.2) := by simp [splitLines,h,ts]
      rw [zz]
      refine ⟨(perm.cons l).trans ?_,?_,?_,sub.cons₂ _⟩
      · simpa only [List.cons_append] using (List.perm_middle.symm : (l::(ts.1.map Prod.fst++ts.2)).Perm (ts.1.map Prod.fst++l::ts.2))
      · intro s hs;obtain ⟨mem,u,e⟩:=pins s hs;exact ⟨.tail _ mem,u,e⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|k
        · refine ⟨.head _,Finset.disjoint_left.mpr (fun x he hc=>h ⟨x,Finset.mem_inter.mpr ⟨hc,he⟩⟩)⟩
        · obtain ⟨mem,d⟩:=fre t k;exact ⟨.tail _ mem,d⟩

private theorem root_direction {p : GridPoint} {l : Line} (hl : l∈rootLines p) : l.root=p := by
  obtain ⟨d,_,rfl⟩:=List.mem_map.mp hl
  rfl

/-- Whenever all four lines are used at each of the prescribed second roots,
the old matching forces all intersected line kernels *simultaneously*.
The remaining error is absolute and remains valid at zero kernel values. -/
theorem four_direction_grid_joint (n cap : ℕ) (ds : Finset GridPoint)
    (nonzero : ∀d∈ds,d.x≠0 ∨ d.y≠0) (specials : ∀d,dir d∈ds)
    (out : Finset Ω) (w : Ω→ℚ) (chosen : Ω→Finset GridPoint)
    (w0 : ∀o∈out,0≤w o) (valid : ∀o∈out,compatible n ds (chosen o))
    (μ H eps : ℚ) (mp : 0≤μ) (hp : 2<H) (ep : 0≤eps) (es : eps≤1)
    (sizeMu : (n:ℚ)*μ≤1) (small : μ*H≤1)
    (uniform : ∀E : Finset GridPoint,E.card≤cap → compatible n ds E →
      |marginal out w chosen E-μ^E.card|≤eps*μ^E.card)
    (E : Finset GridPoint) (Q : List GridPoint) (ok : compatible n ds E)
    (roots : ∀q∈Q,q∈board n ∧ q∉E) (pairs : (Q.flatMap rootLines).Pairwise distinctLines)
    (limit : E.card+(Q.flatMap rootLines).length≤cap) :
    let lines := Q.flatMap rootLines
    let (pinned,free) := splitLines n E lines
    |(∑o∈out,w o*event (chosen o) E*allWeight n H (chosen o) lines)-μ^E.card*pinnedKernel n H pinned| ≤
      H^pinned.length*μ^E.card*((1+H)^free.length*(eps+free.length*(3*(cap*(ds.card+1+1):ℕ)*H*μ))+free.length*(μ*H)) := by
  classical
  let lines:=Q.flatMap rootLines
  let pinned:=(splitLines n E lines).1
  let free:=(splitLines n E lines).2
  obtain ⟨perm,pi,fr,sub⟩:=split_spec n E lines
  have rr (l) (hl : l∈lines) : l.root∈board n ∧ l.root∉E := by
    obtain ⟨q,hq,hl⟩:=List.mem_flatMap.mp hl
    rw [root_direction hl]
    exact roots _ hq
  have pins (s : Line×GridPoint) (hs : s∈pinned) : dir s.1.direction∈ds ∧ s.2∈s.1.carrier n ∧ s.2∈E ∧ s.2≠s.1.root := by
    obtain ⟨mem,hc,he⟩:=pi _ hs
    exact ⟨specials _,hc,he,fun e=>(rr _ mem).2 (e▸he)⟩
  have id:=pinning_identity n ds out w chosen valid H E lines free pinned perm pins
  have fin : E.card+free.length≤cap := (Nat.add_le_add_left sub.length_le _).trans limit
  have result := free_grid_joint n cap ds nonzero out w chosen w0 valid μ H eps mp hp ep es sizeMu small uniform
    free (fun l hl=>(rr _ (fr _ hl).1).1) (fun _ _=>specials _) (pairs.sublist sub) E ok (fun l hl=>(fr _ hl).2) fin
  dsimp only
  change |(∑o∈out,w o*event (chosen o) E*allWeight n H (chosen o) lines)-μ^E.card*pinnedKernel n H pinned| ≤ _
  rw [id,mul_comm (μ^E.card),←mul_sub,abs_mul,abs_of_nonneg (pin_bounds n hp pinned).1]
  refine (mul_le_mul (pin_bounds n hp pinned).2 result (abs_nonneg _) (pow_nonneg (by linarith : 0≤H) _)).trans_eq ?_
  ring

end Grid

namespace Codegree
variable {ι : Type*} [DecidableEq ι]

/-- Ordered disjoint witnesses for the same pair of resources. The avoidance
set includes the prescribed first-layer sites. Each step chooses an active
root all of whose compulsory partners are fresh. -/
def paths (U : Finset ι) (need : ι→Finset α) (M : Finset α) : ℕ → Finset α → ℚ
  | 0, _ => 1
  | t+1, A => ∑u∈U, if Disjoint (need u) A ∧ need u⊆M
    then paths U need M t (A∪need u) else 0

def active (U : Finset ι) (need : ι→Finset α) (M : Finset α) := U.filter (fun i=>need i⊆M)

omit [DecidableEq ι] in
private theorem paths_nonneg (U : Finset ι) (need : ι→Finset α) (M : Finset α) (t : ℕ) (A : Finset α) :
    0≤paths U need M t A := by
  induction t generalizing A with
  | zero => simp [paths]
  | succ t ih => exact Finset.sum_nonneg (fun u _=>by split <;> first | apply ih | rfl)

private theorem enough (U : Finset ι) (need : ι→Finset α) (M A : Finset α) (D K : ℕ)
    (degree : ∀y,(U.filter (fun u=>y∈need u)).card≤D)
    (large : K+A.card*D≤(active U need M).card) :
    K≤(U.filter (fun u=>Disjoint (need u) A ∧ need u⊆M)).card := by
  classical
  let keep := U.filter (fun u=>Disjoint (need u) A ∧ need u⊆M)
  let drop := A.biUnion (fun y=>U.filter (fun u=>y∈need u))
  have sub : active U need M⊆keep∪drop := by
    intro u hu
    obtain ⟨inU,alive⟩:=Finset.mem_filter.mp hu
    by_cases d : Disjoint (need u) A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inU,d,alive⟩)
    · obtain ⟨x,hx,ha⟩:=Finset.not_disjoint_iff.mp d
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,ha,Finset.mem_filter.mpr ⟨inU,hx⟩⟩)
  have a := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  have b : drop.card≤A.card*D := Finset.card_biUnion_le_card_mul A _ D (fun y _=>degree y)
  change K≤keep.card
  omega

theorem path_lower (U : Finset ι) (need : ι→Finset α) (M : Finset α) (D a K : ℕ)
    (degree : ∀y,(U.filter (fun u=>y∈need u)).card≤D) (arity : ∀u∈U,(need u).card=a)
    (t : ℕ) (A : Finset α) (large : K+(A.card+t*a)*D≤(active U need M).card) :
    (K:ℚ)^t≤paths U need M t A := by
  classical
  induction t generalizing A with
  | zero => simp [paths]
  | succ t ih =>
    have we : K+A.card*D≤(active U need M).card := by
      apply le_trans _ large
      gcongr
      exact Nat.le_add_right _ _
    let keep := U.filter (fun u=>Disjoint (need u) A ∧ need u⊆M)
    have cnt : K≤keep.card := enough U need M A D K degree we
    have nxt (u) (hu : u∈U) : K+((A∪need u).card+t*a)*D≤(active U need M).card := by
      apply le_trans _ large
      have h := Finset.card_union_le A (need u)
      rw [arity _ hu] at h
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right D (by omega)) K
    simp only [paths]
    rw [←Finset.sum_filter]
    change (K:ℚ)^(t+1)≤∑u∈keep,paths U need M t (A∪need u)
    calc
      _ ≤ (keep.card:ℚ)*(K:ℚ)^t := by
        rw [pow_succ,mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
      _ = ∑_u∈keep,(K:ℚ)^t := by simp
      _ ≤ _ := Finset.sum_le_sum (fun u hu=>ih _ (nxt u (Finset.mem_filter.mp hu).1))

omit [DecidableEq ι] in
private theorem path_step (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α)
    (U : Finset ι) (need : ι→Finset α) (t : ℕ) (A E : Finset α) :
    (∑o∈out,w o*event (M o) E*paths U need (M o) (t+1) A)=
    ∑u∈U,if Disjoint (need u) A then
      ∑o∈out,w o*event (M o) (E∪need u)*paths U need (M o) t (A∪need u) else 0 := by
  classical
  simp only [paths,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases d : Disjoint (need u) A
  · rw [if_pos d]
    apply Finset.sum_congr rfl
    intro o _
    by_cases e : need u ⊆ M o <;> simp [event,Finset.union_subset_iff,d,e]
  · simp [d]

omit [DecidableEq ι] in
/-- Factorial-moment upper bound along real first-layer histories. Distinct
compulsory sites pay separate powers of μ; collisions are rejected by the
recursion, even when different target roots share a reflection. -/
theorem path_moment (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α)
    (U : Finset ι) (need : ι→Finset α) (a cap : ℕ) (C μ : ℚ) (mp : 0≤μ) (cp : 0≤C)
    (arity : ∀u∈U,(need u).card=a)
    (upper : ∀E : Finset α,E.card≤cap→marginal out w M E ≤ C*μ^E.card)
    (t : ℕ) (A E : Finset α) (sub : E⊆A) (size : E.card+t*a≤cap) :
    (∑o∈out,w o*event (M o) E*paths U need (M o) t A)≤
      C*μ^E.card*((U.card:ℚ)*μ^a)^t := by
  classical
  induction t generalizing A E with
  | zero => simpa [paths,marginal] using upper E (by simpa using size)
  | succ t ih =>
    rw [path_step]
    have nonneg : 0≤C*μ^(E.card+a)*((U.card:ℚ)*μ^a)^t := by positivity
    calc
      _ ≤ ∑_u∈U,C*μ^(E.card+a)*((U.card:ℚ)*μ^a)^t := by
        apply Finset.sum_le_sum
        intro u hu
        by_cases d : Disjoint (need u) A
        · rw [if_pos d]
          have ca : (E∪need u).card=E.card+a := by
            rw [Finset.card_union_of_disjoint (d.mono_right sub).symm,arity _ hu]
          have h := ih (A∪need u) (E∪need u) (Finset.union_subset_union_left sub) (by
            rw [ca]; rw [Nat.succ_mul] at size; omega)
          simpa only [ca] using h
        · simpa only [if_neg d] using nonneg
      _ = _ := by simp [pow_succ,pow_add];ring

/-- A quantitative codegree tail for one resource pair, including the
prescribed-site event E and a t-fold ordered disjoint witness count. -/
theorem high_codegree (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α)
    (U : Finset ι) (need : ι→Finset α) (a cap D K t : ℕ) (C μ : ℚ) (mp : 0≤μ) (cp : 0≤C)
    (w0 : ∀o∈out,0≤w o) (degree : ∀y,(U.filter (fun u=>y∈need u)).card≤D)
    (arity : ∀u∈U,(need u).card=a)
    (upper : ∀E : Finset α,E.card≤cap→marginal out w M E ≤ C*μ^E.card)
    (E : Finset α) (size : E.card+t*a≤cap) :
    (K:ℚ)^t*(∑o∈out,if K+(E.card+t*a)*D≤(active U need (M o)).card then w o*event (M o) E else 0)
      ≤ C*μ^E.card*((U.card:ℚ)*μ^a)^t := by
  classical
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum ?_) (path_moment out w M U need a cap C μ mp cp arity upper t E E (by rfl) size)
  intro o ho
  have e0 : 0≤event (M o) E := by unfold event; split <;> norm_num
  by_cases h : K+(E.card+t*a)*D≤(active U need (M o)).card
  · rw [if_pos h,mul_comm ((K:ℚ)^t)]
    exact mul_le_mul_of_nonneg_left (path_lower U need _ D a K degree arity t E h) (mul_nonneg (w0 _ ho) e0)
  · rw [if_neg h,mul_zero]
    exact mul_nonneg (mul_nonneg (w0 _ ho) e0) (paths_nonneg ..)

end Codegree


namespace Codegree
open Grid RootTestGeometry

def site (p : GridPoint) : ProbeGraph.Site := (p.x,p.y)

private theorem site_inj : Function.Injective site := by
  rintro ⟨px,py⟩ ⟨qx,qy⟩ eq
  unfold site at eq
  simpa using eq

noncomputable def mirror (n : ℕ) (axis : ProbeGraph.Axis) (p : GridPoint) : Finset GridPoint := by
  classical
  exact (board n).filter (fun u=>u≠p ∧ ProbeGraph.axisOf (site p) (site u)=axis)

theorem mirror_mem {n axis p u} :
    u∈mirror n axis p ↔ u∈board n ∧ u≠p ∧ ProbeGraph.axisOf (site p) (site u)=axis := by
  classical
  simp [mirror]

theorem mirror_one (n : ℕ) (axis : ProbeGraph.Axis) (p : GridPoint) : (mirror n axis p).card≤1 := by
  apply Finset.card_le_one_iff.mpr
  intro u v hu hv
  exact site_inj (ProbeGraph.opposite_unique ((mirror_mem.mp hu).2.2.trans (mirror_mem.mp hv).2.2.symm))

theorem mirror_fiber (U : Finset GridPoint) (n : ℕ) (axis : ProbeGraph.Axis) (u : GridPoint) :
    (U.filter (fun p=>u∈mirror n axis p)).card≤1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  intro p q hp hq
  have eq := (mirror_mem.mp (Finset.mem_filter.mp hp).2).2.2.trans
    (mirror_mem.mp (Finset.mem_filter.mp hq).2).2.2.symm
  rw [ProbeGraph.axis_symmetric (site p),ProbeGraph.axis_symmetric (site q)] at eq
  exact site_inj (ProbeGraph.opposite_unique eq)

theorem mirror_disjoint (n : ℕ) (p : GridPoint) {A B : ProbeGraph.Axis} (ne : A≠B) :
    Disjoint (mirror n A p) (mirror n B p) := by
  rw [Finset.disjoint_left]
  intro x h g
  exact ne ((mirror_mem.mp h).2.2.symm.trans (mirror_mem.mp g).2.2)

noncomputable def oneRoots (n : ℕ) (line : Finset GridPoint) (axis : ProbeGraph.Axis) :=
  line.filter (fun p=>(mirror n axis p).Nonempty)

noncomputable def twoRoots (n : ℕ) (A B : ProbeGraph.Axis) :=
  (board n).filter (fun p=>(mirror n A p).Nonempty ∧ (mirror n B p).Nonempty)

private theorem root_density {ι : Type*} (U : Finset ι) {n a : ℕ} {μ : ℚ}
    (mp : 0≤μ) (nm : n*μ≤1) (cap : U.card≤n^a) :
    (U.card:ℚ)*μ^a≤1 := by
  calc
    _ ≤ (n:ℚ)^a*μ^a := mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (pow_nonneg mp _)
    _ = ((n:ℚ)*μ)^a := (mul_pow ..).symm
    _ ≤ 1 := pow_le_one₀ (by positivity) nm

/-- In a line--axis codegree there is at most one starting root for
each compulsory old site. This is the 40-disjoint-witness tail on the
same event as the prescribed set E. -/
theorem line_axis_40 (n cap K : ℕ) (μ C : ℚ) (mp : 0≤μ) (cp : 0≤C) (nm : n*μ≤1)
    (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset GridPoint) (w0 : ∀o∈out,0≤w o)
    (upper : ∀F : Finset GridPoint,F.card≤cap → marginal out w M F≤C*μ^F.card)
    (E : Finset GridPoint) (s : E.card+40≤cap) (L : Finset GridPoint) (size : L.card≤n)
    (axis : ProbeGraph.Axis) :
    let U := oneRoots n L axis
    let f := mirror n axis
    (K:ℚ)^40*(∑o∈out,if K+(E.card+40)≤(active U f (M o)).card then w o*event (M o) E else 0)
      ≤ C*μ^E.card := by
  classical
  let U:=oneRoots n L axis
  have a (u) (hu : u∈U) : (mirror n axis u).card=1 :=
    le_antisymm (mirror_one ..) (Finset.card_pos.mpr (Finset.mem_filter.mp hu).2)
  have rate := high_codegree out w M U (mirror n axis) 1 cap 1 K 40 C μ mp cp w0 (mirror_fiber U n axis) a upper E (by simpa using s)
  have Usize : U.card≤n^1 := by simpa [U,oneRoots] using (Finset.card_filter_le L (fun p=>(mirror n axis p).Nonempty)).trans size
  have d:=root_density U mp nm Usize
  have last := mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by positivity : 0≤(U.card:ℚ)*μ^1) d (n:=40))
    (mul_nonneg cp (pow_nonneg mp E.card))
  simpa [U] using rate.trans last

/-- For two distinct axes, a root imposes two distinct old sites. Each
old site can occur in at most two roots, including at the boundary. -/
theorem two_axes_40 (n cap K : ℕ) (μ C : ℚ) (mp : 0≤μ) (cp : 0≤C) (nm : n*μ≤1)
    (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset GridPoint) (w0 : ∀o∈out,0≤w o)
    (upper : ∀F : Finset GridPoint,F.card≤cap → marginal out w M F≤C*μ^F.card)
    (E : Finset GridPoint) (s : E.card+80≤cap) (A B : ProbeGraph.Axis) (ne : A≠B) :
    let U := twoRoots n A B
    let f := fun p=>mirror n A p ∪ mirror n B p
    (K:ℚ)^40*(∑o∈out,if K+(E.card+80)*2≤(active U f (M o)).card then w o*event (M o) E else 0)
      ≤ C*μ^E.card := by
  classical
  let U:=twoRoots n A B
  let f:=fun p=>mirror n A p ∪ mirror n B p
  have a (u) (hu : u∈U) : (f u).card=2 := by
    have h := (Finset.mem_filter.mp hu).2
    have s := Finset.card_pos.mpr h.1
    have t := Finset.card_pos.mpr h.2
    have su := mirror_one n A u
    have tu := mirror_one n B u
    dsimp [f]
    rw [Finset.card_union_of_disjoint (mirror_disjoint _ _ ne)]
    omega
  have dd (y) : (U.filter (fun u=>y∈f u)).card≤2 := by
    let ca := U.filter (fun p=>y∈mirror n A p)
    let cb := U.filter (fun p=>y∈mirror n B p)
    have sub : U.filter (fun u=>y∈f u)⊆ca∪cb := by
      intro u h;obtain ⟨e,k⟩:=Finset.mem_filter.mp h
      rcases Finset.mem_union.mp k with li|ri
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨e,li⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨e,ri⟩)
    have l := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
    have a : ca.card≤1 := mirror_fiber U n A y
    have b : cb.card≤1 := mirror_fiber U n B y
    omega
  have rate:=high_codegree out w M U f 2 cap 2 K 40 C μ mp cp w0 dd a upper E (by simpa using s)
  have sq : (squarePoints n).length=n*n := length_rectanglePoints n n
  have Usize : U.card≤n^2 := by
    simpa only [sq,pow_two] using
      ((Finset.card_filter_le (board n) _).trans (List.toFinset_card_le (squarePoints n)))
  have d:=root_density U mp nm Usize
  have last:=mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by positivity : 0≤(U.card:ℚ)*μ^2) d (n:=40))
    (mul_nonneg cp (pow_nonneg mp E.card))
  simpa only [U,f,Nat.reduceMul,mul_one] using rate.trans last

end Codegree


namespace Codegree
open Filter
open scoped Topology

/-- Original threshold n^(1/10) for the 40-witness tail. The largest
prescribed set has size floor(log n/100000); integer rounding is explicit. -/
theorem cutoff_40 :
    ∀ᶠ n : ℕ in atTop,
      let R := ⌊Real.log (n:ℝ)/100000⌋₊
      let x := (n:ℝ)^(1/10:ℝ)
      let K := ⌊x/2⌋₊
      (K:ℝ)+2*((R:ℝ)+80)≤x ∧ n^4≤(3*K)^40 := by
  let x := fun n : ℕ=>(n:ℝ)^(1/10:ℝ)
  have tend : Tendsto x atTop atTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp tendsto_natCast_atTop_atTop
  have logb := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/10)).bound (c:=(1:ℝ)) (by norm_num)
  have along := tendsto_natCast_atTop_atTop.eventually logb
  filter_upwards [along,tend.eventually_ge_atTop 1000,eventually_ge_atTop (1:ℕ)] with n ln large npos
  have pos : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast npos)
  have xp : 0≤x n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  change ‖Real.log (n:ℝ)‖≤1*‖x n‖ at ln
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pos,abs_of_nonneg xp,one_mul] at ln
  let K:=⌊x n/2⌋₊
  have a : (K:ℝ)≤x n/2 := Nat.floor_le (by positivity)
  have b : x n/2<(K:ℝ)+1 := Nat.lt_floor_add_one _
  have r := Nat.floor_le (show 0≤Real.log (n:ℝ)/100000 by positivity)
  refine ⟨by change (K:ℝ)+2*(↑⌊Real.log (n:ℝ)/100000⌋₊+80)≤x n; linarith,?_⟩
  have power : (x n)^40=(n:ℝ)^4 := by
    calc
      _ = (x n)^(40:ℝ) := by norm_cast
      _ = (n:ℝ)^((1/10:ℝ)*(40:ℝ)) := (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm
      _ = _ := by norm_num
  have q : (n:ℝ)^4 ≤ (3*(K:ℝ))^40 := by
    rw [←power]
    exact pow_le_pow_left₀ xp (by linarith) 40
  exact_mod_cast q

private theorem cutoff_mass {Ω} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset GridPoint)
    (E : Finset GridPoint) (w0 : ∀o∈out,0≤w o) (hits : Ω→ℕ) (B K n : ℕ)
    (C : ℚ) (h : (K:ℚ)^40*(∑o∈out,if B≤hits o then w o*event (M o) E else 0)≤C)
    (bound : (B:ℝ)≤(n:ℝ)^(1/10:ℝ)) (power : n^4≤(3*K)^40) :
    (n:ℚ)^4*(∑o∈out,if (n:ℝ)^(1/10:ℝ)<hits o then w o*event (M o) E else 0)≤(3:ℚ)^40*C := by
  let s:=∑o∈out,if (n:ℝ)^(1/10:ℝ)<hits o then w o*event (M o) E else 0
  have s0 : 0≤s := Finset.sum_nonneg (fun o ho=>by split <;> first | exact mul_nonneg (w0 _ ho) (by unfold event; split <;> norm_num) | rfl)
  have d : s ≤ (∑o∈out,if B≤hits o then w o*event (M o) E else 0) := by
    apply Finset.sum_le_sum
    intro o ho
    by_cases hi : (n:ℝ)^(1/10:ℝ)<hits o
    · have low : B≤hits o := by exact_mod_cast (bound.trans hi.le)
      rw [if_pos hi,if_pos low]
    · simp only [if_neg hi]
      split <;> first | exact mul_nonneg (w0 _ ho) (by unfold event; split <;> norm_num) | rfl
  have hk := (mul_le_mul_of_nonneg_left d (by positivity : 0≤(K:ℚ)^40)).trans h
  have hp : (n:ℚ)^4≤((3:ℚ)*K)^40 := by exact_mod_cast power
  calc
    _ ≤ ((3:ℚ)*K)^40*s := mul_le_mul_of_nonneg_right hp s0
    _ = (3:ℚ)^40*((K:ℚ)^40*s) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

/-- Both resource types in the original n^(1/10) codegree test, at the
paper's R. This is a joint bound with the prescribed first-layer event,
so later clipping and matching use the same probability space. -/
theorem paper_codegrees_at (n : ℕ) (cutoff :
    let R := ⌊Real.log (n:ℝ)/100000⌋₊
    let x := (n:ℝ)^(1/10:ℝ)
    let K := ⌊x/2⌋₊
    (K:ℝ)+2*((R:ℝ)+80)≤x ∧ n^4≤(3*K)^40) : ∀ (cap : ℕ) (μ C : ℚ), 0≤μ → 0≤C → (n:ℚ)*μ≤1 →
      ∀ (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset GridPoint), (∀o∈out,0≤w o) →
      (∀F : Finset GridPoint,F.card≤cap → marginal out w M F≤C*μ^F.card) →
      ∀ E : Finset GridPoint, E.card≤⌊Real.log (n:ℝ)/100000⌋₊ → E.card+80≤cap →
      (∀ (L : Finset GridPoint) (axis : ProbeGraph.Axis),L.card≤n →
        (n:ℚ)^4*(∑o∈out, if (n:ℝ)^(1/10:ℝ) < (active (oneRoots n L axis) (mirror n axis) (M o)).card
          then w o*event (M o) E else 0)≤(3:ℚ)^40*(C*μ^E.card)) ∧
      (∀ A B : ProbeGraph.Axis, A≠B →
        (n:ℚ)^4*(∑o∈out, if (n:ℝ)^(1/10:ℝ) <
          (active (twoRoots n A B) (fun p=>mirror n A p∪mirror n B p) (M o)).card
          then w o*event (M o) E else 0)≤(3:ℚ)^40*(C*μ^E.card)) := by
  intro cap μ C mp cp nm out w M w0 upper E ecap cap80
  let R := ⌊Real.log (n:ℝ)/100000⌋₊
  let x := (n:ℝ)^(1/10:ℝ)
  let K := ⌊x/2⌋₊
  obtain ⟨threshold,power⟩:=cutoff
  change (K:ℝ)+2*((R:ℝ)+80)≤x at threshold
  have ec : (E.card:ℝ)≤R := by exact_mod_cast ecap
  constructor
  · intro L axis sz
    apply cutoff_mass out w M E w0 _ (K+(E.card+40)) K n _ (line_axis_40 n cap K μ C mp cp nm out w M w0 upper E (by omega) L sz axis) _ power
    push_cast
    change (K:ℝ)+(↑E.card+40)≤x
    linarith [show (0:ℝ)≤R by positivity]
  · intro A B ne
    apply cutoff_mass out w M E w0 _ (K+(E.card+80)*2) K n _ (two_axes_40 n cap K μ C mp cp nm out w M w0 upper E cap80 A B ne) _ power
    push_cast
    change (K:ℝ)+(↑E.card+80)*2≤x
    linarith

theorem paper_codegrees :
    ∀ᶠ n : ℕ in atTop, ∀ (cap : ℕ) (μ C : ℚ), 0≤μ → 0≤C → (n:ℚ)*μ≤1 →
      ∀ (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset GridPoint), (∀o∈out,0≤w o) →
      (∀F : Finset GridPoint,F.card≤cap → marginal out w M F≤C*μ^F.card) →
      ∀ E : Finset GridPoint, E.card≤⌊Real.log (n:ℝ)/100000⌋₊ → E.card+80≤cap →
      (∀ (L : Finset GridPoint) (axis : ProbeGraph.Axis),L.card≤n →
        (n:ℚ)^4*(∑o∈out, if (n:ℝ)^(1/10:ℝ) < (active (oneRoots n L axis) (mirror n axis) (M o)).card
          then w o*event (M o) E else 0)≤(3:ℚ)^40*(C*μ^E.card)) ∧
      (∀ A B : ProbeGraph.Axis, A≠B →
        (n:ℚ)^4*(∑o∈out, if (n:ℝ)^(1/10:ℝ) <
          (active (twoRoots n A B) (fun p=>mirror n A p∪mirror n B p) (M o)).card
          then w o*event (M o) E else 0)≤(3:ℚ)^40*(C*μ^E.card)) := by
  filter_upwards [cutoff_40] with n cutoff
  exact paper_codegrees_at n cutoff

end Codegree

namespace History
open Grid

/-- Unconditional mass of both an old prescribed family and a history test. -/
noncomputable def badMass (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α)
    (E : Finset α) (bad : Ω→Prop) : ℚ := by
  classical
  exact ∑o∈out,if bad o then w o*event (M o) E else 0

private theorem evt0 (S E : Finset α) : 0≤event S E := by unfold event;split <;> norm_num

/-- Union bound on the original history atoms, with no conditional
independence hypothesis between tests. -/
theorem union_bound {ι : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α)
    (E : Finset α) (w0 : ∀o∈out,0≤w o) (js : Finset ι) (bad : ι→Ω→Prop) :
    badMass out w M E (fun o=>∃j∈js,bad j o)≤∑j∈js,badMass out w M E (bad j) := by
  classical
  unfold badMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro o ho
  have p : 0≤w o*event (M o) E := mul_nonneg (w0 _ ho) (evt0 ..)
  by_cases h : ∃j∈js,bad j o
  · rw [if_pos h]
    obtain ⟨j,hj,hh⟩:=h
    exact (by simpa only [if_pos hh] using (Finset.single_le_sum
      (f:=fun j=>if bad j o then w o*event (M o) E else 0) (fun j _=>by dsimp only;split <;> first | exact p | rfl) hj))
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun j _=>by split <;> first | exact p | rfl)

/-- A single Chebyshev estimate after prescribing E. The zero-mass case
requires no separate division by a conditional probability. -/
theorem one_clip (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α) (E : Finset α)
    (w0 : ∀o∈out,0≤w o) (test : Ω→ℚ) (c g V : ℚ) (gap : 0≤g)
    (mse : (∑o∈out,w o*event (M o) E*(test o-c)^2)≤V*marginal out w M E) :
    g^2*badMass out w M E (fun o=>c+g<test o)≤V*marginal out w M E := by
  classical
  unfold badMass
  rw [Finset.mul_sum]
  apply le_trans _ mse
  apply Finset.sum_le_sum
  intro o ho
  have wq:=mul_nonneg (w0 _ ho) (evt0 (M o) E)
  by_cases high : c+g<test o
  · rw [if_pos high,mul_comm (g^2)]
    apply mul_le_mul_of_nonneg_left _ wq
    exact pow_le_pow_left₀ gap (by linarith) 2
  · rw [if_neg high,mul_zero]
    exact mul_nonneg wq (sq_nonneg _)

/-- A requested root's incident line may have a random old partner, hence
a random test. One sums over partners *after* including it in the old-site
event. At most one fit per old history removes the apparent factor n. -/
theorem partner_clip (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α) (E : Finset α)
    (w0 : ∀o∈out,0≤w o) (line : Finset α) (capacity : ∀o∈out,(line∩M o).card≤1)
    (X : α→Ω→ℚ) (center : α→ℚ) (g V : ℚ) (gap : 0≤g) (v0 : 0≤V)
    (mse : ∀u∈line,(∑o∈out,w o*event (M o) (insert u E)*(X u o-center u)^2)≤V*marginal out w M (insert u E)) :
    g^2*badMass out w M E (fun o=>∃u∈line,u∈M o ∧ center u+g<X u o)≤V*marginal out w M E := by
  classical
  let bad := fun u o=>u∈M o ∧ center u+g<X u o
  have splitMass (u) : badMass out w M E (bad u)=
      badMass out w M (insert u E) (fun o=>center u+g<X u o) := by
    unfold badMass
    apply Finset.sum_congr rfl
    intro o _
    dsimp only [bad]
    by_cases p : u∈M o <;> by_cases h : center u+g<X u o <;>
      simp [p,h,event,Finset.insert_subset_iff]
  have uni:=union_bound out w M E w0 line bad
  have m:=mul_le_mul_of_nonneg_left uni (sq_nonneg g)
  rw [Finset.mul_sum] at m
  refine m.trans ?_
  calc
    _ ≤ ∑u∈line,V*marginal out w M (insert u E) := by
      apply Finset.sum_le_sum
      intro u hu
      rw [splitMass]
      exact one_clip out w M (insert u E) w0 (X u) (center u) g V gap (mse _ hu)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (line_mass out w M w0 (⟨line,fun _=>0⟩ : Slot α) capacity E) v0

/-- Simultaneous clipping over all direct and random-partner tests. The
coefficient is exactly the total number of test families, independently of
the number of sites on each partner line. -/
theorem all_clips {ι : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α) (E : Finset α)
    (w0 : ∀o∈out,0≤w o) (indices : Finset ι) (bad : ι→Ω→Prop) (g V : ℚ)
    (single : ∀i∈indices,g^2*badMass out w M E (bad i)≤V*marginal out w M E) :
    g^2*badMass out w M E (fun o=>∃i∈indices,bad i o)≤(indices.card:ℚ)*V*marginal out w M E := by
  classical
  have h:=mul_le_mul_of_nonneg_left (union_bound out w M E w0 indices bad) (sq_nonneg g)
  rw [Finset.mul_sum] at h
  exact (h.trans (Finset.sum_le_sum single)).trans_eq (by simp [mul_assoc])

/-- All resource-pair codegree tests together at the scale in the paper.
The hypothesis on the number of pairs is a cardinal bound only. -/
theorem codegree_union {ι : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset α) (E : Finset α)
    (w0 : ∀o∈out,0≤w o) (indices : Finset ι) (bad : ι→Ω→Prop) (n R D : ℕ)
    (C : ℚ) (cp : 0≤C) (size : indices.card≤D*n^2*R^6) (np : 0<n)
    (single : ∀i∈indices,(n:ℚ)^4*badMass out w M E (bad i)≤C) :
    (n:ℚ)^2*badMass out w M E (fun o=>∃i∈indices,bad i o)≤D*(R:ℚ)^6*C := by
  classical
  have h:=mul_le_mul_of_nonneg_left (union_bound out w M E w0 indices bad) (show 0≤(n:ℚ)^4 by positivity)
  rw [Finset.mul_sum] at h
  have up:=h.trans (Finset.sum_le_sum single)
  simp only [Finset.sum_const,nsmul_eq_mul] at up
  have top := up.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size : (indices.card:ℚ)≤D*(n:ℚ)^2*(R:ℚ)^6) cp)
  have npos : (0:ℚ)<n := by exact_mod_cast np
  apply (mul_le_mul_iff_right₀ (show 0<(n:ℚ)^2 by positivity)).mp
  nlinarith only [top]
end History

namespace SharedAxes
open Grid Codegree History

private theorem axis_rev_inj {p q u : GridPoint} (e : ProbeGraph.axisOf (site p) (site u)=ProbeGraph.axisOf (site q) (site u)) : p=q := by
  rw [ProbeGraph.axis_symmetric (site p),ProbeGraph.axis_symmetric (site q)] at e
  exact site_inj (ProbeGraph.opposite_unique e)

def label (p : GridPoint) (uv : GridPoint×GridPoint) := ProbeGraph.axisOf (site p) (site uv.1)

/-- All geometrically possible old-partner pairs at a common eligible
bisector for two prescribed second-layer roots. -/
noncomputable def options (n : ℕ) (axes : Finset ProbeGraph.Axis) (p q : GridPoint) : Finset (GridPoint×GridPoint) := by
  classical
  exact ((board n) ×ˢ (board n)).filter (fun uv=>uv.1≠p ∧ uv.2≠q ∧ label p uv∈axes ∧
    label p uv=ProbeGraph.axisOf (site q) (site uv.2))

theorem option_props {n axes p q s} (h : s∈options n axes p q) :
    s.1≠p ∧ s.2≠q ∧ label p s∈axes ∧ label p s=ProbeGraph.axisOf (site q) (site s.2) := by
  classical
  exact (Finset.mem_filter.mp h).2

private theorem unique_label {n axes p q} : Set.InjOn (label p) (options n axes p q) := by
  intro s hs t ht same
  apply Prod.ext
  · exact site_inj (ProbeGraph.opposite_unique same)
  · exact site_inj (ProbeGraph.opposite_unique ((option_props hs).2.2.2.symm.trans (same.trans (option_props ht).2.2.2)))

theorem num_options (n : ℕ) (axes : Finset ProbeGraph.Axis) (p q : GridPoint) :
    (options n axes p q).card≤axes.card := by
  classical
  exact Finset.card_le_card_of_injOn (label p) (fun _ h=>(option_props h).2.2.1) unique_label

private theorem different {n axes p q s} (ne : p≠q) (h : s∈options n axes p q) : s.1≠s.2 := by
  intro e
  have k:= (option_props h).2.2.2
  unfold label at k
  rw [←e] at k
  exact ne (axis_rev_inj k)

private theorem pinned_options (n : ℕ) (axes : Finset ProbeGraph.Axis) (p q : GridPoint) (E : Finset GridPoint) :
    ((options n axes p q).filter (fun s=>s.1∈E ∨ s.2∈E)).card≤2*E.card := by
  classical
  let U:= options n axes p q
  let L:=U.filter (fun s=>s.1∈E)
  let T:=U.filter (fun s=>s.2∈E)
  have l : L.card≤E.card := Finset.card_le_card_of_injOn Prod.fst (fun _ h=>(Finset.mem_filter.mp h).2) (by
    intro s hs t ht eq
    apply unique_label (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp ht).1
    simp only [label,eq])
  have t : T.card≤E.card := Finset.card_le_card_of_injOn Prod.snd (fun _ h=>(Finset.mem_filter.mp h).2) (by
    intro s hs t ht eq
    have a:= (Finset.mem_filter.mp hs).1
    have b:= (Finset.mem_filter.mp ht).1
    apply unique_label a b
    rw [(option_props a).2.2.2,(option_props b).2.2.2,eq])
  have all : U.filter (fun s=>s.1∈E ∨ s.2∈E) ⊆ L∪T := by
    intro s hs
    obtain ⟨hu,h⟩:=Finset.mem_filter.mp hs
    rcases h with x|y
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,x⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu,y⟩)
  have lim:=(Finset.card_le_card all).trans (Finset.card_union_le ..)
  change (U.filter _).card≤_
  omega

theorem overlap_mass (n cap : ℕ) (axes : Finset ProbeGraph.Axis) (p q : GridPoint) (ne : p≠q)
    (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset GridPoint) (w0 : ∀o∈out,0≤w o)
    (C μ : ℚ) (cp : 0≤C) (mp : 0≤μ) (E : Finset GridPoint) (s : E.card+2≤cap)
    (upper : ∀ F : Finset GridPoint,F.card≤cap → marginal out w M F≤C*μ^F.card)
    (pins : ∀u∈options n axes p q,u.1∈E → u.2∉E) :
    badMass out w M E (fun o=>∃u∈options n axes p q,u.1∈M o ∧ u.2∈M o) ≤
      C*μ^E.card*(2*E.card*μ+axes.card*μ^2) := by
  classical
  let U:=options n axes p q
  let bad (u : GridPoint×GridPoint) (o : Ω) := u.1∈M o ∧ u.2∈M o
  have hit (u : GridPoint×GridPoint) : badMass out w M E (bad u)=marginal out w M (insert u.1 (insert u.2 E)) := by
    unfold badMass marginal
    apply Finset.sum_congr rfl
    intro o _
    by_cases a : u.1∈M o <;> by_cases b : u.2∈M o <;>
      simp [bad,event,Finset.insert_subset_iff,a,b]
  let X:=U.filter (fun u=>u.1∈E ∨ u.2∈E)
  have single (u) (hu : u∈U) : badMass out w M E (bad u) ≤
      C*μ^(E.card+2) + if u∈X then C*μ^(E.card+1) else 0 := by
    have d:=different ne hu
    have nt:=pins u hu
    rw [hit]
    by_cases a : u.1∈E <;> by_cases b : u.2∈E
    · exact (nt a b).elim
    · have hc : (insert u.1 (insert u.2 E)).card=E.card+1 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem a),Finset.card_insert_of_notMem b]
      have rate := upper (insert u.1 (insert u.2 E)) (by omega)
      rw [hc] at rate
      have xx : u∈X := Finset.mem_filter.mpr ⟨hu,Or.inl a⟩
      rw [if_pos xx]
      exact rate.trans (le_add_of_nonneg_left (by positivity))
    · have hc : (insert u.1 (insert u.2 E)).card=E.card+1 := by
        rw [Finset.insert_eq_of_mem b,Finset.card_insert_of_notMem a]
      have rate := upper (insert u.1 (insert u.2 E)) (by omega)
      rw [hc] at rate
      have xx : u∈X := Finset.mem_filter.mpr ⟨hu,Or.inr b⟩
      rw [if_pos xx]
      exact rate.trans (le_add_of_nonneg_left (by positivity))
    · have hc : (insert u.1 (insert u.2 E)).card=E.card+2 := by
        simp [Finset.card_insert_of_notMem,b,d,a]
      have rate := upper (insert u.1 (insert u.2 E)) (by omega)
      rw [hc] at rate
      have xx : u∉X := by simp [X,a,b]
      simpa only [if_neg xx,add_zero] using rate
  have all:=(union_bound out w M E w0 U bad).trans (Finset.sum_le_sum single)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_mem,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at all
  have nX : (U∩X).card ≤ 2*E.card := (Finset.card_le_card Finset.inter_subset_right).trans (pinned_options ..)
  have boundU:=mul_le_mul_of_nonneg_right
     (by exact_mod_cast num_options n axes p q : (U.card:ℚ)≤axes.card) (show 0≤C*μ^(E.card+2) by positivity)
  have boundX:=mul_le_mul_of_nonneg_right
     (by exact_mod_cast nX : ((U∩X).card:ℚ)≤2*E.card) (show 0≤C*μ^(E.card+1) by positivity)
  exact (all.trans (add_le_add boundU boundX)).trans_eq (by simp [pow_add];ring)

end SharedAxes

end NoFourCircle.JointPattern
