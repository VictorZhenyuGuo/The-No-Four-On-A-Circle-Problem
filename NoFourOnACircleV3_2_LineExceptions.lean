import NoFourOnACircleV3_2_PairKernel
import NoFourOnACircleV3_2_TwoAxisRoots

/-! # Local witnesses for exceptional choices of line marks

Separate repeated same-label sites, which cost one site probability, from
an unintended heavy alignment of two distinct marks, which costs two.
The estimates retain the costs of all previously prescribed sites. -/
namespace NoFourCircle.ThirdLayer.LineExceptions
open FirstSource RootTestGeometry TwoAxisRoots JointPattern JointPattern.History
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

structure Carrier where
  p : Site
  d : Direction
  nz : d≠(0,0)
  deriving DecidableEq

def sites (n : ℕ) (l : Carrier) := (grid n).filter (fun u=>aligned l.d l.p u)
def det (d e : Direction) := d.1*e.2-d.2*e.1
def proper (l m : Carrier) (d : Direction) :=
  det l.d d≠0 ∨ det m.d d≠0 ∨ aligned d l.p m.p=false

def pairs (n : ℕ) (l m : Carrier) (d : Direction) :=
  ((sites n l) ×ˢ (sites n m)).filter (fun r=> r.1≠r.2 ∧ aligned d r.1 r.2)

private theorem parallel' {d p q : Site} (h : aligned d p q=true) : parallel (point d) (point p) (point q) := of_decide_eq_true h
private theorem sloped {d p q : Site} (h : parallel (point d) (point p) (point q)) : aligned d p q=true := decide_eq_true h
theorem turn {d e p q : Site} (nz : d≠(0,0)) (par : det d e=0) (h : aligned d p q=true) :
    aligned e p q=true := by
  let x:=q.1-p.1
  let y:=q.2-p.2
  have eq : d.1*y=d.2*x:=of_decide_eq_true h
  have pq : d.1*e.2=d.2*e.1:=sub_eq_zero.mp par
  apply decide_eq_true
  change e.1*y=e.2*x
  rcases (show d.1≠0∨d.2≠0 by by_contra! z;exact nz (Prod.ext z.1 z.2)) with dx|dy
  · exact mul_left_cancel₀ dx (by linear_combination e.1*eq-x*pq)
  · exact mul_left_cancel₀ dy (by linear_combination e.2*eq-y*pq)

private theorem cross_card (n : ℕ) (l m : Carrier) (ne : det l.d m.d≠0) : ((sites n l)∩(sites n m)).card≤1 := by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨ax,bx⟩:=Finset.mem_inter.mp hx
  obtain ⟨ay,cy⟩:=Finset.mem_inter.mp hy
  exact point_inj (line_intersection_unique (d:=point l.d) (e:=point m.d) ne (parallel' (Finset.mem_filter.mp ax).2)
      (parallel' (Finset.mem_filter.mp ay).2) (parallel' (Finset.mem_filter.mp bx).2) (parallel' (Finset.mem_filter.mp cy).2))

theorem alignment_count (n : ℕ) (l m : Carrier) (d : Direction) (safe : proper l m d) : (pairs n l m d).card≤n := by
  have props (x) (hx : x∈pairs n l m d) : x.1∈sites n l ∧ x.2∈sites n m ∧ x.1≠x.2 ∧ aligned d x.1 x.2=true :=
    let h:=Finset.mem_filter.mp hx
    let p:=Finset.mem_product.mp h.1
    ⟨p.1,p.2,h.2⟩
  by_cases left : det l.d d≠0
  · apply LE.le.trans _ (line_card n m.d m.nz m.p)
    apply Finset.card_le_card_of_injOn Prod.snd (fun x hx=>(props x hx).2.1)
    intro x hx y hy eq
    have a:=props x hx
    have b:=props y hy
    apply Prod.ext _ eq
    apply point_inj
    apply line_intersection_unique (d:=point l.d) (e:=point d) (p:=point l.p) (q:=point x.2) left
      (parallel' (Finset.mem_filter.mp a.1).2) (parallel' (Finset.mem_filter.mp b.1).2)
    · have h:=parallel' a.2.2.2;unfold parallel at *;linarith only [h]
    · have h:=parallel' b.2.2.2;rw [eq];unfold parallel at *;linarith only [h]
  by_cases right : det m.d d≠0
  · apply LE.le.trans _ (line_card n l.d l.nz l.p)
    apply Finset.card_le_card_of_injOn Prod.fst (fun x hx=>(props x hx).1)
    intro x hx y hy eq
    have a:=props x hx
    have b:=props y hy
    apply Prod.ext eq
    apply point_inj
    apply line_intersection_unique (d:=point m.d) (e:=point d) (p:=point m.p) (q:=point x.1) right
      (parallel' (Finset.mem_filter.mp a.2.1).2) (parallel' (Finset.mem_filter.mp b.2.1).2) (parallel' a.2.2.2)
    rw [eq];exact parallel' b.2.2.2
  have off:= (safe.resolve_left left).resolve_left right
  have none : pairs n l m d=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have a:=props x hx
    have b:=parallel' (turn l.nz (not_ne_iff.mp left) (Finset.mem_filter.mp a.1).2)
    have c:=parallel' (turn m.nz (not_ne_iff.mp right) (Finset.mem_filter.mp a.2.1).2)
    have e:=parallel' a.2.2.2
    have z : aligned d l.p m.p=true := by apply sloped;unfold parallel at *;linarith only [b,c,e]
    simp [z] at off
  simp [none]

/-- A union of local witnesses, each consisting of k fresh sites. Other
ordinary occupancy indicators may simply be bounded by one. -/
theorem fresh_witness {Ω ι : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site)
    (wp : ∀o∈out,0≤w o) (T : Finset Site) (U : Finset ι) (mark : ι→Finset Site)
    (k : ℕ) (sz : ∀i∈U,(mark i).card=k) (C s : ℚ) (cp : 0≤C) (sp : 0≤s)
    (spread : ∀X : Finset Site,X.card≤T.card+k→marginal out w M X≤C*s^X.card) :
    badMass out w M T (fun o=>∃i∈U,Disjoint T (mark i) ∧ mark i⊆M o)≤U.card*(C*s^T.card)*s^k := by
  have bound:=(union_bound out w M T wp U (fun i o=>Disjoint T (mark i) ∧ mark i⊆M o))
  have per (i) (hi : i∈U) : badMass out w M T (fun o=>Disjoint T (mark i) ∧ mark i⊆M o)≤C*s^T.card*s^k := by
    by_cases free : Disjoint T (mark i)
    · have eq : badMass out w M T (fun o=>Disjoint T (mark i) ∧ mark i⊆M o)=marginal out w M (T∪mark i) := by
        unfold badMass marginal;apply Finset.sum_congr rfl
        intro o _
        by_cases h : T⊆M o <;> by_cases m : mark i⊆M o <;> simp [event,h,m,free,Finset.union_subset_iff]
      rw [eq]
      have order : (T∪mark i).card=T.card+k := (Finset.card_union_of_disjoint free).trans (congrArg (T.card+·) (sz i hi))
      simpa only [order,pow_add,mul_assoc] using spread _ order.le
    · simp [badMass,free];positivity
  exact (bound.trans (Finset.sum_le_sum per)).trans_eq (by simp;ring)

theorem distinct_mass {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site)
    (wp : ∀o∈out,0≤w o) (T : Finset Site) (n : ℕ) (l m : Carrier) (d : Direction) (safe : proper l m d)
    (C s : ℚ) (cp : 0≤C) (sp : 0≤s)
    (spread : ∀X : Finset Site,X.card≤T.card+2→marginal out w M X≤C*s^X.card) :
    badMass out w M T (fun o=>∃a∈pairs n l m d,Disjoint T {a.1,a.2} ∧ {a.1,a.2}⊆M o) ≤
      n*(C*s^T.card)*s^2 := by
  have f:=fresh_witness out w M wp T (pairs n l m d) (fun a=>{a.1,a.2}) 2
    (fun x hx=>by simp [(Finset.mem_filter.mp hx).2.1]) C s cp sp spread
  exact f.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast alignment_count n l m d safe) (by positivity)) (sq_nonneg s))

theorem coincident_mass {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site)
    (wp : ∀o∈out,0≤w o) (T : Finset Site) (n : ℕ) (l m : Carrier) (nonparallel : det l.d m.d≠0)
    (C s : ℚ) (cp : 0≤C) (sp : 0≤s)
    (spread : ∀X : Finset Site,X.card≤T.card+1→marginal out w M X≤C*s^X.card) :
    badMass out w M T (fun o=>∃x∈(sites n l)∩(sites n m),Disjoint T {x} ∧ {x}⊆M o) ≤ C*s^T.card*s := by
  have f:=fresh_witness out w M wp T ((sites n l)∩(sites n m)) (fun x=>{x}) 1
    (by simp) C s cp sp spread
  have k : (((sites n l∩sites n m).card:ℕ):ℚ)≤1 := by exact_mod_cast cross_card n l m nonparallel
  simp only [pow_one] at f
  exact f.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (by positivity)) sp).trans_eq (by ring))
end
end NoFourCircle.ThirdLayer.LineExceptions
