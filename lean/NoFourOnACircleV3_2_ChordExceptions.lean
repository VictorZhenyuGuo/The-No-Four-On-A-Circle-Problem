import NoFourOnACircleV3_2_LineExceptions
import NoFourOnACircleV3_2_OldSpread

/-! # Exceptional fixed incidences and extra bisector equalities -/
namespace NoFourCircle.ThirdLayer.LineExceptions
open FirstSource RootTestGeometry TwoAxisRoots JointPattern JointPattern.History
open PaperPattern.Rejection
noncomputable section
attribute [local instance] Classical.propDecidable

def properPin (l : Carrier) (p d : Site) := det l.d d≠0 ∨ aligned d l.p p=false

def pins (n : ℕ) (l : Carrier) (p d : Site) := (sites n l).filter (fun u=>aligned d p u)

theorem pin_count (n : ℕ) (l : Carrier) (p d : Site) (ok : properPin l p d) : (pins n l p d).card≤1 := by
  by_cases transversal : det l.d d≠0
  · apply Finset.card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨ax,bx⟩:=Finset.mem_filter.mp hx
    obtain ⟨ay,cy⟩:=Finset.mem_filter.mp hy
    apply point_inj
    exact line_intersection_unique (d:=point l.d) (e:=point d) (p:=point l.p) (q:=point p) transversal
      (of_decide_eq_true (Finset.mem_filter.mp ax).2) (of_decide_eq_true (Finset.mem_filter.mp ay).2)
      (of_decide_eq_true bx) (of_decide_eq_true cy)
  have none : pins n l p d=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨root,anchor⟩:=Finset.mem_filter.mp hx
    have line : aligned d l.p x=true := turn l.nz (not_ne_iff.mp transversal) (Finset.mem_filter.mp root).2
    have l1 : parallel (point d) (point l.p) (point x):=of_decide_eq_true line
    have l2 : parallel (point d) (point p) (point x):=of_decide_eq_true anchor
    have yes : aligned d l.p p=true := by
      apply decide_eq_true
      change parallel (point d) (point l.p) (point p)
      unfold parallel at *
      linarith only [l1,l2]
    have off:=ok.resolve_left transversal
    simp [yes] at off
  simp [none]

theorem pin_mass {Ω : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site)
    (wp : ∀o∈out,0≤w o) (T : Finset Site) (n : ℕ) (l : Carrier) (p d : Site) (ok : properPin l p d)
    (C s : ℚ) (cp : 0≤C) (sp : 0≤s)
    (spread : ∀X : Finset Site,X.card≤T.card+1→marginal out w M X≤C*s^X.card) :
    badMass out w M T (fun o=>∃x∈pins n l p d,Disjoint T {x} ∧ {x}⊆M o) ≤ C*s^T.card*s := by
  have f:=fresh_witness out w M wp T (pins n l p d) (fun x=>{x}) 1 (by simp) C s cp sp spread
  have k : (((pins n l p d).card:ℕ):ℚ)≤1 := by exact_mod_cast pin_count n l p d ok
  simpa only [pow_one,one_mul] using f.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (by positivity)) (pow_nonneg sp 1))

/-- The first coordinate ranges along its physical supporting line. All other
coordinates, including the other chord and the partner, are in U. -/
def chords {ι : Type*} (n : ℕ) (l : Carrier) (U : Finset ι) (partner : ι→Site) (target : ι→ℤ) :=
  ((sites n l) ×ˢ U).filter (fun a=>Pools.polar (point l.d) (point a.1) (point (partner a.2))=target a.2)

theorem chord_count {ι : Type*} (n : ℕ) (l : Carrier) (U : Finset ι) (partner : ι→Site) (target : ι→ℤ) :
    (chords n l U partner target).card≤U.card := by
  have nz : (point l.d).x≠0 ∨ (point l.d).y≠0 := by by_contra! h;exact l.nz (Prod.ext h.1 h.2)
  have props (x) (hx : x∈chords n l U partner target) := Finset.mem_filter.mp hx
  apply Finset.card_le_card_of_injOn Prod.snd (fun x hx=>(Finset.mem_product.mp (props x hx).1).2)
  intro x hx y hy eq
  apply Prod.ext _ eq
  have a:=props x hx
  have b:=props y hy
  have ga : parallel (point l.d) (point l.p) (point x.1) := of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_product.mp a.1).1).2
  have gb : parallel (point l.d) (point l.p) (point y.1) := of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_product.mp b.1).1).2
  have eqp := a.2
  rw [eq] at eqp
  have ep:=eqp.trans b.2.symm
  exact point_inj (reflection_unique nz (c:=Pools.polar (point l.d) (point x.1) (point l.p)) ⟨ga,rfl⟩
    ⟨gb,by dsimp only [Pools.polar] at *;linarith only [ep]⟩)

/-- The affected marks may include all other endpoints, with repeated
prescriptions already identified. -/
theorem chord_mass {Ω ι : Type*} (out : Finset Ω) (w : Ω→ℚ) (M : Ω→Finset Site)
    (wp : ∀o∈out,0≤w o) (T : Finset Site) (n : ℕ) (l : Carrier) (U : Finset ι)
    (partner : ι→Site) (target : ι→ℤ) (mark : Site×ι→Finset Site)
    (k : ℕ) (sz : ∀i∈chords n l U partner target,(mark i).card=k)
    (C s : ℚ) (cp : 0≤C) (sp : 0≤s)
    (spread : ∀X : Finset Site,X.card≤T.card+k→marginal out w M X≤C*s^X.card) :
    badMass out w M T (fun o=>∃i∈chords n l U partner target,Disjoint T (mark i) ∧ mark i⊆M o) ≤
      U.card*(C*s^T.card)*s^k := by
  have f:=fresh_witness out w M wp T (chords n l U partner target) mark k sz C s cp sp spread
  exact f.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast chord_count n l U partner target) (by positivity)) (pow_nonneg sp _))

end
end NoFourCircle.ThirdLayer.LineExceptions
