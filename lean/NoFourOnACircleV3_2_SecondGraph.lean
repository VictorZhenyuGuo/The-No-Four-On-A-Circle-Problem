import NoFourOnACircleV3_2_FirstMatching
import NoFourOnACircleV3_2_SecondSampler

/-! # The second-layer incidence graph on the integer square

Each site has one line slot and one bisector slot for every heavy
direction. A missing old partner gives that site's private label. Real
bisectors use their exact doubled normal intercept. -/
namespace NoFourCircle.SecondGraph
open FirstLineGraph FirstDirections FiniteTypedHypergraph
noncomputable section

def oldCandidates {n : ℕ} (old : Finset (Site n)) (d : ℤ×ℤ) (p : Site n) :=
  old.filter (fun u=>u≠p ∧ intercept d u=intercept d p)

def partner {n : ℕ} (old : Finset (Site n)) (d : ℤ×ℤ) (p : Site n) : Option (Site n) :=
  if h : (oldCandidates old d p).Nonempty then some ((oldCandidates old d p).min' h) else none

theorem partner_spec {n : ℕ} {old : Finset (Site n)} {d : ℤ×ℤ} {p u : Site n}
    (h : partner old d p=some u) : u∈old ∧ u≠p ∧ intercept d u=intercept d p := by
  unfold partner at h
  split at h
  · next has =>
      have hu := Option.some.inj h
      rw [←hu]
      exact Finset.mem_filter.mp (Finset.min'_mem _ has)
  · cases h

theorem partner_eq {n : ℕ} (old : Finset (Site n)) (d : ℤ×ℤ) (p u : Site n)
    (seen : u∈old) (diff : u≠p) (aligned : intercept d u=intercept d p)
    (unique : ∀x∈old,∀y∈old,intercept d x=intercept d y→x=y) :
    partner old d p=some u := by
  let good := oldCandidates old d p
  have hu : u∈good := Finset.mem_filter.mpr ⟨seen,diff,aligned⟩
  have has : good.Nonempty := ⟨u,hu⟩
  let m := good.min' has
  have inf := Finset.mem_filter.mp (show m∈oldCandidates old d p from Finset.min'_mem _ has)
  have hit := unique m inf.1 u seen (inf.2.2.trans aligned.symm)
  rw [partner,dif_pos has];exact congrArg some hit

/-- The bisector equation at a doubled test point z reads d·z=polar. -/
def polar {n : ℕ} (d : ℤ×ℤ) (p u : Site n) : ℤ :=
  d.1*((coordinates p).1+(coordinates u).1)+d.2*((coordinates p).2+(coordinates u).2)

def keyValue {n : ℕ} (old : Finset (Site n)) (d : ℤ×ℤ) (p : Site n) : Sum (Site n) ℤ :=
  match partner old d p with
  | none => .inl p
  | some u => .inr (polar d p u)

private def carrier {n : ℕ} {α : Type} [DecidableEq α] (f : Site n→α) (p : Site n) :=
  Finset.univ.filter (fun u=>f u=f p)

private theorem carrier_nonempty {n : ℕ} {α : Type} [DecidableEq α] (f : Site n→α) (p : Site n) :
    (carrier f p).Nonempty := ⟨p,by simp [carrier]⟩

def compress {n : ℕ} {α : Type} [DecidableEq α] (f : Site n→α) (p : Site n) : Site n :=
  (carrier f p).min' (carrier_nonempty f p)

theorem compress_eq {n : ℕ} {α : Type} [DecidableEq α] (f : Site n→α) (p q : Site n) :
    compress f p=compress f q ↔ f p=f q := by
  constructor
  · have id (x : Site n) : f (compress f x)=f x :=
      (Finset.mem_filter.mp (Finset.min'_mem (carrier f x) (carrier_nonempty f x))).2
    intro e;exact (id p).symm.trans ((congrArg f e).trans (id q))
  · intro h
    have same : carrier f p=carrier f q := by simp [carrier,h]
    unfold compress
    congr 1

abbrev Dir (r : ℕ) := Fin (inventory r).length
abbrev Role (r : ℕ) := Fin (2*(inventory r).length)
def slot {r : ℕ} (kind : Fin 2) (d : Dir r) : Role r := finProdFinEquiv (kind,d)

def key {n : ℕ} (r : ℕ) (old : Finset (Site n)) (i : Role r) (p : Site n) : Site n :=
  let a : Fin 2 × Dir r := finProdFinEquiv.symm i
  if a.1=0 then lineLabel (direction r a.2) p else compress (keyValue old (direction r a.2)) p

def secondGraph {n : ℕ} (r : ℕ) (old : Finset (Site n)) := graph (key r old)

theorem counts {n r : ℕ} (old : Finset (Site n)) :
    (secondGraph r old).edgeCount=n*n ∧ (secondGraph r old).vertexCount=2*(inventory r).length*(n*n) ∧
      (secondGraph r old).FixedSlots (fun _=>1) := ⟨rfl,rfl,fixed _⟩

theorem line_key {n r : ℕ} (old : Finset (Site n)) (i : Dir r) (p u : Site n) :
    key r old (slot 0 i) p=key r old (slot 0 i) u ↔ intercept (direction r i) p=intercept (direction r i) u := by
  simpa [key,slot] using label_eq (direction r i) p u

theorem axis_key {n r : ℕ} (old : Finset (Site n)) (i : Dir r) (p u : Site n) :
    key r old (slot 1 i) p=key r old (slot 1 i) u ↔
      keyValue old (direction r i) p=keyValue old (direction r i) u := by
  simpa [key,slot] using compress_eq (keyValue old (direction r i)) p u

theorem axis_collision {n r : ℕ} (old : Finset (Site n)) (i : Dir r) (p q : Site n) (ne : p≠q) :
    key r old (slot 1 i) p=key r old (slot 1 i) q ↔
    ∃u v,partner old (direction r i) p=some u ∧ partner old (direction r i) q=some v ∧
      polar (direction r i) p u=polar (direction r i) q v := by
  rw [axis_key];unfold keyValue
  cases hp : partner old (direction r i) p <;> cases hq : partner old (direction r i) q <;> simp [ne]

/-- Equality of normal intercepts for actual grid chords is equality of
their geometric perpendicular bisectors. -/
theorem axis_equation {n : ℕ} (d : ℤ×ℤ) (p u : Site n) (nonzero : d.1≠0 ∨ d.2≠0)
    (ne : p≠u) (along : intercept d p=intercept d u) (z : ProbeGraph.Site) :
    ProbeGraph.axisOf (coordinates p) (coordinates u) z ↔ d.1*z.1+d.2*z.2=polar d p u := by
  let x := (coordinates u).1-(coordinates p).1
  let y := (coordinates u).2-(coordinates p).2
  let A := z.1-((coordinates p).1+(coordinates u).1)
  let C := z.2-((coordinates p).2+(coordinates u).2)
  have perp : d.1*y=d.2*x := by dsimp [x,y];unfold intercept at along;linarith
  have nx : x≠0 ∨ y≠0 := by
    by_contra! h
    apply ne
    apply coordinates_injective
    apply Prod.ext <;> dsimp [x,y] at h <;> omega
  have lhs : ProbeGraph.axisOf (coordinates p) (coordinates u) z ↔ x*A+y*C=0 := by
    unfold ProbeGraph.axisOf
    dsimp only [x,y,A,C]
    ring_nf
  have rhs : d.1*z.1+d.2*z.2=polar d p u ↔ d.1*A+d.2*C=0 := by
    dsimp [A,C,polar];constructor <;> intro h <;> linarith
  rw [lhs,rhs]
  constructor
  · intro h
    rcases nx with xx|yy
    · apply (Int.mul_eq_zero.mp (show x*(d.1*A+d.2*C)=0 by linear_combination d.1*h-C*perp)).resolve_left xx
    · apply (Int.mul_eq_zero.mp (show y*(d.1*A+d.2*C)=0 by linear_combination d.2*h+A*perp)).resolve_left yy
  · intro h
    rcases nonzero with e|e
    · apply (Int.mul_eq_zero.mp (show d.1*(x*A+y*C)=0 by linear_combination x*h+C*perp)).resolve_left e
    · apply (Int.mul_eq_zero.mp (show d.2*(x*A+y*C)=0 by linear_combination y*h-A*perp)).resolve_left e

theorem equal_axes {n : ℕ} (d : ℤ×ℤ) (p u q v : Site n) (dn : d.1≠0 ∨ d.2≠0)
    (pnu : p≠u) (qnv : q≠v) (up : intercept d p=intercept d u) (vq : intercept d q=intercept d v) :
    ProbeGraph.axisOf (coordinates p) (coordinates u)=ProbeGraph.axisOf (coordinates q) (coordinates v) ↔
      polar d p u=polar d q v := by
  constructor
  · intro h
    have mid := ProbeGraph.midpoint_on_axis (coordinates p) (coordinates u)
    rw [h,axis_equation d q v dn qnv vq] at mid
    exact mid
  · intro h
    funext z;apply propext
    rw [axis_equation d p u dn pnu up,axis_equation d q v dn qnv vq,h]

private theorem disjoint_of_keys {n r : ℕ} (old : Finset (Site n)) (p q : Site n) :
    (secondGraph r old).EdgeDisjoint p q ↔ ∀i : Role r, key r old i p≠key r old i q := by
  constructor
  · intro h i eq
    let v := vertex i (key r old i p)
    have pi : v∈(secondGraph r old).verticesOf p := (incident (key r old) _ _).mpr (by simp [v,vertex])
    have qi : v∈(secondGraph r old).verticesOf q := (incident (key r old) _ _).mpr (by simpa [v,vertex] using eq.symm)
    exact h v pi qi
  · intro h v pi qi
    exact h (finProdFinEquiv.symm v).1 (((incident (key r old) _ _).mp pi).trans ((incident (key r old) _ _).mp qi).symm)

/-- The candidate targets form a matching precisely when the real line
resources and the occupied real bisector resources do not collide. -/
theorem disjoint_iff {n r : ℕ} (old : Finset (Site n)) (p q : Site n) (ne : p≠q) :
    (secondGraph r old).EdgeDisjoint p q ↔ ∀i : Dir r,
      intercept (direction r i) p≠intercept (direction r i) q ∧
      ¬∃u v,partner old (direction r i) p=some u ∧ partner old (direction r i) q=some v ∧
        polar (direction r i) p u=polar (direction r i) q v := by
  rw [disjoint_of_keys]
  constructor
  · intro h i
    exact ⟨(fun eq=>h (slot 0 i) ((line_key old i p q).mpr eq)),
      (fun eq=>h (slot 1 i) ((axis_collision old i p q ne).mpr eq))⟩
  · rintro h i
    obtain ⟨⟨role,j⟩,rfl⟩ := finProdFinEquiv.surjective i
    fin_cases role
    · exact fun eq=>(h j).1 ((line_key old j p q).mp eq)
    · exact fun eq=>(h j).2 ((axis_collision old j p q ne).mp eq)

end
end NoFourCircle.SecondGraph
