import NoFourOnACircleV3_1_Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # The determinant predicate and actual real lines and circles

This module exposes the geometric meaning of the finite extremal problem.
The circle parameter is the squared radius. Allowing zero or negative values
does not change admissibility: those loci contain at most one point.
No asymptotic or counting hypothesis is used here.
-/
namespace NoFourCircle.EuclideanSemantics
noncomputable section
attribute [local instance] Classical.propDecidable

def OnRealLine (a b c : ℝ) (p : GridPoint) : Prop :=
  a * p.x + b * p.y = c

def OnRealCircle (a b radiusSquared : ℝ) (p : GridPoint) : Prop :=
  ((p.x : ℝ) - a)^2 + ((p.y : ℝ) - b)^2 = radiusSquared

def RealCollinear (p q r s : GridPoint) : Prop :=
  ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ z ∈ [p,q,r,s], OnRealLine a b c z

def RealConcyclic (p q r s : GridPoint) : Prop :=
  ∃ a b radiusSquared : ℝ, ∀ z ∈ [p,q,r,s], OnRealCircle a b radiusSquared z

private def dot (a b c : ℝ) (v : LiftVec) : ℝ := a*v.x+b*v.y+c*v.z

private theorem real_normal_det {p q r s : GridPoint} (a b c : ℝ)
    (nonzero : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hq : dot a b c (liftDifference p q) = 0)
    (hr : dot a b c (liftDifference p r) = 0)
    (hs : dot a b c (liftDifference p s) = 0) : liftedDet p q r s = 0 := by
  let u := liftDifference p q
  let v := liftDifference p r
  let w := liftDifference p s
  change dot a b c u = 0 at hq
  change dot a b c v = 0 at hr
  change dot a b c w = 0 at hs
  have hx : a * (liftDot (liftCross u v) w : ℝ) = 0 := by
    dsimp [dot] at hq hr hs
    dsimp [liftDot,liftCross]
    push_cast
    linear_combination ((v.y:ℝ)*w.z-(v.z:ℝ)*w.y)*hq +
      ((w.y:ℝ)*u.z-(w.z:ℝ)*u.y)*hr + ((u.y:ℝ)*v.z-(u.z:ℝ)*v.y)*hs
  have hy : b * (liftDot (liftCross u v) w : ℝ) = 0 := by
    dsimp [dot] at hq hr hs
    dsimp [liftDot,liftCross]
    push_cast
    linear_combination ((v.z:ℝ)*w.x-(v.x:ℝ)*w.z)*hq +
      ((w.z:ℝ)*u.x-(w.x:ℝ)*u.z)*hr + ((u.z:ℝ)*v.x-(u.x:ℝ)*v.z)*hs
  have hz : c * (liftDot (liftCross u v) w : ℝ) = 0 := by
    dsimp [dot] at hq hr hs
    dsimp [liftDot,liftCross]
    push_cast
    linear_combination ((v.x:ℝ)*w.y-(v.y:ℝ)*w.x)*hq +
      ((w.x:ℝ)*u.y-(w.y:ℝ)*u.x)*hr + ((u.x:ℝ)*v.y-(u.y:ℝ)*v.x)*hs
  have h : (liftDot (liftCross u v) w : ℝ) = 0 := by
    rcases nonzero with ha | hb | hc
    · exact (mul_eq_zero.mp hx).resolve_left ha
    · exact (mul_eq_zero.mp hy).resolve_left hb
    · exact (mul_eq_zero.mp hz).resolve_left hc
  exact_mod_cast h

theorem realCollinear_of_collinear {p q r s : GridPoint} (h : Collinear p q r s) :
    RealCollinear p q r s := by
  obtain ⟨v,vz,vnz,hq,hr,hs⟩ := h
  refine ⟨v.x,v.y,(v.x:ℝ)*p.x+(v.y:ℝ)*p.y,?_,?_⟩
  · exact_mod_cast vnz
  · have step (z : GridPoint) (hz : liftDot v (liftDifference p z) = 0) :
        OnRealLine v.x v.y ((v.x:ℝ)*p.x+(v.y:ℝ)*p.y) z := by
      dsimp [liftDot,liftDifference] at hz
      rw [vz] at hz
      simp only [zero_mul,add_zero] at hz
      have hz' : (v.x:ℝ)*((z.x:ℝ)-p.x)+(v.y:ℝ)*((z.y:ℝ)-p.y) = 0 := by
        exact_mod_cast hz
      dsimp [OnRealLine]
      linarith only [hz']
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rfl
    · exact step _ hq
    · exact step _ hr
    · exact step _ hs

theorem realConcyclic_of_concyclic {p q r s : GridPoint} (h : Concyclic p q r s) :
    RealConcyclic p q r s := by
  obtain ⟨v,vnz,hq,hr,hs⟩ := h
  let a : ℝ := -(v.x:ℝ)/(2*v.z)
  let b : ℝ := -(v.y:ℝ)/(2*v.z)
  let rad : ℝ := ((p.x:ℝ)-a)^2+((p.y:ℝ)-b)^2
  have nz : (v.z:ℝ) ≠ 0 := by exact_mod_cast vnz
  have step (z : GridPoint) (hz : liftDot v (liftDifference p z) = 0) :
      OnRealCircle a b rad z := by
    dsimp [liftDot,liftDifference] at hz
    have hz' : (v.x:ℝ)*((z.x:ℝ)-p.x)+(v.y:ℝ)*((z.y:ℝ)-p.y)+
        (v.z:ℝ)*((z.x:ℝ)*z.x+(z.y:ℝ)*z.y-((p.x:ℝ)*p.x+(p.y:ℝ)*p.y)) = 0 := by
      exact_mod_cast hz
    dsimp [OnRealCircle,rad,a,b]
    field_simp
    linear_combination (4*(v.z:ℝ))*hz'
  refine ⟨a,b,rad,?_⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rfl
  · exact step _ hq
  · exact step _ hr
  · exact step _ hs

theorem determinant_zero_of_realCollinear {p q r s : GridPoint}
    (h : RealCollinear p q r s) : liftedDet p q r s = 0 := by
  obtain ⟨a,b,c,nonzero,points⟩ := h
  have step (z : GridPoint) (hz : z ∈ [p,q,r,s]) : dot a b 0 (liftDifference p z) = 0 := by
    have hp := points p (by simp)
    have hh := points z hz
    dsimp [OnRealLine] at hp hh
    dsimp [dot,liftDifference]
    push_cast
    linear_combination hh-hp
  exact real_normal_det a b 0 (nonzero.imp_right Or.inl)
    (step q (by simp)) (step r (by simp)) (step s (by simp))

theorem determinant_zero_of_realConcyclic {p q r s : GridPoint}
    (h : RealConcyclic p q r s) : liftedDet p q r s = 0 := by
  obtain ⟨a,b,rad,points⟩ := h
  have step (z : GridPoint) (hz : z ∈ [p,q,r,s]) : dot (-2*a) (-2*b) 1 (liftDifference p z) = 0 := by
    have hp := points p (by simp)
    have hh := points z hz
    dsimp [OnRealCircle] at hp hh
    dsimp [dot,liftDifference]
    push_cast
    linear_combination hh-hp
  exact real_normal_det (-2*a) (-2*b) 1 (Or.inr (Or.inr one_ne_zero))
    (step q (by simp)) (step r (by simp)) (step s (by simp))

/-- The original computational predicate forbids exactly four distinct points
on a real line or a real circle. -/
theorem forbidden_iff_real_geometry (p q r s : GridPoint) :
    Forbidden p q r s ↔ FourDistinct p q r s ∧
      (RealCollinear p q r s ∨ RealConcyclic p q r s) := by
  constructor
  · intro h
    obtain ⟨distinct,line | circle⟩ := (forbidden_iff_geometry p q r s).mp h
    · exact ⟨distinct,Or.inl (realCollinear_of_collinear line)⟩
    · exact ⟨distinct,Or.inr (realConcyclic_of_concyclic circle)⟩
  · rintro ⟨distinct,line | circle⟩
    · exact ⟨distinct,determinant_zero_of_realCollinear line⟩
    · exact ⟨distinct,determinant_zero_of_realConcyclic circle⟩

def RealAdmissible (X : List GridPoint) : Prop :=
  X.Nodup ∧ ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, ∀ s ∈ X,
    FourDistinct p q r s → ¬RealCollinear p q r s ∧ ¬RealConcyclic p q r s

theorem admissible_iff_realAdmissible (X : List GridPoint) :
    IsAdmissible X ↔ RealAdmissible X := by
  simp only [IsAdmissible,RealAdmissible,forbidden_iff_real_geometry,not_and,not_or]


/-- Literal cardinality formulation: every real line and circle contains at
most three selected points. The line normal must be nonzero. -/
def CapacityAdmissible (X : List GridPoint) : Prop :=
  X.Nodup ∧
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      (X.toFinset.filter (OnRealLine a b c)).card ≤ 3) ∧
    (∀ a b radiusSquared : ℝ,
      (X.toFinset.filter (OnRealCircle a b radiusSquared)).card ≤ 3)

private theorem filter_card_le_three_iff (X : List GridPoint) (P : GridPoint → Prop) :
    (X.toFinset.filter P).card ≤ 3 ↔
      ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, ∀ s ∈ X,
        FourDistinct p q r s → P p → P q → P r → P s → False := by
  constructor
  · intro small p hp q hq r hr s hs distinct pp pq pr ps
    obtain ⟨hpq,hpr,hps,hqr,hqs,hrs⟩ := distinct
    have four : ({p,q,r,s} : Finset GridPoint).card = 4 :=
      Finset.card_eq_four.mpr ⟨p,q,r,s,hpq,hpr,hps,hqr,hqs,hrs,rfl⟩
    have sub : ({p,q,r,s} : Finset GridPoint) ⊆ X.toFinset.filter P := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨by simpa using hp,pp⟩
      · exact Finset.mem_filter.mpr ⟨by simpa using hq,pq⟩
      · exact Finset.mem_filter.mpr ⟨by simpa using hr,pr⟩
      · exact Finset.mem_filter.mpr ⟨by simpa using hs,ps⟩
    have card := Finset.card_le_card sub
    omega
  · intro no
    by_contra big
    have fourle : 4 ≤ (X.toFinset.filter P).card := by omega
    obtain ⟨T,sub,four⟩ := Finset.exists_subset_card_eq fourle
    obtain ⟨p,q,r,s,hpq,hpr,hps,hqr,hqs,hrs,rfl⟩ := Finset.card_eq_four.mp four
    have pm := Finset.mem_filter.mp (sub (by simp : p ∈ ({p,q,r,s} : Finset GridPoint)))
    have qm := Finset.mem_filter.mp (sub (by simp : q ∈ ({p,q,r,s} : Finset GridPoint)))
    have rm := Finset.mem_filter.mp (sub (by simp : r ∈ ({p,q,r,s} : Finset GridPoint)))
    have sm := Finset.mem_filter.mp (sub (by simp : s ∈ ({p,q,r,s} : Finset GridPoint)))
    exact no p (by simpa using pm.1) q (by simpa using qm.1)
      r (by simpa using rm.1) s (by simpa using sm.1)
      ⟨hpq,hpr,hps,hqr,hqs,hrs⟩ pm.2 qm.2 rm.2 sm.2

/-- The finite predicate used to define F is equivalent to the manuscript's
condition on every real line and circle, with the cardinality bound exactly 3. -/
theorem admissible_iff_capacity (X : List GridPoint) :
    IsAdmissible X ↔ CapacityAdmissible X := by
  rw [admissible_iff_realAdmissible]
  constructor
  · rintro ⟨nodup,law⟩
    refine ⟨nodup,?_,?_⟩
    · intro a b c normal
      apply (filter_card_le_three_iff X _).mpr
      intro p hp q hq r hr s hs distinct pp pq pr ps
      apply (law p hp q hq r hr s hs distinct).1
      refine ⟨a,b,c,normal,?_⟩
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · intro a b radiusSquared
      apply (filter_card_le_three_iff X _).mpr
      intro p hp q hq r hr s hs distinct pp pq pr ps
      apply (law p hp q hq r hr s hs distinct).2
      refine ⟨a,b,radiusSquared,?_⟩
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · rintro ⟨nodup,lines,circles⟩
    refine ⟨nodup,?_⟩
    intro p hp q hq r hr s hs distinct
    constructor
    · rintro ⟨a,b,c,normal,points⟩
      exact (filter_card_le_three_iff X _).mp (lines a b c normal)
        p hp q hq r hr s hs distinct (points p (by simp)) (points q (by simp))
          (points r (by simp)) (points s (by simp))
    · rintro ⟨a,b,radiusSquared,points⟩
      exact (filter_card_le_three_iff X _).mp (circles a b radiusSquared)
        p hp q hq r hr s hs distinct (points p (by simp)) (points q (by simp))
          (points r (by simp)) (points s (by simp))


/-- The computational maximum is attained by an admissible selection and
bounds every admissible selection, now using the real line/circle capacities. -/
theorem hostMaximum_spec_capacity (B : List GridPoint) :
    (∃ X : List GridPoint, X.Sublist B ∧ CapacityAdmissible X ∧
      X.length = hostMaximum B) ∧
    (∀ X : List GridPoint, X.Sublist B → CapacityAdmissible X →
      X.length ≤ hostMaximum B) := by
  obtain ⟨sub,good,size⟩ := hostWinner_spec B
  constructor
  · exact ⟨hostWinner B,sub,(admissible_iff_capacity _).mp good,size⟩
  · intro X contained capacity
    exact le_hostMaximum contained ((admissible_iff_capacity X).mpr capacity)

/-- The rectangular extremal function is the actual maximum for the real
geometric condition, rather than an independently postulated sequence. -/
theorem rectF_spec_capacity (n m : ℕ) :
    (∃ X : List GridPoint, X.Sublist (rectanglePoints n m) ∧
      CapacityAdmissible X ∧ X.length = rectF n m) ∧
    (∀ X : List GridPoint, X.Sublist (rectanglePoints n m) →
      CapacityAdmissible X → X.length ≤ rectF n m) :=
  hostMaximum_spec_capacity (rectanglePoints n m)

/-- The square F used in the asymptotic bounds has the same geometric maximum
specification. -/
theorem F_spec_capacity (n : ℕ) :
    (∃ X : List GridPoint, X.Sublist (squarePoints n) ∧
      CapacityAdmissible X ∧ X.length = F n) ∧
    (∀ X : List GridPoint, X.Sublist (squarePoints n) →
      CapacityAdmissible X → X.length ≤ F n) :=
  hostMaximum_spec_capacity (squarePoints n)

end
end NoFourCircle.EuclideanSemantics
