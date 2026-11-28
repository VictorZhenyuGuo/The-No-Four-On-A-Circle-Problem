import Std

/-!
# Grid geometry and finite combinatorial estimates

This module defines integer grid points and admissibility, proves bounds for finite
configurations, and gives conditional forms of the square and rectangular estimates.
For the main theorems on admissible finite sets, see `LiteralMainTheorems.lean`.
-/


namespace NoFourCircle


/-! ### Exact geometry on the integer grid

Translation of a lifted point uses its three coordinates `x, y, x² + y²`.
An affine plane in these coordinates cuts out either a line or a circle.
All coefficients and determinants below are unbounded mathematical integers.
-/

structure GridPoint where
  x : Int
  y : Int
  deriving DecidableEq, Repr

structure LiftVec where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def liftDifference (p q : GridPoint) : LiftVec :=
  ⟨q.x - p.x, q.y - p.y,
   (q.x * q.x + q.y * q.y) - (p.x * p.x + p.y * p.y)⟩

def liftDot (u v : LiftVec) : Int := u.x * v.x + u.y * v.y + u.z * v.z

def liftCross (u v : LiftVec) : LiftVec :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

def liftedDet (p q r s : GridPoint) : Int :=
  liftDot (liftCross (liftDifference p q) (liftDifference p r)) (liftDifference p s)

def FourDistinct (p q r s : GridPoint) : Prop :=
  p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s

instance (p q r s : GridPoint) : Decidable (FourDistinct p q r s) := by
  unfold FourDistinct
  infer_instance

/-- This computational test treats four collinear points as forbidden as well. -/
def Forbidden (p q r s : GridPoint) : Prop :=
  FourDistinct p q r s ∧ liftedDet p q r s = 0

instance (p q r s : GridPoint) : Decidable (Forbidden p q r s) := by
  unfold Forbidden
  infer_instance

def OnLiftedPlane (p q r s : GridPoint) (v : LiftVec) : Prop :=
  liftDot v (liftDifference p q) = 0 ∧ liftDot v (liftDifference p r) = 0 ∧
    liftDot v (liftDifference p s) = 0

/-- Integer coefficients of the line equation, with the constant set by `p`. -/
def Collinear (p q r s : GridPoint) : Prop :=
  ∃ v : LiftVec, v.z = 0 ∧ (v.x ≠ 0 ∨ v.y ≠ 0) ∧ OnLiftedPlane p q r s v

/-- A circle equation with rational coefficients cleared of denominators.
Its constant term is determined by `p`. Nonzero `v.z` distinguishes the
quadratic equation from the line case. -/
def Concyclic (p q r s : GridPoint) : Prop :=
  ∃ v : LiftVec, v.z ≠ 0 ∧ OnLiftedPlane p q r s v

private theorem cross_first_zero (u v : LiftVec) : liftDot (liftCross u v) u = 0 := by
  simp only [liftDot, liftCross]
  grind only

private theorem cross_second_zero (u v : LiftVec) : liftDot (liftCross u v) v = 0 := by
  simp only [liftDot, liftCross]
  grind only

private theorem det_swap_last (u v w : LiftVec) :
    liftDot (liftCross u w) v = -liftDot (liftCross u v) w := by
  simp only [liftDot, liftCross]
  grind only

private theorem det_zero_of_plane (v a b c : LiftVec)
    (hn : v.x ≠ 0 ∨ v.y ≠ 0 ∨ v.z ≠ 0)
    (ha : liftDot v a = 0) (hb : liftDot v b = 0) (hc : liftDot v c = 0) :
    liftDot (liftCross a b) c = 0 := by
  rcases hn with hx | hy | hz
  · have h : v.x * liftDot (liftCross a b) c =
        liftDot v a * (liftCross b c).x + liftDot v b * (liftCross c a).x +
          liftDot v c * (liftCross a b).x := by
      simp only [liftCross, liftDot]
      grind only
    rw [ha, hb, hc] at h
    simp at h
    rcases Int.mul_eq_zero.mp h with hzero | hzero
    · exact False.elim (hx hzero)
    · exact hzero
  · have h : v.y * liftDot (liftCross a b) c =
        liftDot v a * (liftCross b c).y + liftDot v b * (liftCross c a).y +
          liftDot v c * (liftCross a b).y := by
      simp only [liftCross, liftDot]
      grind only
    rw [ha, hb, hc] at h
    simp at h
    rcases Int.mul_eq_zero.mp h with hzero | hzero
    · exact False.elim (hy hzero)
    · exact hzero
  · have h : v.z * liftDot (liftCross a b) c =
        liftDot v a * (liftCross b c).z + liftDot v b * (liftCross c a).z +
          liftDot v c * (liftCross a b).z := by
      simp only [liftCross, liftDot]
      grind only
    rw [ha, hb, hc] at h
    simp at h
    rcases Int.mul_eq_zero.mp h with hzero | hzero
    · exact False.elim (hz hzero)
    · exact hzero

/-- The determinant test is equivalent to the two geometric equations on four
distinct sites. The forward direction constructs a normal using signed minors. -/
theorem forbidden_iff_geometry (p q r s : GridPoint) :
    Forbidden p q r s ↔ FourDistinct p q r s ∧ (Collinear p q r s ∨ Concyclic p q r s) := by
  constructor
  · rintro ⟨hdist, hdet⟩
    refine ⟨hdist, ?_⟩
    let a := liftDifference p q
    let b := liftDifference p r
    let c := liftDifference p s
    change liftDot (liftCross a b) c = 0 at hdet
    by_cases hab : (liftCross a b).z = 0
    · by_cases hac : (liftCross a c).z = 0
      · left
        refine ⟨⟨-a.y, a.x, 0⟩, rfl, ?_, ?_⟩
        · by_cases h : a.y = 0
          · right
            intro hx
            have hsame : p = q := by
              have hx' : q.x - p.x = 0 := hx
              have hy' : q.y - p.y = 0 := h
              have heqx : p.x = q.x := by omega
              have heqy : p.y = q.y := by omega
              cases p
              cases q
              simp only [GridPoint.mk.injEq]
              exact ⟨heqx, heqy⟩
            exact hdist.1 hsame
          · left
            exact Int.neg_ne_zero.mpr h
        · change liftDot ⟨-a.y, a.x, 0⟩ a = 0 ∧
            liftDot ⟨-a.y, a.x, 0⟩ b = 0 ∧ liftDot ⟨-a.y, a.x, 0⟩ c = 0
          simp only [liftCross] at hab hac
          simp only [liftDot]
          grind only
      · right
        refine ⟨liftCross a c, hac, cross_first_zero a c, ?_, cross_second_zero a c⟩
        change liftDot (liftCross a c) b = 0
        simpa [hdet] using det_swap_last a b c
    · right
      exact ⟨liftCross a b, hab, cross_first_zero a b, cross_second_zero a b, hdet⟩
  · rintro ⟨hdist, hl | hc⟩
    · obtain ⟨v, _, hxy, hq, hr, hs⟩ := hl
      refine ⟨hdist, det_zero_of_plane v _ _ _ ?_ hq hr hs⟩
      rcases hxy with hx | hy
      · exact Or.inl hx
      · exact Or.inr (Or.inl hy)
    · obtain ⟨v, hz, hq, hr, hs⟩ := hc
      exact ⟨hdist, det_zero_of_plane v _ _ _ (Or.inr (Or.inr hz)) hq hr hs⟩

theorem horizontal_collinear (a b c d y : Int) :
    Collinear ⟨a,y⟩ ⟨b,y⟩ ⟨c,y⟩ ⟨d,y⟩ := by
  refine ⟨⟨0,1,0⟩, rfl, Or.inr (by decide), ?_⟩
  simp [OnLiftedPlane, liftDot, liftDifference]

/-- Horizontal chords in different rows with the same endpoint sum are concyclic.
The circle has integer normal coefficients after multiplying through by `z-y`. -/
theorem horizontal_concyclic {a b c d y z : Int} (hyz : y ≠ z) (hsum : a+b=c+d) :
    Concyclic ⟨a,y⟩ ⟨b,y⟩ ⟨c,z⟩ ⟨d,z⟩ := by
  have hd : d = a+b-c := by omega
  subst d
  refine ⟨⟨-(z-y)*(a+b), y*y-z*z-a*b+c*(a+b-c), z-y⟩, ?_, ?_⟩
  · change z-y ≠ 0
    omega
  · simp only [OnLiftedPlane, liftDot, liftDifference]
    grind only

theorem horizontal_forbidden {a b c d y z : Int} (hab : a ≠ b) (hcd : c ≠ d)
    (hyz : y ≠ z) (hsum : a+b=c+d) :
    Forbidden ⟨a,y⟩ ⟨b,y⟩ ⟨c,z⟩ ⟨d,z⟩ := by
  apply (forbidden_iff_geometry _ _ _ _).2
  refine ⟨?_, Or.inr (horizontal_concyclic hyz hsum)⟩
  simp [FourDistinct, GridPoint.mk.injEq, hab, hcd, hyz]

/-- Numerator of squared distance to the rational center `(cx/den,cy/den)`.
The common denominator of those squared distances is `den²`. -/
def scaledSquaredDistance (p : GridPoint) (den cx cy : Int) : Int :=
  (den*p.x-cx)*(den*p.x-cx) + (den*p.y-cy)*(den*p.y-cy)

def OnRationalCircle (p q r s : GridPoint) : Prop :=
  ∃ den cx cy : Int, den ≠ 0 ∧
    scaledSquaredDistance q den cx cy = scaledSquaredDistance p den cx cy ∧
    scaledSquaredDistance r den cx cy = scaledSquaredDistance p den cx cy ∧
    scaledSquaredDistance s den cx cy = scaledSquaredDistance p den cx cy

private theorem normal_to_distance (p q : GridPoint) (v : LiftVec)
    (h : liftDot v (liftDifference p q) = 0) :
    scaledSquaredDistance q (2*v.z) (-v.x) (-v.y) =
      scaledSquaredDistance p (2*v.z) (-v.x) (-v.y) := by
  have eqn :
      scaledSquaredDistance q (2*v.z) (-v.x) (-v.y) -
      scaledSquaredDistance p (2*v.z) (-v.x) (-v.y) =
      4*v.z*liftDot v (liftDifference p q) := by
    simp only [scaledSquaredDistance, liftDot, liftDifference]
    grind only
  rw [h] at eqn
  omega

private theorem distance_to_normal (p q : GridPoint) {den cx cy : Int}
    (hden : den ≠ 0)
    (h : scaledSquaredDistance q den cx cy = scaledSquaredDistance p den cx cy) :
    liftDot ⟨-2*cx,-2*cy,den⟩ (liftDifference p q) = 0 := by
  have eqn :
      den * liftDot ⟨-2*cx,-2*cy,den⟩ (liftDifference p q) =
      scaledSquaredDistance q den cx cy - scaledSquaredDistance p den cx cy := by
    simp only [scaledSquaredDistance, liftDot, liftDifference]
    grind only
  rw [h] at eqn
  simp at eqn
  rcases Int.mul_eq_zero.mp eqn with hzero | hzero
  · exact False.elim (hden hzero)
  · exact hzero

/-- Completing the square identifies the lifted-plane circle predicate with an
explicit common rational center and a common squared radius. -/
theorem concyclic_iff_rational_circle (p q r s : GridPoint) :
    Concyclic p q r s ↔ OnRationalCircle p q r s := by
  constructor
  · rintro ⟨v, hv, hq, hr, hs⟩
    exact ⟨2*v.z, -v.x, -v.y, by omega, normal_to_distance _ _ v hq,
      normal_to_distance _ _ v hr, normal_to_distance _ _ v hs⟩
  · rintro ⟨den, cx, cy, hd, hq, hr, hs⟩
    exact ⟨⟨-2*cx,-2*cy,den⟩, hd, distance_to_normal _ _ hd hq,
      distance_to_normal _ _ hd hr, distance_to_normal _ _ hd hs⟩

/-- The four factors give the row version of the bisector obstruction exactly. -/
theorem horizontal_liftedDet (a b c d y z : Int) :
    liftedDet ⟨a,y⟩ ⟨b,y⟩ ⟨c,z⟩ ⟨d,z⟩ =
      (b-a)*(z-y)*(d-c)*(c+d-(a+b)) := by
  simp only [liftedDet, liftCross, liftDot, liftDifference]
  grind only


/-! ## Finite extremal functions

The following exhaustive searches are mathematical definitions. They are useful
on very small instances, and their running times grow exponentially or faster.
A legal selection is duplicate-free even if its host list contains repeats.
The order of a selection follows its host, so each subset of a duplicate-free
host has exactly one representative.
-/

def IsAdmissible (X : List GridPoint) : Prop :=
  X.Nodup ∧ ∀ p ∈ X, ∀ q ∈ X, ∀ r ∈ X, ∀ s ∈ X, ¬ Forbidden p q r s

instance (X : List GridPoint) : Decidable (IsAdmissible X) := by
  unfold IsAdmissible
  infer_instance

theorem empty_admissible : IsAdmissible [] := by simp [IsAdmissible]

def gridRowsFrom (n y : Nat) : Nat → List GridPoint
  | 0 => []
  | k+1 => (List.range n).map (fun (x : Nat) => (⟨(x : Int), (y : Int)⟩ : GridPoint)) ++
      gridRowsFrom n (y+1) k

def rectanglePoints (n m : Nat) : List GridPoint := gridRowsFrom n 0 m

theorem rectanglePoints_eq_rowsFrom (n m : Nat) :
    rectanglePoints n m = gridRowsFrom n 0 m := rfl

def squarePoints (n : Nat) : List GridPoint := rectanglePoints n n

/-- All subsequences, including the empty one. -/
def selections {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: t => let u := selections t; u ++ u.map (List.cons a)

theorem mem_selections_iff {α : Type} {X B : List α} :
    X ∈ selections B ↔ X.Sublist B := by
  induction B generalizing X with
  | nil =>
    constructor
    · intro h
      simp [selections] at h
      subst X
      exact .slnil
    · intro h
      cases h
      simp [selections]
  | cons a t ih =>
    simp only [selections, List.mem_append, List.mem_map]
    constructor
    · rintro (ht | ⟨u, hu, rfl⟩)
      · exact .cons a (ih.mp ht)
      · exact .cons₂ a (ih.mp hu)
    · intro h
      cases h with
      | cons _ h => exact Or.inl (ih.mpr h)
      | cons₂ _ h => exact Or.inr ⟨_, ih.mpr h, rfl⟩

/-- Return a longest accepted list, defaulting to the empty list. -/
def bestAmong {α : Type} (ok : List α → Bool) : List (List α) → List α
  | [] => []
  | a :: t =>
    let b := bestAmong ok t
    if ok a = true ∧ b.length < a.length then a else b

theorem bestAmong_good {α : Type} (ok : List α → Bool) (h0 : ok [] = true)
    (C : List (List α)) : ok (bestAmong ok C) = true := by
  induction C with
  | nil => exact h0
  | cons a t ih =>
    simp only [bestAmong]
    split
    next h => exact h.1
    next => exact ih

theorem bestAmong_member_or_empty {α : Type} (ok : List α → Bool)
    (C : List (List α)) : bestAmong ok C ∈ C ∨ bestAmong ok C = [] := by
  induction C with
  | nil => exact Or.inr rfl
  | cons a t ih =>
    simp only [bestAmong]
    split
    next => exact Or.inl (by simp)
    next =>
      rcases ih with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

theorem bestAmong_upper {α : Type} {ok : List α → Bool} {C : List (List α)}
    {a : List α} (hm : a ∈ C) (ha : ok a = true) :
    a.length ≤ (bestAmong ok C).length := by
  induction C with
  | nil => simp at hm
  | cons b t ih =>
    rcases List.mem_cons.mp hm with e | ht
    · subst b
      simp only [bestAmong]
      split
      next => exact Nat.le_refl _
      next h => exact Nat.le_of_not_gt (fun hlt => h ⟨ha, hlt⟩)
    · have ht' := ih ht
      simp only [bestAmong]
      split
      next h => exact Nat.le_trans ht' (Nat.le_of_lt h.2)
      next => exact ht'

def hostWinner (B : List GridPoint) : List GridPoint :=
  bestAmong (fun X => decide (IsAdmissible X)) (selections B)

def hostMaximum (B : List GridPoint) : Nat := (hostWinner B).length

theorem hostWinner_spec (B : List GridPoint) :
    (hostWinner B).Sublist B ∧ IsAdmissible (hostWinner B) ∧
    (hostWinner B).length = hostMaximum B := by
  constructor
  · rcases bestAmong_member_or_empty (fun X => decide (IsAdmissible X)) (selections B) with h | h
    · exact mem_selections_iff.mp h
    · change hostWinner B = [] at h
      rw [h]
      exact List.nil_sublist _
  · constructor
    · have h := bestAmong_good (fun X => decide (IsAdmissible X))
          (by simpa using empty_admissible) (selections B)
      simpa [hostWinner] using h
    · rfl

theorem le_hostMaximum {X B : List GridPoint} (h : X.Sublist B)
    (ha : IsAdmissible X) : X.length ≤ hostMaximum B := by
  apply bestAmong_upper (ok := fun Y => decide (IsAdmissible Y))
  · exact mem_selections_iff.mpr h
  · simpa using ha

theorem hostMaximum_mono {A B : List GridPoint} (h : A.Sublist B) :
    hostMaximum A ≤ hostMaximum B := by
  obtain ⟨hA, ha, _⟩ := hostWinner_spec A
  exact le_hostMaximum (List.Sublist.trans hA h) ha

theorem hostMaximum_le_length (B : List GridPoint) :
    hostMaximum B ≤ B.length := (hostWinner_spec B).1.length_le

def rectF (n m : Nat) : Nat := hostMaximum (rectanglePoints n m)
def F (n : Nat) : Nat := rectF n n

/-- One last occurrence per integer coordinate, preserving the order of those occurrences. -/
def distinctCoordinates : List Int → List Int
  | [] => []
  | a :: t => if a ∈ t then distinctCoordinates t else a :: distinctCoordinates t

theorem mem_distinctCoordinates {z : Int} (ys : List Int) :
    z ∈ distinctCoordinates ys ↔ z ∈ ys := by
  induction ys with
  | nil => simp [distinctCoordinates]
  | cons a t ih =>
    by_cases h : a ∈ t
    · simp only [distinctCoordinates, h, if_true, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hz)
        · exact h
        · exact hz
    · simp [distinctCoordinates, h, ih]

theorem distinctCoordinates_nodup (ys : List Int) : (distinctCoordinates ys).Nodup := by
  induction ys with
  | nil => simp [distinctCoordinates]
  | cons a t ih =>
    by_cases h : a ∈ t <;> simp [distinctCoordinates, h, ih, List.nodup_cons, mem_distinctCoordinates]

def occupiedRows (X : List GridPoint) : Nat := (distinctCoordinates (X.map GridPoint.y)).length

/-- Square extremum with at least t unoccupied rows (zero if t > n). -/
def E (n t : Nat) : Nat :=
  (bestAmong (fun X => decide (IsAdmissible X ∧ occupiedRows X + t ≤ n))
    (selections (squarePoints n))).length

theorem le_E_of_rows {n t : Nat} {X : List GridPoint}
    (hm : X.Sublist (squarePoints n)) (ha : IsAdmissible X)
    (hr : occupiedRows X + t ≤ n) : X.length ≤ E n t := by
  apply bestAmong_upper (ok := fun Y => decide (IsAdmissible Y ∧ occupiedRows Y + t ≤ n))
  · exact mem_selections_iff.mpr hm
  · simpa using And.intro ha hr

/-- Compute the minimum with a specified initial upper bound. -/
def leastAmong {α : Type} (ok : α → Bool) (value : α → Nat) (top : Nat) : List α → Nat
  | [] => top
  | a :: t =>
    if ok a = true then min (value a) (leastAmong ok value top t)
    else leastAmong ok value top t

theorem leastAmong_le {α : Type} {ok : α → Bool} {value : α → Nat} {top : Nat}
    {C : List α} {a : α} (hm : a ∈ C) (ha : ok a = true) :
    leastAmong ok value top C ≤ value a := by
  induction C with
  | nil => simp at hm
  | cons b t ih =>
    rcases List.mem_cons.mp hm with e | ht
    · subst b
      simp only [leastAmong, ha, if_true]
      exact Nat.min_le_left _ _
    · simp only [leastAmong]
      split
      next => exact Nat.le_trans (Nat.min_le_right _ _) (ih ht)
      next => exact ih ht

theorem le_leastAmong {α : Type} {ok : α → Bool} {value : α → Nat} {top k : Nat}
    {C : List α} (htop : k ≤ top) (h : ∀ a ∈ C, ok a = true → k ≤ value a) :
    k ≤ leastAmong ok value top C := by
  induction C with
  | nil => exact htop
  | cons a t ih =>
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [leastAmong]
    split
    next hyes =>
      have hcur := h a (by simp) hyes
      omega
    next => exact htail

/-- Worst extremum after s forbidden sites are chosen. Only 0 ≤ s ≤ n² is
used by the paper; the definition returns zero for s > n². -/
def G (n s : Nat) : Nat :=
  if s ≤ n*n then
    leastAmong (fun B => decide (B.length + s = n*n)) hostMaximum (n*n)
      (selections (squarePoints n))
  else 0

theorem G_le_of_host {n s : Nat} {B : List GridPoint}
    (hm : B.Sublist (squarePoints n)) (hs : B.length + s = n*n) :
    G n s ≤ hostMaximum B := by
  have hle : s ≤ n*n := by omega
  unfold G
  rw [if_pos hle]
  apply leastAmong_le (mem_selections_iff.mpr hm)
  simpa using hs

theorem le_G_of_hosts {n s k : Nat} (hs : s ≤ n*n) (hk : k ≤ n*n)
    (h : ∀ B, B.Sublist (squarePoints n) → B.length + s = n*n → k ≤ hostMaximum B) :
    k ≤ G n s := by
  unfold G
  rw [if_pos hs]
  apply le_leastAmong hk
  intro B hm hb
  exact h B (mem_selections_iff.mp hm) (by simpa using hb)

theorem mem_gridRowsFrom_iff {n y m : Nat} {p : GridPoint} :
    p ∈ gridRowsFrom n y m ↔
    0 ≤ p.x ∧ p.x < (n : Int) ∧ (y : Int) ≤ p.y ∧ p.y < ((y + m : Nat) : Int) := by
  cases p with
  | mk px py =>
    change _ ↔ 0 ≤ px ∧ px < (n : Int) ∧ (y : Int) ≤ py ∧ py < ((y+m : Nat) : Int)
    induction m generalizing y with
    | zero => simp [gridRowsFrom]
    | succ m ih =>
      simp only [gridRowsFrom, List.mem_append, List.mem_map]
      rw [ih]
      constructor
      · rintro (⟨x, hx, e⟩ | h)
        · obtain ⟨h₁, h₂⟩ := GridPoint.mk.inj e
          have hx' := List.mem_range.mp hx
          omega
        · omega
      · intro h
        by_cases he : py = (y : Int)
        · left
          refine ⟨px.toNat, List.mem_range.mpr (by omega), ?_⟩
          congr 1 <;> omega
        · right
          omega

theorem mem_rectanglePoints_iff {n m : Nat} {p : GridPoint} :
    p ∈ rectanglePoints n m ↔
    0 ≤ p.x ∧ p.x < (n : Int) ∧ 0 ≤ p.y ∧ p.y < (m : Int) := by
  simpa [rectanglePoints] using (mem_gridRowsFrom_iff (n := n) (m := m) (y := 0) (p := p))

theorem length_gridRowsFrom (n y m : Nat) :
    (gridRowsFrom n y m).length = m * n := by
  induction m generalizing y with
  | zero => simp [gridRowsFrom]
  | succ m ih => simp [gridRowsFrom, ih, Nat.succ_mul, Nat.add_comm]

theorem length_rectanglePoints (n m : Nat) :
    (rectanglePoints n m).length = m * n := length_gridRowsFrom n 0 m

theorem E_spec {n t : Nat} (ht : t ≤ n) :
    ∃ X, X.Sublist (squarePoints n) ∧ IsAdmissible X ∧
      occupiedRows X + t ≤ n ∧ X.length = E n t := by
  let ok := fun X => decide (IsAdmissible X ∧ occupiedRows X + t ≤ n)
  let X := bestAmong ok (selections (squarePoints n))
  have hx₀ : ok [] = true := by simpa [ok, occupiedRows, distinctCoordinates, empty_admissible] using ht
  have hx : ok X = true := bestAmong_good _ hx₀ _
  have hx' : IsAdmissible X ∧ occupiedRows X + t ≤ n := by simpa [ok] using hx
  refine ⟨X, ?_, hx'.1, hx'.2, rfl⟩
  rcases bestAmong_member_or_empty ok (selections (squarePoints n)) with h | h
  · exact mem_selections_iff.mp h
  · change X = [] at h
    rw [h]
    exact List.nil_sublist _

theorem E_le_F (n t : Nat) : E n t ≤ F n := by
  by_cases ht : t ≤ n
  · obtain ⟨X, hm, ha, _, he⟩ := E_spec ht
    rw [← he]
    exact le_hostMaximum hm ha
  · let ok := fun X => decide (IsAdmissible X ∧ occupiedRows X + t ≤ n)
    have hz : ∀ C : List (List GridPoint), bestAmong ok C = [] := by
      intro C
      induction C with
      | nil => rfl
      | cons a l ih =>
        have hn : ok a = false := by simp [ok]; omega
        simp [bestAmong, hn, ih]
    change (bestAmong ok (selections (squarePoints n))).length ≤ _
    rw [hz]
    exact Nat.zero_le _

private theorem leastAmong_attains_or_top {α : Type} (ok : α → Bool) (value : α → Nat)
    (top : Nat) (C : List α) :
    (∃ a ∈ C, ok a = true ∧ value a = leastAmong ok value top C) ∨
    leastAmong ok value top C = top := by
  induction C with
  | nil => exact Or.inr rfl
  | cons a t ih =>
    by_cases ha : ok a = true
    · simp only [leastAmong, ha, if_true]
      by_cases hle : value a ≤ leastAmong ok value top t
      · exact Or.inl ⟨a, by simp, ha, (Nat.min_eq_left hle).symm⟩
      · rw [Nat.min_eq_right (by omega : leastAmong ok value top t ≤ value a)]
        rcases ih with ⟨b, hb, hbg, he⟩ | he
        · exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, hbg, he⟩
        · exact Or.inr he
    · simp only [leastAmong, ha]
      rcases ih with ⟨b, hb, hbg, he⟩ | he
      · exact Or.inl ⟨b, List.mem_cons_of_mem _ hb, hbg, he⟩
      · exact Or.inr he

theorem G_spec {n s : Nat} (hs : s ≤ n*n) :
    ∃ B, B.Sublist (squarePoints n) ∧ B.length + s = n*n ∧ hostMaximum B = G n s := by
  let ok := fun B : List GridPoint => decide (B.length + s = n*n)
  have hG : G n s = leastAmong ok hostMaximum (n*n) (selections (squarePoints n)) := by
    simp [G, hs, ok]
  rcases leastAmong_attains_or_top ok hostMaximum (n*n) (selections (squarePoints n)) with
    ⟨B, hm, hb, he⟩ | h
  · exact ⟨B, mem_selections_iff.mp hm, by simpa [ok] using hb, he.trans hG.symm⟩
  · let B := (squarePoints n).take (n*n-s)
    have hm : B.Sublist (squarePoints n) := List.take_sublist _ _
    have hg : (squarePoints n).length = n*n := length_rectanglePoints n n
    have hb : B.length+s = n*n := by
      simp only [B, List.length_take, hg]
      omega
    have hlow := G_le_of_host hm hb
    have hupp := hostMaximum_le_length B
    have he := hG.trans h
    exact ⟨B, hm, hb, by omega⟩

theorem G_antitone {n s t : Nat} (hst : s ≤ t) (ht : t ≤ n*n) : G n t ≤ G n s := by
  obtain ⟨B, hm, hb, he⟩ := G_spec (Nat.le_trans hst ht)
  let B' := B.take (n*n-t)
  have hsub : B'.Sublist B := List.take_sublist _ _
  have hb' : B'.length + t = n*n := by
    simp only [B', List.length_take]
    omega
  calc
    G n t ≤ hostMaximum B' := G_le_of_host (hsub.trans hm) hb'
    _ ≤ hostMaximum B := hostMaximum_mono hsub
    _ = G n s := he

theorem G_zero (n : Nat) : G n 0 = F n := by
  obtain ⟨B, hm, hb, he⟩ := G_spec (n := n) (s := 0) (Nat.zero_le _)
  have hg : (squarePoints n).length = n*n := length_rectanglePoints n n
  have hh := hm.eq_of_length (by omega)
  rw [← he, hh]
  rfl

theorem rectF_le_cells (n m : Nat) : rectF n m ≤ m*n := by
  calc
    rectF n m ≤ (rectanglePoints n m).length := hostMaximum_le_length _
    _ = m*n := length_rectanglePoints n m

theorem F_zero : F 0 = 0 := by decide
theorem F_one : F 1 = 1 := by decide
set_option maxRecDepth 8192 in
theorem F_two : F 2 = 3 := by decide


/-! ### Representing an arbitrary finite set of sites in canonical grid order -/

theorem gridRows_nodup (n y m : Nat) : (gridRowsFrom n y m).Nodup := by
  induction m generalizing y with
  | zero => exact List.nodup_nil
  | succ m ih =>
    apply List.nodup_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,ih _,?_⟩
    · refine (List.nodup_range (n := n)).imp ?_
      intro a b hab he
      exact hab (by have hx := GridPoint.mk.inj he; omega)
    · intro p hp q hq h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      subst q
      have between := (mem_gridRowsFrom_iff.mp hq).2.2.1
      simp only at between
      omega

/-- Filtering lists a geometric host in row-major order, once per point. -/
def hostOf (n m : Nat) (allowed : GridPoint → Bool) : List GridPoint :=
  (rectanglePoints n m).filter allowed

theorem hostOf_spec (n m : Nat) (allowed : GridPoint → Bool) :
    (hostOf n m allowed).Sublist (rectanglePoints n m) ∧ (hostOf n m allowed).Nodup ∧
    ∀ p, p ∈ hostOf n m allowed ↔
      (0 ≤ p.x ∧ p.x < (n : Int) ∧ 0 ≤ p.y ∧ p.y < (m : Int)) ∧ allowed p = true := by
  have sub : (hostOf n m allowed).Sublist (rectanglePoints n m) := List.filter_sublist
  refine ⟨sub,(gridRows_nodup n 0 m).sublist sub,?_⟩
  intro p
  simp only [hostOf,List.mem_filter,mem_rectanglePoints_iff]


/-! ## Exact row counts, Thiele's inequality, and prescribed empty rows

A row contains zero to three distinctly ordered abscissae. A list of rows
represents a grid configuration in consecutive rows, beginning at any height.
The row-sum budget below is derived from the geometric predicate using
`horizontal_forbidden`. -/

inductive SmallRow (n : Nat) where
  | empty
  | one (a : Fin n)
  | two (a b : Fin n) (hab : a.val < b.val)
  | three (a b c : Fin n) (hab : a.val < b.val) (hbc : b.val < c.val)

namespace SmallRow

def columns {n : Nat} : SmallRow n → List Nat
  | .empty => []
  | .one a => [a.val]
  | .two a b _ => [a.val, b.val]
  | .three a b c _ _ => [a.val, b.val, c.val]

def sums {n : Nat} : SmallRow n → List Nat
  | .empty => []
  | .one _ => []
  | .two a b _ => [a.val + b.val]
  | .three a b c _ _ => [a.val + b.val, a.val + c.val, b.val + c.val]

private theorem sum_pair {n s : Nat} (r : SmallRow n) (hs : s ∈ r.sums) :
    ∃ a b : Nat, a < b ∧ a ∈ r.columns ∧ b ∈ r.columns ∧ a + b = s := by
  cases r with
  | empty => simp [sums] at hs
  | one a => simp [sums] at hs
  | two a b hab =>
    have he : s = a.val + b.val := by simpa [sums] using hs
    exact ⟨a.val, b.val, hab, by simp [columns], by simp [columns], he.symm⟩
  | three a b c hab hbc =>
    have he : s = a.val+b.val ∨ s = a.val+c.val ∨ s = b.val+c.val := by
      simpa [sums] using hs
    rcases he with h | h | h
    · exact ⟨a.val,b.val,hab,by simp [columns],by simp [columns],h.symm⟩
    · exact ⟨a.val,c.val,Nat.lt_trans hab hbc,by simp [columns],by simp [columns],h.symm⟩
    · exact ⟨b.val,c.val,hbc,by simp [columns],by simp [columns],h.symm⟩

private theorem column_lt {n a : Nat} (r : SmallRow n) (hm : a ∈ r.columns) : a < n := by
  cases r with
  | empty => simp [columns] at hm
  | one x =>
    have e : a = x.val := by simpa [columns] using hm
    simp [e]
  | two x y _ =>
    have e : a = x.val ∨ a = y.val := by simpa [columns] using hm
    rcases e with e | e
    · simp [e]
    · simp [e]
  | three x y z _ _ =>
    have e : a = x.val ∨ a = y.val ∨ a = z.val := by simpa [columns] using hm
    rcases e with e | e | e
    · simp [e]
    · simp [e]
    · simp [e]

private theorem internal_nodup {n : Nat} (r : SmallRow n) : r.sums.Nodup := by
  cases r with
  | empty => simp [sums]
  | one a => simp [sums]
  | two a b hab => simp [sums]
  | three a b c hab hbc => simp [sums, List.nodup_cons] <;> omega

end SmallRow

def rowPointsCount {n : Nat} (rows : List (SmallRow n)) : Nat :=
  (rows.map (fun r => r.columns.length)).sum

def rowChordSums {n : Nat} (rows : List (SmallRow n)) : List Nat :=
  rows.flatMap SmallRow.sums

def rowsOfSize {n : Nat} (j : Nat) (rows : List (SmallRow n)) : Nat :=
  (rows.filter (fun r => r.columns.length == j)).length

/-- All listed row entries are points of the given configuration. -/
def RowsContained {n : Nat} (P : GridPoint → Prop) (y : Nat) : List (SmallRow n) → Prop
  | [] => True
  | r :: rs => (∀ a ∈ r.columns, P ⟨(a : Int), (y : Int)⟩) ∧ RowsContained P (y+1) rs

private theorem row_chord_witness {n : Nat} (P : GridPoint → Prop) (y : Nat)
    (rs : List (SmallRow n)) (covered : RowsContained P y rs) {s : Nat}
    (hs : s ∈ rowChordSums rs) :
    ∃ z a b : Nat, y ≤ z ∧ a < b ∧ P ⟨(a : Int),(z : Int)⟩ ∧
      P ⟨(b : Int),(z : Int)⟩ ∧ a+b = s := by
  induction rs generalizing y with
  | nil => simp [rowChordSums] at hs
  | cons r rs ih =>
    change (∀ a ∈ r.columns, _) ∧ _ at covered
    have hm : s ∈ r.sums ∨ s ∈ rowChordSums rs := by simpa [rowChordSums] using hs
    rcases hm with hm | hm
    · obtain ⟨a,b,hab,ha,hb,he⟩ := SmallRow.sum_pair r hm
      exact ⟨y,a,b,Nat.le_refl _,hab,covered.1 _ ha,covered.1 _ hb,he⟩
    · obtain ⟨z,a,b,hz,hab,ha,hb,he⟩ := ih (y+1) covered.2 hm
      exact ⟨z,a,b,by omega,hab,ha,hb,he⟩

private theorem row_append_nodup (xs ys : List Nat) (hx : xs.Nodup) (hy : ys.Nodup)
    (hd : ∀ a ∈ xs, a ∉ ys) : (xs++ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    have hn := List.nodup_cons.mp hx
    apply List.nodup_cons.mpr
    constructor
    · intro h
      rcases List.mem_append.mp h with hh | hh
      · exact hn.1 hh
      · exact hd a (by simp) hh
    · exact ih hn.2 (fun b hb => hd b (by simp [hb]))

/-- No two horizontal chords in the displayed rows have equal sums. -/
theorem rowChordSums_nodup {n : Nat} (P : GridPoint → Prop)
    (hP : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (y : Nat) (rs : List (SmallRow n)) (covered : RowsContained P y rs) :
    (rowChordSums rs).Nodup := by
  induction rs generalizing y with
  | nil => simp [rowChordSums]
  | cons r rs ih =>
    change (∀ a ∈ r.columns, _) ∧ _ at covered
    change (r.sums ++ rowChordSums rs).Nodup
    apply row_append_nodup _ _ (SmallRow.internal_nodup _) (ih (y+1) covered.2)
    intro t ht hh
    obtain ⟨a,b,hab,ha,hb,e⟩ := SmallRow.sum_pair r ht
    obtain ⟨z,c,d,hz,hcd,hc,hd,e'⟩ := row_chord_witness P (y+1) rs covered.2 hh
    exact hP _ _ _ _ (covered.1 _ ha) (covered.1 _ hb) hc hd
      (horizontal_forbidden (by omega) (by omega) (by omega) (by omega))

private def rowRemove {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | b :: ys => if a = b then ys else b :: rowRemove a ys

private theorem row_remove_other {α : Type} [DecidableEq α] {a b : α} (hab : b ≠ a) (ys : List α)
    (hb : b ∈ ys) : b ∈ rowRemove a ys := by
  induction ys with
  | nil => simp at hb
  | cons c ys ih =>
    by_cases e : a = c
    · subst c
      simpa [rowRemove,hab] using hb
    · simp only [rowRemove,e,if_false,List.mem_cons]
      rcases List.mem_cons.mp hb with h | h
      · exact Or.inl h
      · exact Or.inr (ih h)

private theorem row_remove_length {α : Type} [DecidableEq α] (a : α) (ys : List α) (ha : a ∈ ys) :
    (rowRemove a ys).length + 1 = ys.length := by
  induction ys with
  | nil => simp at ha
  | cons c ys ih =>
    by_cases e : a = c
    · simp [rowRemove,e]
    · have ha' : a ∈ ys := by simpa [e] using ha
      have h := ih ha'
      simp [rowRemove,e]
      omega

private theorem row_capacity {α : Type} [DecidableEq α] (xs ys : List α) (hn : xs.Nodup)
    (hc : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hx := List.nodup_cons.mp hn
    have ha : a ∈ ys := hc a (by simp)
    have hl := row_remove_length a ys ha
    have bound := ih (rowRemove a ys) hx.2 (by
      intro b hb
      apply row_remove_other _ ys (hc b (by simp [hb]))
      intro hh
      exact hx.1 (hh ▸ hb))
    simp only [List.length_cons]
    omega

private def rowLabels : Nat → List Nat
  | 0 => []
  | k+1 => (k+1) :: rowLabels k

private theorem row_labels_length (k : Nat) : (rowLabels k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rowLabels,ih]

private theorem row_mem_labels {s k : Nat} (hpos : 0<s) (hle : s≤k) : s ∈ rowLabels k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : s = k+1
    · simp [rowLabels,he]
    · exact List.mem_cons.mpr (Or.inr (ih (by omega)))

/-- The horizontal chords occupy at most the 2n−3 labels 1,...,2n−3. -/
theorem horizontal_chord_budget {n : Nat} (P : GridPoint → Prop)
    (hP : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (y : Nat) (rs : List (SmallRow n)) (covered : RowsContained P y rs) :
    (rowChordSums rs).length ≤ 2*n-3 := by
  rw [← row_labels_length (2*n-3)]
  apply row_capacity _ _ (rowChordSums_nodup P hP y rs covered)
  intro s hs
  obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨a,b,hab,ha,hb,he⟩ := SmallRow.sum_pair r hm
  have hbn := SmallRow.column_lt r hb
  apply row_mem_labels <;> omega

private theorem horizontal_row_identity {n : Nat} (rs : List (SmallRow n)) :
    2*rowPointsCount rs+3*rowsOfSize 0 rs+rowsOfSize 1 rs =
      3*rs.length+(rowChordSums rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [rowPointsCount, rowsOfSize, rowChordSums, SmallRow.columns,
      SmallRow.sums] at * <;> omega

/-- The exact row-deficit identity in an n by m rectangle. Written additively
to avoid integer conversions or truncated subtraction in the conclusion. -/
theorem exact_row_deficit {n : Nat} (hn : 2≤n) (P : GridPoint → Prop)
    (hP : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (y : Nat) (rs : List (SmallRow n)) (covered : RowsContained P y rs) :
    2*rowPointsCount rs+3*rowsOfSize 0 rs+rowsOfSize 1 rs+
       (2*n-3-(rowChordSums rs).length)+3 = 2*n+3*rs.length := by
  have h := horizontal_chord_budget P hP y rs covered
  have e := horizontal_row_identity rs
  omega

theorem thiele_for_rows {n : Nat} (hn : 2≤n) (P : GridPoint → Prop)
    (hP : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (rs : List (SmallRow n)) (hsq : rs.length = n) (covered : RowsContained P 0 rs) :
    2*rowPointsCount rs + 3 ≤ 5*n := by
  have he := exact_row_deficit hn P hP 0 rs covered
  omega

theorem empty_rows_upper {n t : Nat} (hn : 2≤n) (P : GridPoint → Prop)
    (hP : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (rs : List (SmallRow n)) (hsq : rs.length = n) (covered : RowsContained P 0 rs)
    (hemp : t ≤ rowsOfSize 0 rs) :
    2*rowPointsCount rs + 3*t + 3 ≤ 5*n := by
  have he := exact_row_deficit hn P hP 0 rs covered
  omega

private theorem three_per_row {n : Nat} (rs : List (SmallRow n)) :
    rowPointsCount rs ≤ 3*rs.length := by
  induction rs with
  | nil => simp [rowPointsCount]
  | cons r rs ih =>
    cases r <;> simp [rowPointsCount, SmallRow.columns] at * <;> omega

/-- The finite upper bound in the rectangle theorem, including its floor. -/
theorem rectangle_for_rows {n : Nat} (hn : 2≤n) (P : GridPoint → Prop)
    (hP : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (rs : List (SmallRow n)) (covered : RowsContained P 0 rs) :
    rowPointsCount rs ≤ min (3*rs.length) ((2*n+3*rs.length-3)/2) := by
  have he := exact_row_deficit hn P hP 0 rs covered
  have hcap := three_per_row rs
  omega


/-! ### Recovering small rows from the geometric prohibition -/

private theorem next_lt_in_row {a b : Nat} {ts : List Nat}
    (hs : (a :: b :: ts).Pairwise (· < ·)) : a < b :=
  (List.pairwise_cons.mp hs).1 b (by simp)

theorem smallRow_of_columns {n y : Nat} (xs : List Nat) (hs : xs.Sublist (List.range n))
    (P : GridPoint → Prop) (covered : ∀ a ∈ xs, P ⟨(a:Int),(y:Int)⟩)
    (legal : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s) :
    ∃ r : SmallRow n, r.columns = xs := by
  have bound : ∀ a ∈ xs, a < n := fun _ h => List.mem_range.mp (hs.subset h)
  have ordered : xs.Pairwise (· < ·) := List.pairwise_lt_range.sublist hs
  cases xs with
  | nil => exact ⟨.empty, rfl⟩
  | cons a xs =>
    cases xs with
    | nil => exact ⟨.one ⟨a, bound a (by simp)⟩, rfl⟩
    | cons b xs =>
      cases xs with
      | nil =>
        exact ⟨.two ⟨a, bound a (by simp)⟩ ⟨b, bound b (by simp)⟩
          (next_lt_in_row ordered), rfl⟩
      | cons c xs =>
        cases xs with
        | nil =>
          exact ⟨.three ⟨a, bound a (by simp)⟩ ⟨b, bound b (by simp)⟩
            ⟨c, bound c (by simp)⟩ (next_lt_in_row ordered)
            (next_lt_in_row (List.pairwise_cons.mp ordered).2), rfl⟩
        | cons d rest =>
          have hab : a < b := next_lt_in_row ordered
          have tail₁ := (List.pairwise_cons.mp ordered).2
          have hbc : b < c := next_lt_in_row tail₁
          have hcd : c < d := next_lt_in_row (List.pairwise_cons.mp tail₁).2
          apply False.elim
          apply legal _ _ _ _ (covered a (by simp)) (covered b (by simp))
            (covered c (by simp)) (covered d (by simp))
          apply (forbidden_iff_geometry _ _ _ _).2
          refine ⟨?_, Or.inl (horizontal_collinear _ _ _ _ _)⟩
          simp [FourDistinct, GridPoint.mk.injEq] <;> omega


/-! ## Passing from a genuine grid subset to its row representation -/

private theorem splitSelection {α : Type} {X : List α} (A B : List α)
    (h : X.Sublist (A ++ B)) :
    ∃ U V : List α, U.Sublist A ∧ V.Sublist B ∧ X = U ++ V := by
  induction A generalizing X with
  | nil => exact ⟨[], X, .slnil, h, rfl⟩
  | cons a A ih =>
    change X.Sublist (a :: (A ++ B)) at h
    cases h with
    | cons _ h =>
      obtain ⟨U,V,hU,hV,e⟩ := ih h
      exact ⟨U,V,.cons a hU,hV,e⟩
    | cons₂ _ h =>
      obtain ⟨U,V,hU,hV,e⟩ := ih h
      exact ⟨a :: U,V,.cons₂ a hU,hV,by rw [e]; rfl⟩

private theorem pullMappedSelection {α β : Type} (f : α → β) (A : List α)
    {X : List β} (h : X.Sublist (A.map f)) :
    ∃ V : List α, V.Sublist A ∧ X = V.map f := by
  induction A generalizing X with
  | nil => cases h; exact ⟨[], .slnil, rfl⟩
  | cons a A ih =>
    change X.Sublist (f a :: A.map f) at h
    cases h with
    | cons _ h =>
      obtain ⟨U,hU,e⟩ := ih h
      exact ⟨U,.cons a hU,e⟩
    | cons₂ _ h =>
      obtain ⟨U,hU,e⟩ := ih h
      exact ⟨a::U,.cons₂ a hU,by rw [e]; rfl⟩

theorem rows_of_grid_selection {n : Nat} (P : GridPoint → Prop)
    (legal : ∀ p q r s, P p → P q → P r → P s → ¬ Forbidden p q r s)
    (m y : Nat) (X : List GridPoint) (hX : X.Sublist (gridRowsFrom n y m))
    (inside : ∀ p ∈ X, P p) :
    ∃ rs : List (SmallRow n), rs.length = m ∧ RowsContained P y rs ∧
      rowPointsCount rs = X.length := by
  induction m generalizing y X with
  | zero =>
    change X.Sublist [] at hX
    cases hX
    exact ⟨[], rfl, True.intro, rfl⟩
  | succ m ih =>
    let point := fun (x : Nat) => (⟨(x : Int), (y : Int)⟩ : GridPoint)
    change X.Sublist ((List.range n).map point ++ gridRowsFrom n (y+1) m) at hX
    obtain ⟨U,V,hU,hV,eX⟩ := splitSelection _ _ hX
    obtain ⟨xs,hxs,eU⟩ := pullMappedSelection point (List.range n) hU
    have hc : ∀ a ∈ xs, P (point a) := by
      intro a ha
      apply inside
      rw [eX, eU]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    obtain ⟨r,er⟩ := smallRow_of_columns (y := y) xs hxs P hc legal
    obtain ⟨rs,elen,hcover,ecount⟩ := ih (y+1) V hV (fun p hp =>
      inside p (eX ▸ List.mem_append_right U hp))
    refine ⟨r::rs, by simp [elen], ⟨?_, hcover⟩, ?_⟩
    · intro a ha
      exact hc a (er ▸ ha)
    · change r.columns.length + rowPointsCount rs = X.length
      simp [eX,eU,er,ecount]

/-- Thiele's upper bound for an arbitrary admissible subsequence of a rectangle. -/
theorem rectangle_selection_upper {n m : Nat} (hn : 2 ≤ n)
    {X : List GridPoint} (grid : X.Sublist (rectanglePoints n m)) (ok : IsAdmissible X) :
    X.length ≤ min (3*m) ((2*n+3*m-3)/2) := by
  let P := fun p : GridPoint => p ∈ X
  have legal : ∀ p q r s, P p → P q → P r → P s → ¬ Forbidden p q r s :=
    fun p q r s hp hq hr hs => ok.2 p hp q hq r hr s hs
  obtain ⟨rs,el,ec,en⟩ := rows_of_grid_selection P legal m 0 X grid (fun _ h => h)
  have upper := rectangle_for_rows hn P legal rs ec
  simpa [el,en] using upper

theorem rectF_upper {n m : Nat} (hn : 2 ≤ n) :
    rectF n m ≤ min (3*m) ((2*n+3*m-3)/2) := by
  obtain ⟨hg,ha,he⟩ := hostWinner_spec (rectanglePoints n m)
  exact rectangle_selection_upper hn hg ha

theorem thiele_upper {n : Nat} (hn : 2 ≤ n) :
    2 * F n + 3 ≤ 5 * n := by
  have h := rectF_upper (m := n) hn
  change F n ≤ min _ _ at h
  omega


/-! The row representation witnesses each nonempty row in the original
grid. This identifies the empty-row hypothesis used by the exact upper bound. -/

private def nonemptyRowIndices {n : Nat} (y : Nat) : List (SmallRow n) → List Nat
  | [] => []
  | r :: rs => if r.columns = [] then nonemptyRowIndices (y+1) rs
      else y :: nonemptyRowIndices (y+1) rs

private theorem index_ge_start {n y j : Nat} (rs : List (SmallRow n)) :
    j ∈ nonemptyRowIndices y rs → y ≤ j := by
  induction rs generalizing y with
  | nil => simp [nonemptyRowIndices]
  | cons r rs ih =>
    by_cases h : r.columns = []
    · simp only [nonemptyRowIndices, h, if_true]
      intro hm
      have h' := ih (y := y+1) hm
      omega
    · simp only [nonemptyRowIndices, h, if_false, List.mem_cons]
      rintro (rfl | hm)
      · exact Nat.le_refl _
      · have h' := ih (y := y+1) hm
        omega

private theorem rowIndices_nodup {n} (y : Nat) (rs : List (SmallRow n)) :
    (nonemptyRowIndices y rs).Nodup := by
  induction rs generalizing y with
  | nil => simp [nonemptyRowIndices]
  | cons r rs ih =>
    by_cases h : r.columns = []
    · simpa [nonemptyRowIndices,h] using ih (y+1)
    · simp only [nonemptyRowIndices,h,if_false,List.nodup_cons]
      refine ⟨?_, ih _⟩
      intro hm
      have q := index_ge_start rs hm
      omega

private theorem rowIndices_and_empty {n} (y : Nat) (rs : List (SmallRow n)) :
    (nonemptyRowIndices y rs).length + rowsOfSize 0 rs = rs.length := by
  induction rs generalizing y with
  | nil => rfl
  | cons r rs ih =>
    have q := ih (y+1)
    by_cases h : r.columns = []
    · simp [nonemptyRowIndices, rowsOfSize, h] at q ⊢
      omega
    · have hlen : r.columns.length ≠ 0 := fun hz => h (List.eq_nil_of_length_eq_zero hz)
      simp [nonemptyRowIndices, rowsOfSize, h, hlen] at q ⊢
      omega

private theorem witness_of_nonemptyRow {n : Nat} (X : List GridPoint)
    (y : Nat) (rs : List (SmallRow n)) (hc : RowsContained (fun p => p ∈ X) y rs)
    {j : Nat} (hm : j ∈ nonemptyRowIndices y rs) : (j : Int) ∈ X.map GridPoint.y := by
  induction rs generalizing y with
  | nil => simp [nonemptyRowIndices] at hm
  | cons r rs ih =>
    by_cases he : r.columns = []
    · exact ih _ hc.2 (by simpa [nonemptyRowIndices,he] using hm)
    · have hmem : j = y ∨ j ∈ nonemptyRowIndices (y+1) rs := by
        simpa [nonemptyRowIndices,he] using hm
      rcases hmem with rfl | htail
      · cases hh : r.columns with
        | nil => exact False.elim (he hh)
        | cons a as =>
          have ha : a ∈ r.columns := by simp [hh]
          exact List.mem_map.mpr ⟨_, hc.1 _ ha, rfl⟩
      · exact ih _ hc.2 htail

theorem E_upper {n t : Nat} (hn : 2 ≤ n) (ht : t ≤ n) :
    2 * E n t + 3*t + 3 ≤ 5*n := by
  obtain ⟨X, hX, ha, hrows, hlen⟩ := E_spec ht
  let P : GridPoint → Prop := (· ∈ X)
  have legal : ∀ p q r s, P p → P q → P r → P s → ¬ Forbidden p q r s :=
    fun p q r s hp hq hr hs => ha.2 p hp q hq r hr s hs
  obtain ⟨rs, hnr, hc, hsize⟩ := rows_of_grid_selection P legal n 0 X hX (fun _ h => h)
  let ys := (distinctCoordinates (X.map GridPoint.y)).map Int.toNat
  have cap : (nonemptyRowIndices 0 rs).length ≤ ys.length := by
    apply row_capacity _ _ (rowIndices_nodup _ _)
    intro j hj
    apply List.mem_map.mpr
    exact ⟨(j : Int), (mem_distinctCoordinates _).mpr (witness_of_nonemptyRow X _ rs hc hj), by simp⟩
  have eys : ys.length = occupiedRows X := by simp [ys, occupiedRows]
  have hz := rowIndices_and_empty 0 rs
  have bound := empty_rows_upper hn P legal rs hnr hc (show t ≤ rowsOfSize 0 rs by omega)
  omega


/-! ## The upper half of the worst-mask theorem

Fill k whole rows first, truncating the last one at the required number
of allowed sites.  This is a prefix because the grid is row-major. -/

private theorem append_gridRowsFrom (n y a b : Nat) :
    gridRowsFrom n y (a+b) = gridRowsFrom n y a ++ gridRowsFrom n (y+a) b := by
  induction a generalizing y with
  | zero => simp [gridRowsFrom]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [gridRowsFrom, List.append_assoc, ih]
    have e : y + 1 + a = y + (a+1) := by omega
    rw [e]

theorem G_upper_for_rows {n s k : Nat} (hn : 2 ≤ n) (hs : s ≤ n*n) (hk : k ≤ n)
    (hcap : n*n-s ≤ k*n) : G n s ≤ min (3*k) ((2*n+3*k-3)/2) := by
  let q := n*n-s
  let B := (squarePoints n).take q
  have hbig : B.Sublist (squarePoints n) := List.take_sublist _ _
  have hlen : (squarePoints n).length = n*n := length_rectanglePoints n n
  have hb : B.length+s = n*n := by
    simp only [B, q, List.length_take, hlen]
    omega
  have hpart : squarePoints n = rectanglePoints n k ++ gridRowsFrom n k (n-k) := by
    have e := append_gridRowsFrom n 0 k (n-k)
    simpa [squarePoints, rectanglePoints, Nat.add_sub_of_le hk] using e
  have hcap' : q ≤ (rectanglePoints n k).length := by
    rw [length_rectanglePoints]
    exact hcap
  have hsmall : B.Sublist (rectanglePoints n k) := by
    unfold B
    rw [hpart, List.take_append_of_le_length hcap']
    exact List.take_sublist _ _
  calc
    G n s ≤ hostMaximum B := G_le_of_host hbig hb
    _ ≤ rectF n k := hostMaximum_mono hsmall
    _ ≤ min (3*k) ((2*n+3*k-3)/2) := rectF_upper hn

/-- The ceiling q/n for q remaining sites is represented by (q+n−1)/n. -/
theorem G_upper {n s : Nat} (hn : 2 ≤ n) (hs : s ≤ n*n) :
    G n s ≤ min (3*((n*n-s+n-1)/n)) ((2*n+3*((n*n-s+n-1)/n)-3)/2) := by
  let q := n*n - s
  let k := (q+n-1)/n
  have hpos : 0 < n := by omega
  have hq : q ≤ n*n := Nat.sub_le _ _
  have hk : k ≤ n := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hpos).mpr
    rw [Nat.succ_mul]
    omega
  have hcap : q ≤ k*n := by
    have e := Nat.div_add_mod (q+n-1) n
    have hr := Nat.mod_lt (q+n-1) hpos
    change n*k + (q+n-1)%n = q+n-1 at e
    rw [Nat.mul_comm k n]
    omega
  exact G_upper_for_rows hn hs hk hcap

theorem occupiedRows_le_of_rectangle {n m : Nat} {X : List GridPoint}
    (hX : X.Sublist (rectanglePoints n m)) : occupiedRows X ≤ m := by
  let coords := distinctCoordinates (X.map GridPoint.y)
  have inrange {v : Int} (hv : v ∈ coords) : 0 ≤ v ∧ v < (m : Int) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((mem_distinctCoordinates _).mp hv)
    exact (mem_rectanglePoints_iff.mp (hX.subset hp)).2.2
  have hn : (coords.map Int.toNat).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := distinctCoordinates_nodup (X.map GridPoint.y))
    intro a b ha hb hab he
    have h₁ := inrange ha
    have h₂ := inrange hb
    omega
  have bound := row_capacity (coords.map Int.toNat) (List.range m) hn (by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
    have h := inrange hv
    apply List.mem_range.mpr
    omega)
  simpa [occupiedRows, coords] using bound

/-- Every admissible set in the rectangle with its last t rows omitted is
eligible in the square problem with at least t empty rows. -/
theorem rectF_le_E {n t : Nat} (ht : t ≤ n) : rectF n (n-t) ≤ E n t := by
  let B := rectanglePoints n (n-t)
  obtain ⟨hX, ha, _⟩ := hostWinner_spec B
  have hr := occupiedRows_le_of_rectangle hX
  have he : squarePoints n = B ++ gridRowsFrom n (n-t) t := by
    have eqn := append_gridRowsFrom n 0 (n-t) t
    simpa [squarePoints,B,rectanglePoints,Nat.sub_add_cancel ht] using eqn
  have hsub : B.Sublist (squarePoints n) := he ▸ List.sublist_append_left _ _
  change occupiedRows (hostWinner B) ≤ n-t at hr
  exact le_E_of_rows (X := hostWinner B) (hX.trans hsub) ha (by omega)


/-! ## Intersecting pairs and the deletion cost (Section 7)

The following deterministic lemmas apply to arbitrary finite families of
nonempty blocks, including collinear quadruples. The probability estimates
in the manuscript are additional inputs. -/
namespace Deletion

def overlaps {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => false
  | p :: ps, q => decide (p ∈ q) || overlaps ps q

private theorem overlap_of_common {α : Type} [DecidableEq α]
    (a b : List α) {p : α} (hp : p ∈ a) (hq : p ∈ b) : overlaps a b = true := by
  induction a with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with e | h
    · subst x; simp [overlaps,hq]
    · simp [overlaps,ih h]

/-- Number of later blocks intersecting one specified block. -/
def laterOverlaps {α : Type} [DecidableEq α] (a : List α) : List (List α) → Nat
  | [] => 0
  | b :: bs => (if overlaps a b then 1 else 0) + laterOverlaps a bs

/-- Number of unordered intersecting pairs, counted once in their list order. -/
def intersectingPairs {α : Type} [DecidableEq α] : List (List α) → Nat
  | [] => 0
  | a :: xs => laterOverlaps a xs + intersectingPairs xs

def disjointBlocks {α : Type} [DecidableEq α] : List (List α) → List (List α)
  | [] => []
  | a :: xs => if laterOverlaps a xs = 0 then a :: disjointBlocks xs else disjointBlocks xs

private theorem kept_mem {α : Type} [DecidableEq α] (xs : List (List α)) {a : List α}
    (ha : a ∈ disjointBlocks xs) : a ∈ xs := by
  induction xs with
  | nil => simp [disjointBlocks] at ha
  | cons b bs ih =>
    by_cases ht : laterOverlaps b bs = 0
    · have h : a = b ∨ a ∈ disjointBlocks bs := by simpa [disjointBlocks,ht] using ha
      rcases h with he | hm
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr (ih hm))
    · exact List.mem_cons.mpr (Or.inr (ih (by simpa [disjointBlocks,ht] using ha)))

private theorem disjoint_of_zero {α : Type} [DecidableEq α] (a : List α) (xs : List (List α))
    (hn : laterOverlaps a xs = 0) {b : List α} (hb : b ∈ xs) :
    ∀ p ∈ a, p ∉ b := by
  induction xs with
  | nil => simp at hb
  | cons c cs ih =>
    change (if overlaps a c then 1 else 0) + laterOverlaps a cs = 0 at hn
    cases e : overlaps a c with
    | true => simp [e] at hn
    | false =>
      have hz : laterOverlaps a cs = 0 := by simpa [e] using hn
      rcases List.mem_cons.mp hb with he | ht
      · subst b
        intro p hp hpc
        have impossible := overlap_of_common a c hp hpc
        simp [e] at impossible
      · exact ih hz ht

theorem kept_pairwise {α : Type} [DecidableEq α] (xs : List (List α)) :
    (disjointBlocks xs).Pairwise (fun a b => ∀ p ∈ a, p ∉ b) := by
  induction xs with
  | nil => simp [disjointBlocks]
  | cons a tail ih =>
    by_cases ht : laterOverlaps a tail = 0
    · simp only [disjointBlocks,ht,if_true]
      exact List.pairwise_cons.mpr ⟨fun _ hm => disjoint_of_zero a tail ht (kept_mem tail hm), ih⟩
    · simpa [disjointBlocks,ht] using ih

theorem blocks_le_packing_add_overlaps {α : Type} [DecidableEq α] (xs : List (List α)) :
    xs.length ≤ (disjointBlocks xs).length + intersectingPairs xs := by
  induction xs with
  | nil => simp [disjointBlocks,intersectingPairs]
  | cons a tail ih =>
    by_cases h : laterOverlaps a tail = 0
    · simp [disjointBlocks,intersectingPairs,h] <;> omega
    · simp [disjointBlocks,intersectingPairs,h] <;> omega

def HitsAll {α : Type} (blocks : List (List α)) (hits : List α) : Prop :=
  ∀ b ∈ blocks, ∃ p, p ∈ b ∧ p ∈ hits

private theorem disjoint_hitting_bound {α : Type} [DecidableEq α] (xs : List (List α))
    (hits : List α) (hp : xs.Pairwise (fun a b => ∀ p ∈ a, p ∉ b))
    (hh : HitsAll xs hits) : xs.length ≤ hits.length := by
  induction xs generalizing hits with
  | nil => simp
  | cons a tail ih =>
    have hd := List.pairwise_cons.mp hp
    obtain ⟨p,hpa,hph⟩ := hh a (by simp)
    have other : HitsAll tail (rowRemove p hits) := by
      intro b hb
      obtain ⟨x,hxb,hxh⟩ := hh b (List.mem_cons_of_mem _ hb)
      refine ⟨x,hxb,row_remove_other ?_ hits hxh⟩
      intro he
      subst x
      exact hd.1 b hb p hpa hxb
    have hsub := ih (rowRemove p hits) hd.2 other
    have hlen := row_remove_length p hits hph
    simp only [List.length_cons]
    omega

/-- Every hitting list has cardinality at least the number of blocks minus
the number of intersecting pairs (the lower half of the deletion sandwich). -/
theorem hitting_lower {α : Type} [DecidableEq α] (xs : List (List α)) (hits : List α)
    (hh : HitsAll xs hits) : xs.length - intersectingPairs xs ≤ hits.length := by
  have bound := disjoint_hitting_bound (disjointBlocks xs) hits (kept_pairwise xs)
    (fun b hb => hh b (kept_mem xs hb))
  have total := blocks_le_packing_add_overlaps xs
  omega

/-- Taking one representative from each nonempty block gives the upper half. -/
theorem hitting_upper {α : Type} (xs : List (List α)) (hne : ∀ b ∈ xs, b ≠ []) :
    ∃ hits : List α, HitsAll xs hits ∧ hits.length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨[],by simp [HitsAll],by simp⟩
  | cons a tail ih =>
    have hneA := hne a (by simp)
    obtain ⟨hits,hcov,hlen⟩ := ih (fun b hb => hne b (List.mem_cons_of_mem _ hb))
    cases a with
    | nil => exact False.elim (hneA rfl)
    | cons p rest =>
      refine ⟨p :: hits, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with he | hm
        · subst b; exact ⟨p,by simp,by simp⟩
        · obtain ⟨x,hxb,hxh⟩ := hcov b hm
          exact ⟨x,hxb,List.mem_cons_of_mem _ hxh⟩
      · simpa only [List.length_cons, Nat.succ_le_succ_iff] using hlen

end Deletion


/-! ## The deterministic chord-length test (Proposition 8.5) -/
namespace ChordEnergy

private def sq (x : Int) : Int := x * x

def squaredLength {n : Nat} : SmallRow n → Int
  | .empty => 0
  | .one _ => 0
  | .two a b _ => sq ((a.val : Int) - b.val)
  | .three a b c _ _ => sq ((a.val : Int)-b.val) + sq ((a.val : Int)-c.val)
                             + sq ((b.val : Int)-c.val)

def endpoints {n : Nat} : SmallRow n → List Nat
  | .empty => []
  | .one _ => []
  | .two a b _ => [a.val,b.val]
  | .three a b c _ _ => [a.val,b.val,a.val,c.val,b.val,c.val]

private def isum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + isum f xs

def totalSquaredLength {n : Nat} (rs : List (SmallRow n)) : Int := isum squaredLength rs

def columnWeight {n : Nat} (rs : List (SmallRow n)) (j : Nat) : Nat :=
  (rs.flatMap endpoints).count j

private def sumInitial (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumInitial f n + f n

private def siteMoment (n j : Nat) : Int := sq (2*(j:Int) - ((n:Int)-1))
private def labelMoment (n s : Nat) : Int := sq ((s:Int) - ((n:Int)-1))

private theorem isum_append {α : Type} (f : α → Int) (a b : List α) :
    isum f (a++b) = isum f a + isum f b := by
  induction a with
  | nil => simp [isum]
  | cons x xrest ih => simp [isum,ih,Int.add_assoc]

private theorem row_energy {n : Nat} (r : SmallRow n) :
    isum (siteMoment n) (endpoints r) =
    2*squaredLength r + 2*isum (labelMoment n) r.sums := by
  cases r <;> simp [isum,siteMoment,labelMoment,sq,endpoints,squaredLength,SmallRow.sums]
    <;> grind only

/-- Exact chord identity; doubled site coordinates avoid half-integer centers. -/
theorem total_energy_eq {n : Nat} (rs : List (SmallRow n)) :
    isum (siteMoment n) (rs.flatMap endpoints) =
      2*totalSquaredLength rs + 2*isum (labelMoment n) (rowChordSums rs) := by
  induction rs with
  | nil => simp [totalSquaredLength,isum,rowChordSums]
  | cons r rs ih =>
    have h := row_energy r
    simp only [List.flatMap_cons,isum_append,totalSquaredLength,isum,
      rowChordSums] at *
    omega

private theorem prefix_ext (f g : Nat → Int) (n : Nat) (h : ∀ j, j<n → f j = g j) :
    sumInitial f n = sumInitial g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInitial]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem prefix_add (f g : Nat → Int) (n : Nat) :
    sumInitial (fun j => f j + g j) n = sumInitial f n + sumInitial g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumInitial,ih]; omega

private theorem prefix_zero (n : Nat) : sumInitial (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumInitial,ih]

private theorem prefix_single (q : Nat → Int) (a n : Nat) :
    sumInitial (fun j => if j=a then q j else 0) n = if a<n then q a else 0 := by
  induction n with
  | zero => simp [sumInitial]
  | succ n ih =>
    simp only [sumInitial,ih]
    by_cases h : n=a
    · subst n; simp
    · by_cases ha : a<n
      · simp [h,ha,show a<n+1 by omega]
      · simp [h,ha,show ¬a<n+1 by omega]

private theorem counted_sum (q : Nat → Int) (n : Nat) (xs : List Nat)
    (hbound : ∀ x ∈ xs,x<n) :
    isum q xs = sumInitial (fun j => (xs.count j : Int)*q j) n := by
  induction xs with
  | nil => simpa [isum] using (prefix_zero n).symm
  | cons x xs ih =>
    have hx := hbound x (by simp)
    have ht := ih (fun j hj => hbound j (List.mem_cons_of_mem _ hj))
    have e := prefix_ext (fun j => ((x::xs).count j : Int)*q j)
      (fun j => (if j=x then q j else 0)+(xs.count j : Int)*q j) n (by
        intro j _
        by_cases h : x=j
        · subst j; simp; grind only
        · simp [h,Ne.symm h])
    rw [e,prefix_add,prefix_single,if_pos hx]
    simp [isum,ht]

private theorem prefix_mono (f g : Nat → Int) (n : Nat) (h : ∀ j, j<n → f j ≤ g j) :
    sumInitial f n ≤ sumInitial g n := by
  induction n with
  | zero => simp [sumInitial]
  | succ n ih =>
    have ht := ih (fun j hj => h j (by omega))
    have hl := h n (by omega)
    simp only [sumInitial]; omega

private theorem prefix_mul (a : Int) (f : Nat → Int) (n : Nat) :
    sumInitial (fun j => a*f j) n = a*sumInitial f n := by
  induction n with
  | zero => simp [sumInitial]
  | succ n ih => simp [sumInitial,ih,Int.mul_add]

private theorem sq_nonneg (x : Int) : 0 ≤ sq x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · have h' : 0≤ -x := by omega
    have hm := Int.mul_nonneg h' h'
    unfold sq; grind only

private theorem quadratic_prefix (a b : Int) (n : Nat) :
    6*sumInitial (fun j => sq (a*(j:Int)+b)) n =
      a*a*(n:Int)*((n:Int)-1)*(2*(n:Int)-1)+6*a*b*(n:Int)*((n:Int)-1)+6*b*b*(n:Int) := by
  induction n with
  | zero => simp [sumInitial]
  | succ n ih =>
    simp only [sumInitial,Int.natCast_succ,sq] at *
    grind only

private theorem labels_shift (f : Nat → Int) (k : Nat) :
    isum f (rowLabels k) = sumInitial (fun j => f (j+1)) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [isum,rowLabels,sumInitial,ih]; omega

private theorem baseline (n : Nat) (hn : 2≤n) :
    2*sumInitial (siteMoment n) n - isum (labelMoment n) (rowLabels (2*n-3)) =
       ((n:Int)-1)*(3*(n:Int)-2) := by
  rw [labels_shift]
  have h₁ := quadratic_prefix 2 (1-(n:Int)) n
  have h₂ := quadratic_prefix 1 (2-(n:Int)) (2*n-3)
  have he₁ := prefix_ext (siteMoment n) (fun j => sq (2*(j:Int)+(1-(n:Int)))) n (by
    intro j _; unfold siteMoment; congr 1; omega)
  have he₂ := prefix_ext (fun j => labelMoment n (j+1)) (fun j => sq (1*(j:Int)+(2-(n:Int))))
      (2*n-3) (by intro j _; simp [labelMoment,sq]; grind only)
  have hcast : ((2*n-3:Nat):Int) = 2*(n:Int)-3 := by omega
  rw [hcast] at h₂
  rw [he₁,he₂]
  grind only

private theorem row_rem_subset {a x : Nat} (ys : List Nat) (hm : x ∈ rowRemove a ys) :
    x ∈ ys := by
  induction ys with
  | nil => simp [rowRemove] at hm
  | cons y ys ih =>
    by_cases e : a=y
    · exact List.mem_cons_of_mem _ (by simpa [rowRemove,e] using hm)
    · have he : x=y ∨ x ∈ rowRemove a ys := by simpa [rowRemove,e] using hm
      exact List.mem_cons.mpr (he.imp_right ih)

private theorem isum_remove (f : Nat → Int) (a : Nat) (ys : List Nat) (hm : a ∈ ys) :
    isum f ys = f a + isum f (rowRemove a ys) := by
  induction ys with
  | nil => simp at hm
  | cons y ys ih =>
    by_cases e : a=y
    · simp [rowRemove,e,isum]
    · have ht := ih (by simpa [e] using hm)
      simp [rowRemove,e,isum]; omega

private theorem isum_le_length (f : Nat → Int) (K : Int) (xs : List Nat)
    (hb : ∀ x∈xs,f x ≤ K) : isum f xs ≤ (xs.length:Int)*K := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih =>
    have h := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    have hx := hb x (by simp)
    simp only [isum,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

private theorem missing_label_bound (f : Nat → Int) (K : Int) (xs ys : List Nat)
    (hd : xs.Nodup) (hc : ∀ x ∈ xs,x ∈ ys) (hb : ∀ x ∈ ys,f x≤K) :
    isum f ys ≤ isum f xs + ((ys.length:Int)-(xs.length:Int))*K := by
  induction xs generalizing ys with
  | nil => simpa [isum] using isum_le_length f K ys hb
  | cons a xs ih =>
    have hn := List.nodup_cons.mp hd
    have hm := hc a (by simp)
    have hbound := ih (rowRemove a ys) hn.2 (by
      intro b h
      have hb : b ≠ a := fun he => hn.1 (he ▸ h)
      exact row_remove_other hb ys (hc b (by simp [h])))
      (fun b h => hb b (row_rem_subset ys h))
    have he := isum_remove f a ys hm
    have hl := row_remove_length a ys hm
    have eqLen : (((rowRemove a ys).length:Int)-(xs.length:Int)) =
        ((ys.length:Int)-((a::xs).length:Int)) := by simp only [List.length_cons,Int.natCast_succ]; omega
    rw [eqLen] at hbound
    simp only [isum]; omega

private theorem label_range (s k : Nat) (hm : s ∈ rowLabels k) : 0<s ∧ s≤k := by
  induction k with
  | zero => simp [rowLabels] at hm
  | succ k ih =>
    change s ∈ (k+1) :: rowLabels k at hm
    rcases List.mem_cons.mp hm with he | h
    · omega
    · have := ih h; omega

/-- Proposition 8.5 in a division-free form. It applies to arbitrarily
positioned points with at most four horizontal chord endpoints per column. -/
theorem squared_length_bound {n : Nat} (hn : 3≤n) (P : GridPoint → Prop)
    (hP : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (rs : List (SmallRow n)) (hc : RowsContained P 0 rs)
    (cap : ∀ j, j<n → columnWeight rs j ≤ 4) :
    totalSquaredLength rs ≤ ((n:Int)-1)*(3*(n:Int)-2) +
      ((2*n-3-(rowChordSums rs).length:Nat):Int)*sq ((n:Int)-2) := by
  let e := rs.flatMap endpoints
  let u := rowChordSums rs
  let labels := rowLabels (2*n-3)
  have he : ∀ j∈e, j<n := by
    intro j h
    obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp h
    apply SmallRow.column_lt r
    cases r <;> simp_all [endpoints,SmallRow.columns] <;> grind
  have eu := total_energy_eq rs
  have ct := counted_sum (siteMoment n) n e he
  have m := prefix_mono (fun j=> (e.count j:Int)*siteMoment n j) (fun j=>4*siteMoment n j) n (by
    intro j hj
    have hh := cap j hj
    have hi : (e.count j:Int) ≤ 4 := by change (columnWeight rs j:Int) ≤ 4; omega
    exact Int.mul_le_mul_of_nonneg_right hi (sq_nonneg _))
  rw [prefix_mul] at m
  have hused : ∀ s∈u,s∈labels := by
    intro s h
    obtain ⟨r,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨a,b,hab,_,hb,heq⟩ := SmallRow.sum_pair r hm
    have hlt := SmallRow.column_lt r hb
    apply row_mem_labels <;> omega
  have mx : ∀ s∈labels,labelMoment n s≤sq ((n:Int)-2) := by
    intro s hs
    obtain ⟨hp,hl⟩ := label_range s (2*n-3) hs
    have h1 : 0≤((n:Int)-2)-((s:Int)-((n:Int)-1)) := by omega
    have h2 : 0≤((n:Int)-2)+((s:Int)-((n:Int)-1)) := by omega
    have prod := Int.mul_nonneg h1 h2
    simp only [sq,labelMoment]
    grind only
  have gap := missing_label_bound (labelMoment n) (sq ((n:Int)-2)) u labels
    (rowChordSums_nodup P hP 0 rs hc) hused mx
  have base := baseline n (by omega)
  have count := horizontal_chord_budget P hP 0 rs hc
  have llen : labels.length = 2*n-3 := row_labels_length _
  have hdiff : ((labels.length:Int) - (u.length:Int)) =
     ((2*n-3-(rowChordSums rs).length:Nat):Int) := by
    dsimp [u]; omega
  rw [hdiff] at gap
  change isum (siteMoment n) e = _ at eu
  change isum (labelMoment n) labels ≤ isum (labelMoment n) (rowChordSums rs) + _ at gap
  change 2*sumInitial (siteMoment n) n-isum (labelMoment n) labels = _ at base
  omega

/-- The exact square version of the chord-length inequality in Proposition 8.5.
Multiplication by the positive denominator avoids division. -/
theorem size_deficit_bound {n : Nat} (hn : 3≤n) (P : GridPoint → Prop)
    (hP : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (rs : List (SmallRow n)) (hc : RowsContained P 0 rs) (hrows : rs.length = n)
    (cap : ∀ j, j<n → columnWeight rs j ≤ 4) :
    max 0 (totalSquaredLength rs - ((n:Int)-1)*(3*(n:Int)-2))
      ≤ (5*(n:Int)-3-2*(rowPointsCount rs:Int))*(((n:Int)-2)*((n:Int)-2)) := by
  have hrow := exact_row_deficit (by omega : 2≤n) P hP 0 rs hc
  let missing := 2*n-3-(rowChordSums rs).length
  have hgap : (missing:Int) ≤ 5*(n:Int)-3-2*(rowPointsCount rs:Int) := by
    dsimp [missing]; omega
  have hnon : 0 ≤ 5*(n:Int)-3-2*(rowPointsCount rs:Int) := by omega
  have hsq := sq_nonneg ((n:Int)-2)
  have hmul := Int.mul_le_mul_of_nonneg_right hgap hsq
  have hzero := Int.mul_nonneg hnon hsq
  have hQ := squared_length_bound hn P hP rs hc cap
  change totalSquaredLength rs ≤ _ + (missing:Int)*sq ((n:Int)-2) at hQ
  change max 0 _ ≤ _ * sq ((n:Int)-2)
  omega

end ChordEnergy


/-! ### Rank spacing in perforated host grids -/

/-- Integer ranks in a length-`w` interval with successive gap at least
two occupy at most half the interval, rounded upwards (Proposition 8.1).
The interval origin is an arbitrary signed integer. -/
theorem two_separated_interval_count (xs : List Int) (lo : Int) (w : Nat)
    (hs : xs.Pairwise (fun a b => a+2 ≤ b))
    (hb : ∀ x ∈ xs, lo ≤ x ∧ x < lo+(w:Int)) :
    2*xs.length ≤ w+1 := by
  induction xs generalizing lo w with
  | nil => simp
  | cons a xs ih =>
    have ha := hb a (by simp)
    cases xs with
    | nil => simp; omega
    | cons b ts =>
      obtain ⟨horder,htail⟩ := List.pairwise_cons.mp hs
      have hab : a+2 ≤ b := horder b (by simp)
      have hwb := hb b (by simp)
      let w' := (lo+(w:Int)-(a+2)).toNat
      have hcast : (w':Int) = lo+(w:Int)-(a+2) := by
        dsimp [w']; omega
      have hbounds : ∀ x ∈ b::ts, a+2 ≤ x ∧ x < a+2+(w':Int) := by
        intro x hx
        have hx' := hb x (List.mem_cons_of_mem a hx)
        exact ⟨horder x hx, by omega⟩
      have hcount := ih (a+2) w' htail hbounds
      simp only [List.length_cons] at *
      omega

/-- Sum the half-interval bound over superlevel sets. `counts` lists
(the size of a level interval, the number of retained ranks in it) for
each positive integer level of a unimodal integer-valued mass function.
The additive error is one per level, hence the maximum mass. -/
theorem superlevel_half_count (counts : List (Nat × Nat))
    (h : ∀ p ∈ counts, 2*p.2 ≤ p.1+1) :
    2*(counts.map Prod.snd).sum ≤ (counts.map Prod.fst).sum + counts.length := by
  induction counts with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega




/-! ### Finite typed hypergraphs and matching laws (Sections 2 and 3)

Indices distinguish edges even when their incidence lists happen to agree.
Law atoms have rational masses. Uniform relative inclusion control is a
predicate on a supplied law; its existence is a separate mathematical claim.
-/
structure FiniteTypedHypergraph where
  vertexCount : Nat
  edgeCount : Nat
  typeCount : Nat
  vertexType : Fin vertexCount → Fin typeCount
  verticesOf : Fin edgeCount → List (Fin vertexCount)
  distinctVertices : ∀ e, (verticesOf e).Nodup

namespace FiniteTypedHypergraph

abbrev Vertex (G : FiniteTypedHypergraph) := Fin G.vertexCount
abbrev Edge (G : FiniteTypedHypergraph) := Fin G.edgeCount
abbrev VertexType (G : FiniteTypedHypergraph) := Fin G.typeCount

def degree (G : FiniteTypedHypergraph) (v : G.Vertex) : Nat :=
  (List.finRange G.edgeCount).countP (fun e => decide (v ∈ G.verticesOf e))

def codegree (G : FiniteTypedHypergraph) (u v : G.Vertex) : Nat :=
  (List.finRange G.edgeCount).countP
    (fun e => decide (u ∈ G.verticesOf e ∧ v ∈ G.verticesOf e))

def typeSlots (G : FiniteTypedHypergraph) (e : G.Edge) (i : G.VertexType) : Nat :=
  (G.verticesOf e).countP (fun v => decide (G.vertexType v = i))

def FixedSlots (G : FiniteTypedHypergraph) (k : G.VertexType → Nat) : Prop :=
  ∀ e i, G.typeSlots e i = k i

def DegreeCaps (G : FiniteTypedHypergraph) (D : Rat) (theta : G.VertexType → Rat) : Prop :=
  ∀ v : G.Vertex, (G.degree v : Rat) ≤ theta (G.vertexType v) * D

def CodegreeCap (G : FiniteTypedHypergraph) (bound : Nat) : Prop :=
  ∀ u v : G.Vertex, u ≠ v → G.codegree u v ≤ bound

def EdgeDisjoint (G : FiniteTypedHypergraph) (e f : G.Edge) : Prop :=
  ∀ v ∈ G.verticesOf e, v ∉ G.verticesOf f

def IsMatching (G : FiniteTypedHypergraph) (M : List G.Edge) : Prop :=
  M.Nodup ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → G.EdgeDisjoint e f

structure MatchingLaw (G : FiniteTypedHypergraph) where
  atoms : List (List G.Edge × Rat)
  matching : ∀ atom ∈ atoms, G.IsMatching atom.1
  nonnegative : ∀ atom ∈ atoms, 0 ≤ atom.2
  totalMass : (atoms.map Prod.snd).sum = 1

def includes (G : FiniteTypedHypergraph) (targets M : List G.Edge) : Bool :=
  targets.all (fun e => decide (e ∈ M))

private theorem included_iff {G : FiniteTypedHypergraph} (targets M : List G.Edge) :
    G.includes targets M = true ↔ ∀ e ∈ targets, e ∈ M := by
  simp [includes, List.all_eq_true]

private def jointSum (G : FiniteTypedHypergraph) (targets : List G.Edge) :
    List (List G.Edge × Rat) → Rat
  | [] => 0
  | a :: rest => (if G.includes targets a.1 then a.2 else 0) + jointSum G targets rest

def inclusionProbability (G : FiniteTypedHypergraph) (law : G.MatchingLaw)
    (targets : List G.Edge) : Rat := G.jointSum targets law.atoms

private theorem joint_sum_empty (G : FiniteTypedHypergraph)
    (xs : List (List G.Edge × Rat)) :
    G.jointSum [] xs = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [jointSum, includes, ih]

theorem empty_inclusion (G : FiniteTypedHypergraph) (law : G.MatchingLaw) :
    G.inclusionProbability law [] = 1 :=
  (joint_sum_empty G law.atoms).trans law.totalMass

/-- Distinct intersecting targets cannot occur jointly in any matching. -/
theorem incompatible_inclusion_zero (G : FiniteTypedHypergraph) (law : G.MatchingLaw)
    (targets : List G.Edge) {e f : G.Edge} (he : e ∈ targets) (hf : f ∈ targets)
    (hne : e ≠ f) (conflict : ¬ G.EdgeDisjoint e f) :
    G.inclusionProbability law targets = 0 := by
  suffices allZero : ∀ xs : List (List G.Edge × Rat),
      (∀ a ∈ xs, G.IsMatching a.1) → G.jointSum targets xs = 0 from
    allZero law.atoms law.matching
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons a xs ih =>
    intro hs
    have hm := hs a (by simp)
    have hno : G.includes targets a.1 = false := by
      cases hi : G.includes targets a.1 with
      | false => rfl
      | true =>
        have hin := (included_iff targets a.1).1 hi
        exact False.elim (conflict (hm.2 e (hin e he) f (hin f hf) hne))
    have htail := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    simp [jointSum,hno,htail]
    exact Rat.zero_add _

/-- Adding prescribed edges can only decrease the inclusion probability. -/
theorem inclusion_antitone (G : FiniteTypedHypergraph) (law : G.MatchingLaw)
    (small large : List G.Edge) (h : ∀ e ∈ small, e ∈ large) :
    G.inclusionProbability law large ≤ G.inclusionProbability law small := by
  suffices allMono : ∀ xs : List (List G.Edge × Rat),
      (∀ a ∈ xs, 0 ≤ a.2) → G.jointSum large xs ≤ G.jointSum small xs from
    allMono law.atoms law.nonnegative
  intro xs
  induction xs with
  | nil => intro _; exact Rat.le_refl
  | cons a xs ih =>
    intro hx
    have ha := hx a (by simp)
    have ht := ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))
    have imp : G.includes large a.1 = true → G.includes small a.1 = true := by
      intro hl
      exact (included_iff small a.1).2
        (fun e he => (included_iff large a.1).1 hl e (h e he))
    cases hl : G.includes large a.1 <;> cases hs : G.includes small a.1 <;>
      simp only [jointSum,hl,hs,Bool.false_eq_true,if_false,if_true] <;> grind only

/-- The finite, explicit relative-error conclusion of (2.2), for a given
cutoff and a chosen intensity and error. This definition asserts no existence. -/
def UniformMatchingLaw (G : FiniteTypedHypergraph) (law : G.MatchingLaw)
    (intensity eps : Rat) (cutoff : Nat) : Prop :=
  0 ≤ intensity ∧ 0 ≤ eps ∧
  ∀ targets : List G.Edge, G.IsMatching targets → targets.length ≤ cutoff →
    (1-eps)*intensity^targets.length ≤ G.inclusionProbability law targets ∧
    G.inclusionProbability law targets ≤ (1+eps)*intensity^targets.length

end FiniteTypedHypergraph


/-! ### Exact vacancy compensation and conditional probabilities -/

/-- Denominator of the multiplier in equation (4.4). -/
def capDen (a u : Rat) : Rat := max (1-a) (u/2)
private theorem half_twice (u : Rat) : u/2+u/2=u := by grind
private theorem capDen_sides (a u : Rat) : 1-a ≤ capDen a u ∧ u/2 ≤ capDen a u := by
  simp only [capDen, Rat.max_def]
  split <;> grind
theorem capDen_ge_third (a u : Rat) (hu : a ≤ u) : (1/3:Rat) ≤ capDen a u := by
  obtain ⟨hl,hr⟩ := capDen_sides a u
  have hh := half_twice u
  have ht : (1/3:Rat)+1/3+1/3=1 := by grind
  grind only
/-- The exact positive-part loss in equation (4.5). -/
theorem capDefect (a u : Rat) (hu : a ≤ u) :
    u*(1-(1-a)/capDen a u) = max (u+2*a-2) 0 := by
  have hd := capDen_ge_third a u hu
  have ht : (1/3:Rat)+1/3+1/3=1 := by grind
  have hp : (0:Rat) < 1/3 := by grind only
  have hn : capDen a u ≠ 0 := by grind only
  have hh := half_twice u
  have hmul : (1-a)/capDen a u * capDen a u = 1-a := Rat.div_mul_cancel hn
  by_cases hle : 1-a ≤ u/2
  · have hden : capDen a u = u/2 := by simp [capDen, Rat.max_def, hle]
    have hsgn : 0 ≤ u+2*a-2 := by grind only
    have hr : max (u+2*a-2) 0 = u+2*a-2 := by
      rw [Rat.max_def]
      split <;> grind only
    rw [hr]
    grind only
  · have hden : capDen a u = 1-a := by simp [capDen, Rat.max_def, hle]
    have hsgn : u+2*a-2 ≤ 0 := by grind only
    have hr : max (u+2*a-2) 0 = 0 := by simp [Rat.max_def, hsgn]
    rw [hr]
    have he : (1-a)/capDen a u=1 := by rw [←hden]; grind
    rw [he]
    grind only

/-- Uniform bound on the special multiplier, its averaged vacancy factor
and its contribution to the axis load. -/
theorem vacancy_cap_bounds (a u : Rat) (h₁ : a ≤ 1) (hu : a ≤ u) :
    let d := capDen a u
    let c := 1 / d
    0 < c ∧ c ≤ 3 ∧ 0 ≤ (1-a)*c ∧ (1-a)*c ≤ 1 ∧ c*(u/2) ≤ 1 := by
  dsimp only
  obtain ⟨hl,hr⟩ := capDen_sides a u
  have hd := capDen_ge_third a u hu
  have ht : (1/3:Rat)+1/3+1/3=1 := by grind
  have hp : 0 < capDen a u := by grind only
  have hn : capDen a u ≠ 0 := by grind only
  have hp' : 0 < 1/capDen a u := by
    simpa only [Rat.div_def, Rat.one_mul] using Rat.inv_pos.mpr hp
  have hc := Rat.le_of_lt hp'
  have hprod : (1:Rat)/capDen a u * capDen a u = 1 := Rat.div_mul_cancel hn
  refine ⟨hp', ?_, Rat.mul_nonneg (by grind only) hc, ?_, ?_⟩
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [hprod]
    grind only
  · have hmul := Rat.mul_le_mul_of_nonneg_right hl hc
    grind only
  · have hmul := Rat.mul_le_mul_of_nonneg_left hr hc
    grind only

/-- Dividing the relative-error estimates for two prescribed-edge events,
as in the passage from (2.2) to (3.1). The event being conditioned on has
mass `prior` and reference mass `base`. Its joint mass with the second event
is `joint`. The displayed bounds keep the division loss exact. -/
theorem conditional_inclusion_envelope (base target prior joint eps : Rat)
    (hprior : 0 < prior) (ht : 0 ≤ target) (hε : 0 ≤ eps) (hsmall : eps < 1)
    (pl : (1-eps)*base ≤ prior) (pu : prior ≤ (1+eps)*base)
    (jl : (1-eps)*target*base ≤ joint) (ju : joint ≤ (1+eps)*target*base) :
    (1-eps)*target/(1+eps) ≤ joint/prior ∧
      joint/prior ≤ (1+eps)*target/(1-eps) := by
  have hminus : 0 < 1-eps := by grind only
  have hplus : 0 < 1+eps := by grind only
  have ln : 0 ≤ (1-eps)*target/(1+eps) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hminus) ht)
      (Rat.le_of_lt (Rat.inv_pos.mpr hplus))
  have un : 0 ≤ (1+eps)*target/(1-eps) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt hplus) ht)
      (Rat.le_of_lt (Rat.inv_pos.mpr hminus))
  have lc : ((1-eps)*target/(1+eps))*(1+eps) = (1-eps)*target :=
    Rat.div_mul_cancel (by grind only)
  have uc : ((1+eps)*target/(1-eps))*(1-eps) = (1+eps)*target :=
    Rat.div_mul_cancel (by grind only)
  have jc : joint/prior*prior = joint := Rat.div_mul_cancel (by grind only)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hprior
    rw [jc]
    calc
      _ ≤ ((1-eps)*target/(1+eps))*((1+eps)*base) :=
        Rat.mul_le_mul_of_nonneg_left pu ln
      _ = (1-eps)*target*base := by rw [←Rat.mul_assoc, lc]
      _ ≤ joint := jl
  · apply Rat.le_of_mul_le_mul_right _ hprior
    rw [jc]
    calc
      _ ≤ (1+eps)*target*base := ju
      _ = ((1+eps)*target/(1-eps))*((1-eps)*base) := by rw [←Rat.mul_assoc, uc]
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_left pl un


/-! ### Vacancy compensation on a host of arbitrary positive density
The uniform estimates feeding into the compensation remain hypotheses.
All identities in this subsection are exact over the rationals. -/

def densePrefactor (rho : Rat) : Rat := min 1 (1/rho-1/2)

/-- The change of branch occurs at density 2/3. -/
theorem dense_prefactor_and_mass (rho : Rat) (hr : 0 < rho) (h1 : rho ≤ 1) :
    (1/2 : Rat) ≤ densePrefactor rho ∧ densePrefactor rho ≤ 1 ∧
    (2+densePrefactor rho)*rho = min (3*rho) (1+3*rho/2) := by
  have hnorm : 1/rho*rho = 1 := Rat.div_mul_cancel (by grind only)
  have hlow : (1:Rat) ≤ 1/rho := by
    apply Rat.le_of_mul_le_mul_right _ hr
    rw [hnorm]
    simpa
  have hhalf : (1/2:Rat)+(1/2:Rat)=1 := by grind
  have h3 : 3*rho/2+3*rho/2=3*rho := half_twice _
  unfold densePrefactor
  simp only [Rat.min_def]
  split <;> rename_i h
  · have hx := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hr)
    split <;> grind only
  · have hrev : 1/rho-1/2 ≤ 1 := by grind only
    have hx := Rat.mul_le_mul_of_nonneg_right hrev (Rat.le_of_lt hr)
    split <;> grind only

def denseCapDen (f a u : Rat) : Rat := max (1-a) (f*u)

/-- For every prefactor f ≥ 1/2 and every 0 ≤ a ≤ U the square bound still
applies, after replacing its U by 2fU. -/
theorem dense_vacancy_cap (f a u : Rat) (hf : (1/2:Rat) ≤ f)
    (ha : 0 ≤ a) (h1 : a ≤ 1) (hau : a ≤ u) :
    let d := denseCapDen f a u
    let c := 1/d
    (1/3:Rat) ≤ d ∧ 0 < c ∧ c ≤ 3 ∧ 0 ≤ (1-a)*c ∧ (1-a)*c ≤ 1 ∧ c*(f*u) ≤ 1 := by
  have hhalf : (1/2:Rat)+(1/2:Rat)=1 := by grind
  have hu : 0 ≤ u := Rat.le_trans ha hau
  have hm := Rat.mul_le_mul_of_nonneg_right hf hu
  have twice : (1/2:Rat)*u + (1/2:Rat)*u = u := by rw [← Rat.add_mul, hhalf, Rat.one_mul]
  have hu' : a ≤ 2*(f*u) := by grind only
  have hdup : 2*(f*u)/2 = f*u := by grind
  have hd : capDen a (2*(f*u)) = denseCapDen f a u := by
    simp only [capDen,denseCapDen,hdup]
  have h := capDen_ge_third a (2*(f*u)) hu'
  have c := vacancy_cap_bounds a (2*(f*u)) h1 hu'
  dsimp only at c ⊢
  rw [hd,hdup] at c
  rw [hd] at h
  exact ⟨h,c⟩

/-- The positive part in the dense-host calculation, valid for both cap branches. -/
theorem dense_vacancy_defect (f a u : Rat) (hf : (1/2:Rat) ≤ f)
    (ha : 0 ≤ a) (h1 : a ≤ 1) (hau : a ≤ u) :
    let d := denseCapDen f a u
    f*u*(1-(1-a)/d) = max (f*u+a-1) 0 := by
  dsimp only
  have hd := (dense_vacancy_cap f a u hf ha h1 hau).1
  have hthird : (0:Rat) < 1/3 := by grind
  have dne : denseCapDen f a u ≠ 0 := by grind only
  have hm : (1-a)/denseCapDen f a u * denseCapDen f a u = 1-a := Rat.div_mul_cancel dne
  by_cases hle : 1-a ≤ f*u
  · have he : denseCapDen f a u = f*u := by simp [denseCapDen,Rat.max_def,hle]
    have pos : max (f*u+a-1) 0 = f*u+a-1 := by
      rw [Rat.max_def]
      split <;> grind only
    rw [pos]
    grind only
  · have he : denseCapDen f a u = 1-a := by simp [denseCapDen,Rat.max_def,hle]
    have non : f*u+a-1 ≤ 0 := by grind only
    have one : (1-a)/denseCapDen f a u = 1 := by rw [←he]; grind
    simp only [one,Rat.max_def,if_pos non]
    grind only


/-! ### Conditioning on prescribed edges in a supplied matching law -/

namespace FiniteTypedHypergraph

private theorem rat_power_sum (s : Rat) (i j : Nat) : s^(i+j) = s^i*s^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

/-- For any disjoint old and new targets within the cutoff, conditional
inclusion is controlled by the two envelopes for the uniform joint law.
In particular new targets may use several different vertex types.
The prior has strictly positive mass under the stated hypotheses. -/
theorem conditional_inclusion_of_uniform {G : FiniteTypedHypergraph} {law : G.MatchingLaw}
    {s eps : Rat} {cutoff : Nat} (uniform : G.UniformMatchingLaw law s eps cutoff)
    (hs : 0<s) (he : eps<1) (old fresh : List G.Edge)
    (hm : G.IsMatching (old++fresh)) (hc : (old++fresh).length ≤ cutoff) :
    0<G.inclusionProbability law old ∧
    (1-eps)*s^fresh.length/(1+eps) ≤
      G.inclusionProbability law (old++fresh) / G.inclusionProbability law old ∧
    G.inclusionProbability law (old++fresh) / G.inclusionProbability law old ≤
      (1+eps)*s^fresh.length/(1-eps) := by
  have sub : old.Sublist (old++fresh) := List.sublist_append_left _ _
  have oldMatch : G.IsMatching old :=
    ⟨hm.1.sublist sub, fun e h f k neq => hm.2 e (sub.subset h) f (sub.subset k) neq⟩
  obtain ⟨pl,pu⟩ := uniform.2.2 old oldMatch (Nat.le_trans sub.length_le hc)
  obtain ⟨jl,ju⟩ := uniform.2.2 (old++fresh) hm hc
  have hp₀ : (0:Rat) < (1-eps)*s^old.length :=
    Rat.mul_pos (by grind only) (Rat.pow_pos hs)
  have hp : 0 < G.inclusionProbability law old := by grind only
  refine ⟨hp,conditional_inclusion_envelope _ _ _ _ _ hp
    (Rat.pow_nonneg uniform.1) uniform.2.1 he pl pu ?_ ?_⟩
  · rw [List.length_append,Nat.add_comm,rat_power_sum,← Rat.mul_assoc] at jl
    exact jl
  · rw [List.length_append,Nat.add_comm,rat_power_sum,← Rat.mul_assoc] at ju
    exact ju

end FiniteTypedHypergraph


/-! ## Alteration by deleting forbidden configurations (Section 6) -/

namespace Alteration

structure Quad where
  first : GridPoint
  second : GridPoint
  third : GridPoint
  fourth : GridPoint
  deriving DecidableEq

def Quad.sites (t : Quad) : List GridPoint := [t.first, t.second, t.third, t.fourth]

def Quad.isBad (t : Quad) : Bool := decide (Forbidden t.first t.second t.third t.fourth)

/-- Different orderings of the same four sites need only one representative. -/
def CoversForbidden (before : List GridPoint) (bad : List Quad) : Prop :=
  ∀ p ∈ before, ∀ q ∈ before, ∀ r ∈ before, ∀ s ∈ before, Forbidden p q r s →
    ∃ t ∈ bad, ∀ x, x ∈ t.sites ↔ x ∈ [p,q,r,s]

/-- A directly computable covering list. Tighter lists may deduplicate reorderings. -/
def orderedForbidden (before : List GridPoint) : List Quad :=
  ((before.flatMap fun p => before.flatMap fun q => before.flatMap fun r =>
    before.map fun s => (⟨p,q,r,s⟩ : Quad))).filter Quad.isBad

theorem orderedForbidden_covers (before : List GridPoint) :
    CoversForbidden before (orderedForbidden before) := by
  intro p hp q hq r hr s hs bad
  refine ⟨⟨p,q,r,s⟩, ?_, fun _ => Iff.rfl⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨q,hq,
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,hs,rfl⟩⟩⟩⟩, ?_⟩
  simpa [Quad.isBad] using bad

/-- Erase the first site of each listed quadruple. Repeated hits cost at most once. -/
def eraseRepresentatives (before : List GridPoint) : List Quad → List GridPoint
  | [] => before
  | t :: ts => eraseRepresentatives (before.erase t.first) ts

private theorem eraseRepresentatives_spec (before : List GridPoint) (bad : List Quad)
    (hd : before.Nodup) :
    (eraseRepresentatives before bad).Sublist before ∧
    before.length ≤ (eraseRepresentatives before bad).length + bad.length ∧
    ∀ t ∈ bad, t.first ∉ eraseRepresentatives before bad := by
  induction bad generalizing before with
  | nil => exact ⟨List.Sublist.refl _, by simp [eraseRepresentatives], by simp⟩
  | cons t ts ih =>
    obtain ⟨sub,len,omits⟩ := ih (before.erase t.first) (hd.erase _)
    have erased : (before.erase t.first).Sublist before := List.erase_sublist
    have loss := List.le_length_erase (l := before) (a := t.first)
    refine ⟨sub.trans erased, ?_, ?_⟩
    · simp only [eraseRepresentatives, List.length_cons]
      omega
    · intro u hu hu'
      rcases List.mem_cons.mp hu with e | hu
      · subst u
        exact hd.not_mem_erase (sub.subset hu')
      · exact omits u hu hu'

theorem delete_forbidden (before : List GridPoint) (bad : List Quad)
    (hd : before.Nodup) (cover : CoversForbidden before bad) :
    (eraseRepresentatives before bad).Sublist before ∧
    IsAdmissible (eraseRepresentatives before bad) ∧
    before.length - bad.length ≤ (eraseRepresentatives before bad).length := by
  obtain ⟨sub,len,absent⟩ := eraseRepresentatives_spec before bad hd
  refine ⟨sub, ⟨hd.sublist sub, ?_⟩, by omega⟩
  intro p hp q hq r hr s hs conflict
  obtain ⟨t,ht,hsite⟩ := cover p (sub.subset hp) q (sub.subset hq) r (sub.subset hr)
      s (sub.subset hs) conflict
  have hfirst := (hsite t.first).1 (by simp [Quad.sites])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hfirst
  apply absent t ht
  rcases hfirst with h | h | h | h <;> rw [h] <;> assumption

private theorem bounded_sum {Ω : Type} (xs : List Ω) (w v : Ω → Rat) (C : Rat)
    (wpos : ∀ a ∈ xs, 0 ≤ w a) (vbound : ∀ a ∈ xs, v a ≤ C) :
    (xs.map (fun a => w a * v a)).sum ≤ (xs.map w).sum * C := by
  induction xs with
  | nil => simp [Rat.zero_mul]; exact Rat.le_refl
  | cons a xs ih =>
    have head := Rat.mul_le_mul_of_nonneg_left (vbound a (by simp)) (wpos a (by simp))
    have tail := ih (fun b hb => wpos b (List.mem_cons_of_mem _ hb))
        (fun b hb => vbound b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, Rat.add_mul]
    grind only

/-- The expected candidate size minus the expected number of forbidden
quadruples is a lower bound for the maximum admissible selection of the host. -/
theorem expected_alteration_le_hostMaximum {Ω : Type} (outcomes : List Ω) (w : Ω → Rat)
    (host : List GridPoint) (candidate : Ω → List GridPoint) (bad : Ω → List Quad)
    (wpos : ∀ a ∈ outcomes, 0 ≤ w a) (mass : (outcomes.map w).sum = 1)
    (sub : ∀ a ∈ outcomes, (candidate a).Sublist host)
    (nd : ∀ a ∈ outcomes, (candidate a).Nodup)
    (cov : ∀ a ∈ outcomes, CoversForbidden (candidate a) (bad a)) :
    (outcomes.map (fun a => w a * ((candidate a).length - ((bad a).length : Rat)))).sum
      ≤ (hostMaximum host : Rat) := by
  have h := bounded_sum outcomes w
    (fun a => ((candidate a).length : Rat) - ((bad a).length : Rat))
    (hostMaximum host : Rat) wpos (by
      intro a ha
      obtain ⟨ret,leg,loss⟩ := delete_forbidden (candidate a) (bad a) (nd a ha) (cov a ha)
      have bound := le_hostMaximum (ret.trans (sub a ha)) leg
      have n : (candidate a).length ≤ hostMaximum host + (bad a).length := by omega
      have q := Rat.natCast_le_natCast.mpr n
      simp only [Rat.natCast_add] at q
      grind only)
  simpa only [mass, Rat.one_mul] using h

private theorem greatestValue {Ω : Type} (score : Ω → Rat) (a : Ω) (xs : List Ω) :
    ∃ b ∈ a :: xs, ∀ c ∈ a :: xs, score c ≤ score b := by
  induction xs generalizing a with
  | nil =>
    refine ⟨a, by simp, ?_⟩
    intro c hc
    simpa only [List.mem_singleton.mp hc] using (Rat.le_refl (a := score a))
  | cons u xs ih =>
    obtain ⟨b,hb,hmax⟩ := ih u
    rcases Rat.le_total (a := score a) (b := score b) with h | h
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with e | m
      · subst c; exact h
      · exact hmax _ m
    · refine ⟨a, by simp, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with e | m
      · subst c; exact Rat.le_refl
      · exact Rat.le_trans (hmax _ m) h

/-- A finite rational law has a realization whose score is at least its mean. -/
theorem realization_ge_mean {Ω : Type} (outcomes : List Ω) (w score : Ω → Rat)
    (wpos : ∀ a ∈ outcomes, 0 ≤ w a) (mass : (outcomes.map w).sum = 1) :
    ∃ b ∈ outcomes, (outcomes.map (fun a => w a * score a)).sum ≤ score b := by
  cases outcomes with
  | nil =>
    change (0 : Rat) = 1 at mass
    grind only
  | cons a xs =>
    obtain ⟨b,hb,hmax⟩ := greatestValue score a xs
    have bound := bounded_sum (a :: xs) w score (score b) wpos hmax
    exact ⟨b,hb,by simpa only [mass,Rat.one_mul] using bound⟩

end Alteration


/-! ## Finite algebra behind Sections 2–5

These are exact local calculations. They do not assert the uniform matching
law, its probabilistic concentration, or the approximation error in Lemma 5.1.
The functions below sum rational masses on finite lists. The identities hold
without assuming that the weights are normalized.
-/

def wSum {Ω : Type} (xs : List Ω) (weight g : Ω → Rat) : Rat :=
  (xs.map (fun x => weight x * g x)).sum

def gate (openAxis : Bool) (v : Rat) : Rat := if openAxis then v else 0

/-- Each root sees the *same* indicator of vacancy of the distinguished axis. -/
theorem shared_axis_product (openAxis : Bool) (v w : Rat) :
    gate openAxis v * gate openAxis w = gate openAxis (v*w) := by
  cases openAxis <;> simp [gate]

theorem shared_axis_second_moment {Ω : Type} (xs : List Ω) (weight : Ω → Rat)
    (openAxis : Ω → Bool) (v w : Rat) :
    wSum xs weight (fun x => gate (openAxis x) v * gate (openAxis x) w) =
      wSum xs weight (fun x => gate (openAxis x) 1) * (v*w) := by
  induction xs with
  | nil => simp [wSum]
  | cons a xs ih =>
    simp only [wSum, List.map_cons, List.sum_cons] at *
    rw [ih]
    cases h : openAxis a <;> simp [gate, Rat.add_mul]

/-- The four local record masses in (4.1), after summing the K-kernel using
its row sum. Parameter lambda is the occupancy scale |L|/n. -/
theorem line_record_mass (alpha beta lambda : Rat) :
    (1-alpha*lambda)*(1-beta*lambda) +
      (alpha*lambda)*(1-beta*lambda) + (beta*lambda)*(1-alpha*lambda) +
      alpha*beta*lambda^2 = 1 := by grind

/-- Summing the two forced-label contributions for the symmetric kernel, (4.2). -/
theorem forced_partner_kernel (a b l K J : Rat) :
    (a*(1-b*l/2)*K+a*b*l*J/2) + (b*(1-a*l/2)*K+a*b*l*J/2) =
      (a+b-a*b*l)*K+a*b*l*J := by grind

/-- Raw determinant for the clipped vacancy cap. The identity is division-free.
If d=max(1-a,fU) and b=(1-a)/d, then d*fU*(1-b)=fU*(d-(1-a)).
The square case uses f=1/2. -/
theorem cap_defect_numerator (a demand denom survival : Rat)
    (h : denom*survival=1-a) :
    denom*(demand*(1-survival)) = demand*(denom-(1-a)) := by grind

/-- The zero-mass branches are part of the Bonferroni comparison. This exact
identity is the centering calculation of Proposition 6.2 in the ideal model. -/
theorem ideal_axis_centering (vacancy load : Rat) :
    vacancy * load^2 - 2*load*(vacancy*load) + load^2*vacancy = 0 := by grind

/-! ## Rate statements and the deterministic part of the lower-bound argument

The diverging scale floor(log_2 n) can replace ln n in any O(n/log n)
statement, with a changed absolute constant. Multiplication clears denominators.
Numbers of points are natural numbers; the comparisons use no floating point.
-/

def logScale (n : Nat) : Nat := n.log2

def SquareLowerRate : Prop :=
  ∃ C N : Nat, ∀ n ≥ N, 5*n*logScale n ≤ 2*F n*logScale n+C*n

def SquareMainRate : Prop :=
  ∃ C N : Nat, ∀ n ≥ N, 2*F n+3 ≤ 5*n ∧
     5*n*logScale n ≤ 2*F n*logScale n + C*n

/-- The conclusion F(n)/n → 5/2, in integer epsilon form (n ≥ 1 eventually).
The second comparison uses the nonnegative deficit from the upper bound. -/
def SquareLeadingTerm : Prop :=
  ∀ k : Nat, 0 < k → ∃ N : Nat, 0 < N ∧ ∀ n ≥ N,
    2*F n ≤ 5*n ∧ k*(5*n-2*F n) ≤ n

/-- A finite construction witness before and after the light configurations
are deleted. Subsequence order follows the ambient grid enumeration. -/
structure AlterationWitness (n : Nat) where
  before : List GridPoint
  after : List GridPoint
  inGrid : before.Sublist (squarePoints n)
  retained : after.Sublist before
  admissible : IsAdmissible after

/-- Alteration-form endpoint of Sections 3–6. The point lists have forgotten
the layer structure. Existence here is equivalent to the lower bound, as
shown below. It is not an independent probabilistic estimate. -/
def ThreeLayerInput : Prop :=
  ∃ A B N : Nat, ∀ n ≥ N, ∃ w : AlterationWitness n,
    5*n*logScale n ≤ 2*w.before.length*logScale n+A*n ∧
    (w.before.length-w.after.length)*logScale n ≤ B*n

theorem square_lower_of_three_layers (input : ThreeLayerInput) : SquareLowerRate := by
  obtain ⟨A,B,N,h⟩ := input
  refine ⟨A+2*B,N,?_⟩
  intro n hn
  obtain ⟨w,hm,hd⟩ := h n hn
  have order := w.retained.length_le
  have hb : w.after.length ≤ F n :=
    le_hostMaximum (w.retained.trans w.inGrid) w.admissible
  have hs : w.before.length = w.after.length + (w.before.length-w.after.length) := by omega
  have hbound := Nat.mul_le_mul_right (logScale n) hb
  calc
    5*n*logScale n ≤ 2*w.before.length*logScale n+A*n := hm
    _ = 2*(w.after.length*logScale n) +
        2*((w.before.length-w.after.length)*logScale n)+A*n := by
      conv => lhs; rw [hs]
      grind
    _ ≤ 2*F n*logScale n+(A+2*B)*n := by
      simp only [Nat.add_mul,Nat.mul_assoc]
      omega

/-- The abstract endpoint alone contains the entire lower bound: an extremizer
can be used for both the initial and the retained list. -/
theorem three_layers_iff_lower : ThreeLayerInput ↔ SquareLowerRate := by
  refine ⟨square_lower_of_three_layers,?_⟩
  rintro ⟨C,N,h⟩
  refine ⟨C,0,N,?_⟩
  intro n hn
  let X := hostWinner (squarePoints n)
  obtain ⟨hX,ha,_⟩ := hostWinner_spec (squarePoints n)
  let w : AlterationWitness n := ⟨X,X,hX,.refl _,ha⟩
  refine ⟨w,h n hn,?_⟩
  simp [w]

theorem square_main_of_lower (h : SquareLowerRate) : SquareMainRate := by
  obtain ⟨C,N,h⟩ := h
  exact ⟨C,max N 2,fun n hn =>
    ⟨thiele_upper (by omega),h n (by omega)⟩⟩

theorem square_main_of_three_layers (h : ThreeLayerInput) : SquareMainRate :=
  square_main_of_lower (square_lower_of_three_layers h)

theorem square_leading_of_rate (h : SquareMainRate) : SquareLeadingTerm := by
  obtain ⟨C,N,h⟩ := h
  intro k hk
  let threshold := 2^((C+1)*k)
  refine ⟨max (max N 1) threshold, by omega, ?_⟩
  intro n hn
  obtain ⟨upper,lower⟩ := h n (by omega)
  have order : 2*F n ≤ 5*n := by omega
  refine ⟨order,?_⟩
  have logbound : (C+1)*k ≤ logScale n := by
    have hp : threshold ≤ n := by omega
    exact (Nat.le_log2 (by omega : n ≠ 0)).2 hp
  have deficit : (5*n-2*F n)*logScale n ≤ C*n := by
    rw [Nat.sub_mul]
    omega
  have a := Nat.mul_le_mul_left (5*n-2*F n) logbound
  have b : (C+1)*(k*(5*n-2*F n)) ≤ (C+1)*n := by
    calc
      _ = (5*n-2*F n)*((C+1)*k) := by ac_rfl
      _ ≤ C*n := Nat.le_trans a deficit
      _ ≤ (C+1)*n := Nat.mul_le_mul_right n (by omega)
  exact Nat.le_of_mul_le_mul_left b (by omega)


/-! ### Passing from the expected layer size and expected obstruction count to F -/

namespace Alteration

structure Trial where
  sites : List GridPoint
  obstructions : List Quad
  weight : Rat

structure FiniteExperiment (host : List GridPoint) where
  trials : List Trial
  nonnegative : ∀ a ∈ trials, 0 ≤ a.weight
  normalized : (trials.map Trial.weight).sum = 1
  inHost : ∀ a ∈ trials, a.sites.Sublist host
  distinct : ∀ a ∈ trials, a.sites.Nodup
  cover : ∀ a ∈ trials, CoversForbidden a.sites a.obstructions

def expectedSize (trials : List Trial) : Rat :=
  (trials.map (fun a => a.weight*(a.sites.length : Rat))).sum

def expectedObstructions (trials : List Trial) : Rat :=
  (trials.map (fun a => a.weight*(a.obstructions.length : Rat))).sum

private theorem subtract_expectations (trials : List Trial) :
    (trials.map (fun a => a.weight*((a.sites.length : Rat)-(a.obstructions.length : Rat)))).sum =
       expectedSize trials - expectedObstructions trials := by
  induction trials with
  | nil => simp [expectedSize,expectedObstructions]; grind only
  | cons a as ih =>
    simp only [expectedSize,expectedObstructions,List.map_cons,List.sum_cons] at *
    rw [ih]
    grind only

theorem finite_experiment_bound {B : List GridPoint} (e : FiniteExperiment B) :
    expectedSize e.trials - expectedObstructions e.trials ≤ (hostMaximum B : Rat) := by
  rw [←subtract_expectations]
  exact expected_alteration_le_hostMaximum e.trials Trial.weight B Trial.sites Trial.obstructions
    e.nonnegative e.normalized e.inHost e.distinct e.cover

end Alteration

/-- The concrete moment estimates needed at the end of Section 6. A finite
experiment carries actual candidate sets and a cover of all forbidden
configurations. -/
def SquareMomentInput : Prop :=
  ∃ A B N : Nat, ∀ n ≥ N, ∃ e : Alteration.FiniteExperiment (squarePoints n),
    5*(n : Rat)*(logScale n : Rat) ≤
      2*Alteration.expectedSize e.trials*(logScale n : Rat)+(A : Rat)*(n : Rat) ∧
    Alteration.expectedObstructions e.trials*(logScale n : Rat) ≤ (B : Rat)*(n : Rat)

theorem square_main_of_moments (input : SquareMomentInput) : SquareMainRate := by
  apply square_main_of_lower
  obtain ⟨A,B,N,h⟩ := input
  refine ⟨A+2*B,N,?_⟩
  intro n hn
  obtain ⟨e,hsize,hbad⟩ := h n hn
  have score := Alteration.finite_experiment_bound e
  change Alteration.expectedSize e.trials-Alteration.expectedObstructions e.trials ≤ (F n : Rat) at score
  have hl : 0 ≤ (logScale n : Rat) := Rat.natCast_nonneg
  have scaled := Rat.mul_le_mul_of_nonneg_right score hl
  apply Rat.natCast_le_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  grind only

theorem square_leading_of_moments (input : SquareMomentInput) : SquareLeadingTerm :=
  square_leading_of_rate (square_main_of_moments input)


/-! ## Restricted hosts (Section 8)

The minimum in the paper, after multiplication by 2n, is
min(6q, 2n²+3q) for a host with q allowed sites. Proposition 8.1 is
represented by an explicit input. All constants below are independent
of the choice of rows or of the placement of the forbidden sites.
-/

def denseNumerator (n q : Nat) : Nat := min (6*q) (2*(n*n)+3*q)

/-- Uniform lower bound of Proposition 8.1, with the two denominators cleared. -/
def DenseHostInput : Prop :=
  ∃ C N : Nat, ∀ n ≥ N, ∀ B : List GridPoint, B.Sublist (squarePoints n) →
    denseNumerator n B.length * logScale n ≤
      2*n*hostMaximum B*logScale n+C*(n*n)

private theorem dense_large_host {n t : Nat} (ht : 3*t ≤ n) :
    denseNumerator n (n*(n-t)) = n*(5*n-3*t) := by
  have h1 : 2*n ≤ 3*(n-t) := by omega
  have h2 := Nat.mul_le_mul_left n h1
  have h3 : n*(3*(n-t))=3*(n*(n-t)) := by ac_rfl
  have h4 : n*(2*n)=2*(n*n) := by ac_rfl
  rw [h3,h4] at h2
  unfold denseNumerator
  rw [Nat.min_eq_right (by omega)]
  have h5 : 5*n-3*t = 2*n+3*(n-t) := by omega
  rw [h5,Nat.mul_add,h3,h4]

private theorem cancel_dense_lower {n q v C L : Nat} (hp : 0<n)
    (h : n*q*L ≤ 2*n*v*L + C*(n*n)) :
    q*L ≤ 2*v*L+C*n := by
  apply Nat.le_of_mul_le_mul_left (c := n) _ hp
  calc
    n*(q*L) = n*q*L := by ac_rfl
    _ ≤ 2*n*v*L+C*(n*n) := h
    _ = n*(2*v*L+C*n) := by rw [Nat.mul_add]; ac_rfl

theorem square_lower_of_dense (input : DenseHostInput) : SquareLowerRate := by
  obtain ⟨C,N,h⟩ := input
  refine ⟨C,max N 1,?_⟩
  intro n hn
  have h0 := h n (by omega) (squarePoints n) (.refl _)
  have hs : (squarePoints n).length=n*n := length_rectanglePoints n n
  have hd := dense_large_host (n := n) (t := 0) (by omega)
  simp only [Nat.mul_zero,Nat.sub_zero] at hd
  rw [hs,hd] at h0
  exact cancel_dense_lower (by omega) h0

theorem square_leading_of_dense (input : DenseHostInput) : SquareLeadingTerm :=
  square_leading_of_rate (square_main_of_lower (square_lower_of_dense input))

/-- Rounding to k available rows in Theorem 8.4. -/
def maskUpper (n s : Nat) : Nat :=
  let k := (n*n-s+n-1)/n
  min (3*k) ((2*n+3*k-3)/2)

def MaskRateStatement : Prop :=
  ∃ C N : Nat, ∀ n ≥ N, ∀ s ≤ n*n,
    G n s ≤ maskUpper n s ∧ (maskUpper n s-G n s)*logScale n ≤ C*n

private theorem round_mask {n s : Nat} (hn : 2 ≤ n) :
    2*n*maskUpper n s ≤ denseNumerator n (n*n-s)+6*n := by
  let q := n*n-s
  let k := (q+n-1)/n
  let u := maskUpper n s
  have hk : n*k ≤ q+n := by
    have e := Nat.div_add_mod (q+n-1) n
    change n*k+(q+n-1)%n = q+n-1 at e
    omega
  have hu1 : u ≤ 3*k := Nat.min_le_left _ _
  have hu2 : u ≤ (2*n+3*k-3)/2 := Nat.min_le_right _ _
  have hbound1 : n*(2*u) ≤ n*(6*k) := Nat.mul_le_mul_left n (by omega)
  have hbound2 : n*(2*u) ≤ n*(2*n+3*k) := Nat.mul_le_mul_left n (by omega)
  have e0 : n*(2*u)=2*n*u := by ac_rfl
  have e1 : n*(6*k)=6*(n*k) := by ac_rfl
  have e2 : n*(2*n+3*k)=2*(n*n)+3*(n*k) := by rw [Nat.mul_add]; ac_rfl
  rw [e0,e1] at hbound1
  rw [e0,e2] at hbound2
  change 2*n*u ≤ min (6*q) (2*(n*n)+3*q)+6*n
  omega

theorem mask_rate_of_dense (input : DenseHostInput) : MaskRateStatement := by
  obtain ⟨C,N,h⟩ := input
  refine ⟨C+6,max N 2,?_⟩
  intro n hn s hs
  have hp : 0<n := by omega
  have hu : G n s ≤ maskUpper n s := G_upper (by omega) hs
  refine ⟨hu,?_⟩
  obtain ⟨B,hB,hlen,hG⟩ := G_spec hs
  have hb := h n (by omega) B hB
  have he : B.length = n*n-s := by omega
  rw [he,hG] at hb
  have hr := Nat.mul_le_mul_right (logScale n) (round_mask (n := n) (s := s) (by omega))
  rw [Nat.add_mul] at hr
  have hlog : logScale n ≤ n := Nat.log2_le_self n
  have he1 : 2*n*(maskUpper n s-G n s)*logScale n =
      2*n*maskUpper n s*logScale n-2*n*G n s*logScale n := by
    rw [Nat.mul_sub,Nat.sub_mul]
  have he2 : 6*n*logScale n ≤ 6*(n*n) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (6*n) hlog
  have ht : n*((maskUpper n s-G n s)*logScale n) ≤
      2*n*(maskUpper n s-G n s)*logScale n := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  have hend : n*((maskUpper n s-G n s)*logScale n) ≤ n*((C+6)*n) := by
    calc
      _ ≤ 2*n*(maskUpper n s-G n s)*logScale n := ht
      _ ≤ C*(n*n)+6*(n*n) := by omega
      _ = n*((C+6)*n) := by rw [← Nat.add_mul]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hend hp

/-- A prescribed set of forbidden rows has n(n-t) sites left. The occupancy
condition is explicit, and the cardinality forces all remaining rows to be full. -/
def PrescribedRowHost (n t : Nat) (B : List GridPoint) : Prop :=
  B.Sublist (squarePoints n) ∧ B.length = n*(n-t) ∧ occupiedRows B+t ≤ n

private theorem occupiedRows_mono {X B : List GridPoint} (h : X.Sublist B) :
    occupiedRows X ≤ occupiedRows B := by
  let xs := distinctCoordinates (X.map GridPoint.y)
  let ys := distinctCoordinates (B.map GridPoint.y)
  have sub : ∀ j ∈ xs, j ∈ ys := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ((mem_distinctCoordinates _).mp hj)
    exact (mem_distinctCoordinates _).mpr (List.mem_map.mpr ⟨p,h.subset hp,rfl⟩)
  exact row_capacity xs ys (distinctCoordinates_nodup _) sub

theorem prescribed_le_E {n t : Nat} {B : List GridPoint} (b : PrescribedRowHost n t B) :
    hostMaximum B ≤ E n t := by
  obtain ⟨hX,ha,_⟩ := hostWinner_spec B
  have hrow := occupiedRows_mono hX
  exact le_E_of_rows (hX.trans b.1) ha (by have h := b.2.2; omega)

private theorem strip_prescribed {n t : Nat} (ht : t ≤ n) :
    PrescribedRowHost n t (rectanglePoints n (n-t)) := by
  have e := append_gridRowsFrom n 0 (n-t) t
  have he : squarePoints n = rectanglePoints n (n-t) ++ gridRowsFrom n (n-t) t := by
    simpa [squarePoints, rectanglePoints,Nat.sub_add_cancel ht] using e
  exact ⟨he ▸ List.sublist_append_left _ _,
    (length_rectanglePoints _ _).trans (Nat.mul_comm _ _),
    by have h := occupiedRows_le_of_rectangle (List.Sublist.refl (rectanglePoints n (n-t))); omega⟩

/-- Sequence formulation of Corollary 8.3, with twice the limiting numerator.
It includes uniformity in the choice of the prescribed rows. -/
def EmptyRowLimitStatement : Prop :=
  ∀ t : Nat → Nat,
    (∀ k : Nat, ∃ N : Nat, ∀ n ≥ N, k*t n ≤ n) →
    (∀ k : Nat, ∃ N : Nat, ∀ n ≥ N, k*n ≤ t n*logScale n) →
    ∀ k : Nat, ∃ N : Nat, ∀ n ≥ N,
      (2*E n (t n)+3*t n ≤ 5*n ∧ k*(5*n-(2*E n (t n)+3*t n)) ≤ t n) ∧
      ∀ B, PrescribedRowHost n (t n) B →
        2*hostMaximum B+3*t n ≤ 5*n ∧ k*(5*n-(2*hostMaximum B+3*t n)) ≤ t n

theorem empty_row_limit_of_dense (input : DenseHostInput) : EmptyRowLimitStatement := by
  obtain ⟨C,N,h⟩ := input
  intro t small large k
  obtain ⟨N1,h1⟩ := small 3
  obtain ⟨N2,h2⟩ := large (k*C)
  refine ⟨max (max N 2) (max N1 N2),?_⟩
  intro n hn
  have ht := h1 n (by omega)
  have hc := h2 n (by omega)
  have hE := E_upper (n := n) (t := t n) (by omega) (by omega)
  have hl : 0<logScale n :=
    (Nat.le_log2 (by omega : n ≠ 0)).2 (by omega : 2^1 ≤ n)
  have hall : ∀ B, PrescribedRowHost n (t n) B →
      2*hostMaximum B+3*t n ≤ 5*n ∧ k*(5*n-(2*hostMaximum B+3*t n)) ≤ t n := by
    intro B hB
    have hupper := prescribed_le_E hB
    have hb := h n (by omega) B hB.1
    rw [hB.2.1,dense_large_host ht] at hb
    have hlow := cancel_dense_lower (by omega) hb
    have gap : (5*n-(2*hostMaximum B+3*t n))*logScale n ≤ C*n := by
      have e : 5*n-(2*hostMaximum B+3*t n) = (5*n-3*t n)-2*hostMaximum B := by omega
      rw [e, Nat.sub_mul]
      omega
    refine ⟨by omega, Nat.le_of_mul_le_mul_right (c := logScale n) ?_ hl⟩
    calc
      k*(5*n-(2*hostMaximum B+3*t n))*logScale n =
        k*((5*n-(2*hostMaximum B+3*t n))*logScale n) := by ac_rfl
      _ ≤ k*(C*n) := Nat.mul_le_mul_left k gap
      _ = (k*C)*n := by ac_rfl
      _ ≤ t n*logScale n := hc
  refine ⟨⟨by omega,?_⟩,hall⟩
  have strip := strip_prescribed (n := n) (t := t n) (by omega)
  have hs := (hall _ strip).2
  have he := prescribed_le_E strip
  exact Nat.le_trans (Nat.mul_le_mul_left k (by omega)) hs


/-! ### The high-density branch and the relative deficit for worst masks -/

/-- Exact remainder when clearing the ceiling in the chord upper bound. -/
theorem mask_linear_upper_remainder {n s : Nat} (hn : 2 ≤ n) (hs : s ≤ n*n) :
    2*n*G n s+3*s+3+3*((n*n-s+n-1)%n) ≤ 5*(n*n) := by
  let q := n*n-s
  let k := (q+n-1)/n
  have hq : q+s=n*n := by dsimp [q]; omega
  have hG := G_upper hn hs
  change G n s ≤ min (3*k) ((2*n+3*k-3)/2) at hG
  have hkey : 2*G n s+3 ≤ 2*n+3*k := by omega
  have hprod := Nat.mul_le_mul_left n hkey
  rw [Nat.mul_add,Nat.mul_add] at hprod
  have h1 : n*(2*G n s) = 2*n*G n s := by ac_rfl
  have h2 : n*(2*n) = 2*(n*n) := by ac_rfl
  have h3 : n*(3*k) = 3*(n*k) := by ac_rfl
  rw [h1,h2,h3,Nat.mul_comm n 3] at hprod
  have he := Nat.div_add_mod (q+n-1) n
  change n*k+(q+n-1)%n = q+n-1 at he
  change 2*n*G n s+3*s+3+3*((q+n-1)%n) ≤ 5*(n*n)
  omega

/-- A rounding-free finite bound that holds at every density. -/
theorem mask_linear_upper {n s : Nat} (hn : 2 ≤ n) (hs : s ≤ n*n) :
    2*n*G n s+3*s ≤ 5*(n*n) := by
  have h := mask_linear_upper_remainder hn hs
  omega

/-- Uniform one-sided error for G(n,s)=5n/2−3s/(2n)+O(n/log n)
when s≤n²/3. No division of natural numbers occurs in the statement. -/
def HighDensityMaskRate : Prop :=
  ∃ C N : Nat, ∀ n ≥ N, ∀ s, 3*s ≤ n*n →
    2*n*G n s+3*s ≤ 5*(n*n) ∧
    (5*(n*n)-(2*n*G n s+3*s))*logScale n ≤ C*(n*n)

theorem high_density_mask_rate_of_dense (input : DenseHostInput) : HighDensityMaskRate := by
  obtain ⟨C,N,h⟩ := input
  refine ⟨C,max N 2,?_⟩
  intro n hn s h3
  have hs : s ≤ n*n := by omega
  have hup := mask_linear_upper (by omega : 2 ≤ n) hs
  refine ⟨hup,?_⟩
  obtain ⟨B,hB,hlen,hG⟩ := G_spec hs
  have hb := h n (by omega) B hB
  have he : denseNumerator n B.length = 5*(n*n)-3*s := by
    unfold denseNumerator
    omega
  rw [he,hG] at hb
  have hsub : 5*(n*n)-(2*n*G n s+3*s) = (5*(n*n)-3*s)-2*n*G n s := by omega
  rw [hsub,Nat.sub_mul]
  omega

/-- Sequence form of the relative asymptotic in Theorem 8.4. In the range
n²/log n = o(s) and s = o(n²), the excess of 5n²−2nG over 3s is o(s).
Eventual positivity makes the equivalent ratio well-defined. -/
def MaskDeficitLimit : Prop :=
  ∀ s : Nat → Nat,
    (∀ j : Nat, ∃ N : Nat, ∀ n ≥ N, j*s n ≤ n*n) →
    (∀ j : Nat, ∃ N : Nat, ∀ n ≥ N, j*(n*n) ≤ s n*logScale n) →
    ∀ k : Nat, ∃ N : Nat, ∀ n ≥ N,
      0 < s n ∧ 3*s n ≤ 5*(n*n)-2*n*G n (s n) ∧
        k*((5*(n*n)-2*n*G n (s n))-3*s n) ≤ s n

theorem mask_deficit_limit_of_rate (input : HighDensityMaskRate) : MaskDeficitLimit := by
  obtain ⟨C,N,h⟩ := input
  intro s small large k
  obtain ⟨N1,h1⟩ := small 3
  obtain ⟨N2,h2⟩ := large (k*C+1)
  refine ⟨max (max N 2) (max N1 N2),?_⟩
  intro n hn
  obtain ⟨upper,error⟩ := h n (by omega) (s n) (h1 n (by omega))
  have largeN := h2 n (by omega)
  rw [Nat.add_mul,Nat.one_mul] at largeN
  have npos : 0<n := by omega
  have squarepos := Nat.mul_pos npos npos
  have spos : 0 < s n := by
    by_cases hz : s n = 0
    · rw [hz,Nat.zero_mul] at largeN
      omega
    · omega
  refine ⟨spos, by omega, ?_⟩
  have logpos : 0<logScale n := (Nat.le_log2 (by omega : n ≠ 0)).2 (by omega : 2^1 ≤ n)
  apply Nat.le_of_mul_le_mul_right (c := logScale n) _ logpos
  have hsub : 5*(n*n)-2*n*G n (s n)-3*s n = 5*(n*n)-(2*n*G n (s n)+3*s n) := by omega
  rw [hsub,Nat.mul_assoc]
  calc
    _ ≤ k*(C*(n*n)) := Nat.mul_le_mul_left k error
    _ = (k*C)*(n*n) := by ac_rfl
    _ ≤ s n*logScale n := by omega

theorem mask_deficit_limit_of_dense (input : DenseHostInput) : MaskDeficitLimit :=
  mask_deficit_limit_of_rate (high_density_mask_rate_of_dense input)


/-! ## Uniform rectangular asymptotic, conditional on the dense-host bound -/

private theorem gridRows_width_sublist {w n : Nat} (h : w ≤ n) (y m : Nat) :
    (gridRowsFrom w y m).Sublist (gridRowsFrom n y m) := by
  induction m generalizing y with
  | zero => exact .slnil
  | succ m ih =>
    exact (List.Sublist.map _ (List.range_sublist.mpr h)).append (ih (y+1))

theorem rectF_mono_width {w n : Nat} (h : w ≤ n) (m : Nat) :
    rectF w m ≤ rectF n m := hostMaximum_mono (gridRows_width_sublist h 0 m)

private theorem rectangle_in_own_square {w m : Nat} (hw : m ≤ w) :
    (rectanglePoints w m).Sublist (squarePoints w) := by
  have hx : squarePoints w = rectanglePoints w m ++ gridRowsFrom w m (w-m) := by
    simpa [squarePoints, rectanglePoints, Nat.add_sub_of_le hw] using
      append_gridRowsFrom w 0 m (w-m)
  rw [hx]
  exact List.sublist_append_left _ _

/-- Uniformly over all n ≥ m as m tends to infinity, the error in twice
the leading term is O(m/log m). -/
def RectangleRate : Prop :=
  ∃ C N : Nat, ∀ m ≥ N, ∀ n ≥ m,
    2 * rectF n m ≤ min (6*m) (2*n+3*m) ∧
    min (6*m) (2*n+3*m) * logScale m ≤ 2 * rectF n m * logScale m + C*m

theorem rectangle_rate_of_dense_host (input : DenseHostInput) : RectangleRate := by
  obtain ⟨C,N,lower⟩ := input
  refine ⟨2*C,max N 2,?_⟩
  intro m hm n hn
  have hupper := rectF_upper (m := m) (n := n) (by omega)
  refine ⟨by omega,?_⟩
  -- This ceiling preserves the minimum exactly, even for odd m.
  let w := min n ((3*m+1)/2)
  have hmw : m ≤ w := by simp only [w]; omega
  have hwn : w ≤ n := Nat.min_le_left _ _
  have hw2 : w ≤ 2*m := by simp only [w]; omega
  have hwp : 0 < w := by omega
  have htarget : min (6*m) (2*n+3*m) = min (6*m) (2*w+3*m) := by
    simp only [w]
    omega
  let T := min (6*m) (2*w+3*m)
  have L := lower w (by omega) (rectanglePoints w m) (rectangle_in_own_square hmw)
  rw [length_rectanglePoints] at L
  have hden : denseNumerator w (m*w) = w*T := by
    unfold denseNumerator T
    rw [←Nat.mul_min_mul_left w (6*m) (2*w+3*m), Nat.mul_add]
    congr 1 <;> ac_rfl
  have Lw : T*logScale w ≤ (2*rectF w m)*logScale w+C*w := by
    apply Nat.le_of_mul_le_mul_left (c := w) _ hwp
    rw [hden] at L
    change w*T*logScale w ≤ 2*w*rectF w m*logScale w + C*(w*w) at L
    calc
      w*(T*logScale w) = w*T*logScale w := by ac_rfl
      _ ≤ 2*w*rectF w m*logScale w + C*(w*w) := L
      _ = w*((2*rectF w m)*logScale w+C*w) := by rw [Nat.mul_add]; ac_rfl
  have hlog : logScale m ≤ logScale w := by
    apply (Nat.le_log2 (by omega : w ≠ 0)).mpr
    exact Nat.le_trans (Nat.log2_self_le (by omega : m ≠ 0)) hmw
  have hwgap : (T-2*rectF w m)*logScale w ≤ C*w := by rw [Nat.sub_mul]; omega
  have htransfer :=
    Nat.le_trans (Nat.mul_le_mul_left (T-2*rectF w m) hlog) hwgap
  have hwerror := Nat.mul_le_mul_left C hw2
  have hsubset := Nat.mul_le_mul_right (logScale m)
    (Nat.mul_le_mul_left 2 (rectF_mono_width hwn m))
  rw [htarget]
  change T*logScale m ≤ 2*rectF n m*logScale m + (2*C)*m
  rw [Nat.sub_mul] at htransfer
  have he : (2*C)*m = C*(2*m) := by ac_rfl
  omega


/-! ## Exact reduced-residue averaging in the height shell -/
namespace CollinearShell

/-- Integers k in [1,h) coprime to h, in increasing order. -/
def reduced (h : Nat) : List Nat :=
  (List.range' 1 (h-1)).filter (fun k => Nat.gcd k h == 1)

private theorem reverse_interval {h : Nat} (hh : 1 ≤ h) :
    (List.range' 1 (h-1)).reverse = (List.range' 1 (h-1)).map (fun k => h-k) := by
  rw [List.reverse_range',List.range'_eq_map_range]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i hi
  simp at hi
  omega

private theorem reduced_reflection {h : Nat} (hh : 1 ≤ h) :
    (reduced h).reverse = (reduced h).map (fun k => h-k) := by
  unfold reduced
  rw [← List.filter_reverse, reverse_interval hh, List.filter_map]
  congr 1
  apply List.filter_congr
  intro k hk
  have hkh : k ≤ h := by simp at hk; omega
  simp only [Function.comp_apply]

  rw [Nat.gcd_self_sub_left hkh]

private theorem complement_sum {h : Nat} (ks : List Nat) (bound : ∀ k ∈ ks, k ≤ h) :
    ks.sum + (ks.map (fun k => h-k)).sum = h * ks.length := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hhead := bound k (by simp)
    have htail := ih (fun t ht => bound t (List.mem_cons_of_mem _ ht))
    simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Pairing k with h−k gives the exact mean h/2, including h=2. -/
theorem reduced_mean {h : Nat} (hh : 1 ≤ h) :
    2*(reduced h).sum = h*(reduced h).length := by
  have hb : ∀ k ∈ reduced h, k ≤ h := by
    intro k hk
    have hm := (List.mem_filter.mp hk).1
    simp at hm
    omega
  have he := complement_sum (reduced h) hb
  rw [← reduced_reflection hh,List.sum_reverse_nat] at he
  omega

private theorem sum_affine (ks : List Nat) (n t : Int) :
    (ks.map (fun k : Nat => n-(k : Int)*t)).sum = (ks.length : Int)*n - (ks.sum : Int)*t := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_succ]
    rw [ih]
    grind

private theorem sum_factor {α : Type} (ts : List α) (f : α → Int) (z : Int) :
    (ts.map (fun t => z*f t)).sum = z*(ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih, Int.mul_add]

private theorem average_step {h : Nat} (hh : 1 ≤ h) (n t w : Int) :
    ((reduced h).map (fun k : Nat => 4*w*(n-(k : Int)*t))).sum =
      2*((reduced h).length : Int)*(w*(2*n-(h : Int)*t)) := by
  have hm := congrArg Int.ofNat (reduced_mean hh)
  change ((2*(reduced h).sum : Nat) : Int) = ((h*(reduced h).length : Nat) : Int) at hm
  simp only [Int.natCast_mul] at hm
  change 2*((reduced h).sum : Int) = (h : Int)*((reduced h).length : Int) at hm
  rw [sum_factor, sum_affine]
  calc 4*w*((↑(reduced h).length)*n - (↑(reduced h).sum)*t) =
      2*w*(2*(↑(reduced h).length)*n - (2*(↑(reduced h).sum))*t) := by grind
    _ = _ := by rw [hm]; grind

/-- Interior choices times translations in the coordinate of maximum slope. -/
def intervalWeight (n h t : Nat) : Int :=
  ((((t-1)*(t-2))/2 : Nat) : Int)*((n : Int) - (h : Int)*(t : Int))

/-- The placement sum over primitive directions and extreme-point spans. -/
def byDirection (n h : Nat) : Int :=
  ((List.range' 1 (n/h)).map (fun t =>
    ((reduced h).map (fun k : Nat => 4*intervalWeight n h t*((n : Int)-(k : Int)*(t : Int)))).sum)).sum

/-- Exact reduction of the placement sum to the single totient-weighted sum
in Section 7. The geometric enumeration uses four orientations when h ≥ 2. -/
theorem exact_shell {n h : Nat} (hh : 2 ≤ h) :
    byDirection n h = 2*((reduced h).length : Int)*
      ((List.range' 1 (n/h)).map (fun t => intervalWeight n h t*(2*(n : Int)-(h : Int)*(t : Int)))).sum := by
  unfold byDirection
  rw [← sum_factor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact average_step (by omega) _ _ _

end CollinearShell


/-! ## Section 7. The random deletion statistic

All collinear four-subsets are enumerated in their ambient list order.
The finite deletion sandwich is proved below. The limits in probability are
specified for a supplied family of laws for the manuscript's matchings.
-/
namespace PackingLaw

def CollinearBlock : List GridPoint → Prop
  | [p,q,r,s] => FourDistinct p q r s ∧ Collinear p q r s
  | _ => False

noncomputable def blocks (A : List GridPoint) : List (List GridPoint) := by
  classical
  exact (selections A).filter (fun b => decide (CollinearBlock b))

theorem mem_blocks {A b : List GridPoint} : b ∈ blocks A ↔ b.Sublist A ∧ CollinearBlock b := by
  classical
  simp [blocks, mem_selections_iff]

private theorem nonempty_blocks (A : List GridPoint) : ∀ b ∈ blocks A, b ≠ [] := by
  rintro _ hb rfl
  exact (mem_blocks.mp hb).2

private def Feasible (qs : List (List GridPoint)) (k : Nat) : Prop :=
  ∃ hits : List GridPoint, Deletion.HitsAll qs hits ∧ hits.length ≤ k

/-- Minimum number of sites meeting every collinear quadruple in A. Each
effective hit is a point of A because all the quadruples are sublists of A. -/
noncomputable def deletionNumber (A : List GridPoint) : Nat := by
  classical
  let qs := blocks A
  exact leastAmong (fun k => decide (Feasible qs k)) id qs.length (List.range qs.length)

theorem deletion_sandwich (A : List GridPoint) :
    (blocks A).length - Deletion.intersectingPairs (blocks A) ≤ deletionNumber A ∧
    deletionNumber A ≤ (blocks A).length := by
  classical
  let qs := blocks A
  change qs.length - Deletion.intersectingPairs qs ≤
    leastAmong (fun k => decide (Feasible qs k)) id qs.length (List.range qs.length) ∧ _
  constructor
  · apply le_leastAmong (by omega)
    intro k _ hk
    obtain ⟨hits, hh, hlen⟩ := of_decide_eq_true hk
    exact Nat.le_trans (Deletion.hitting_lower qs hits hh) hlen
  · generalize he : List.range qs.length = candidates
    change leastAmong _ _ qs.length (List.range qs.length) ≤ qs.length
    rw [he]
    clear he
    induction candidates with
    | nil => exact Nat.le_refl _
    | cons a t ih =>
      simp only [leastAmong]
      split
      next => exact Nat.le_trans (Nat.min_le_right _ _) ih
      next => exact ih

theorem deletion_le_hits (A hits : List GridPoint) (hh : Deletion.HitsAll (blocks A) hits) :
    deletionNumber A ≤ hits.length := by
  classical
  by_cases h : hits.length < (blocks A).length
  · exact leastAmong_le (a := hits.length) (List.mem_range.mpr h)
      (decide_eq_true (show Feasible (blocks A) hits.length from ⟨hits,hh,Nat.le_refl _⟩))
  · have := (deletion_sandwich A).2
    omega

theorem deletion_attained (A : List GridPoint) :
    ∃ hits : List GridPoint, Deletion.HitsAll (blocks A) hits ∧ hits.length = deletionNumber A := by
  classical
  obtain ⟨h,_,hok,heq⟩ | heq := leastAmong_attains_or_top
      (fun k => decide (Feasible (blocks A) k)) id (blocks A).length
      (List.range (blocks A).length)
  · obtain ⟨hits,hh,hlen⟩ := of_decide_eq_true hok
    have hmin := deletion_le_hits A hits hh
    change h = deletionNumber A at heq
    exact ⟨hits,hh,by omega⟩
  · obtain ⟨hits,hh,hlen⟩ := Deletion.hitting_upper (blocks A) (nonempty_blocks A)
    have hmin := deletion_le_hits A hits hh
    change deletionNumber A = (blocks A).length at heq
    exact ⟨hits,hh,by omega⟩

/-- A rational sequence tending to pi, given by pairs of terms of the
Gregory–Leibniz series. The pi identification is the classical series formula. -/
def piPartial : Nat → Rat
  | 0 => 0
  | k+1 => piPartial k + 4 * (1/(4*(k : Rat)+1) - 1/(4*(k : Rat)+3))

def collinearConstant (n : Nat) : Rat := 7 / (10*(piPartial (n+1))^2)

private def natFactorial : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*natFactorial j

/-- Partial sums of exp(k). Their supremum is used only to specify the
paper's natural-log cutoff exactly, including the floor function. -/
def expPartial (k : Nat) : Nat → Rat
  | 0 => 1
  | j+1 => expPartial k j + (k : Rat)^(j+1) / (natFactorial (j+1) : Rat)

def PaperCutoff (R : Nat → Nat) : Prop := ∀ n ≥ 2,
  (∀ j, expPartial (100000*R n) j ≤ (n : Rat)) ∧
  ¬ (∀ j, expPartial (100000*(R n+1)) j ≤ (n : Rat))

/-- Cumulative layers are stored in grid order. -/
structure Outcome (n : Nat) where
  first : List GridPoint
  firstTwo : List GridPoint
  allThree : List GridPoint
  firstIncluded : first.Sublist firstTwo
  secondIncluded : firstTwo.Sublist allThree
  inGrid : allThree.Sublist (squarePoints n)
  nodup : allThree.Nodup

/-- At precision j each ticket has equal mass. Convergent event frequencies
can represent irrational probabilities. The outer asymptotic parameter n is
independent of this inner approximation of each finite law. -/
structure Law (n : Nat) where
  tickets : Nat → List (Outcome n)
  nonempty : ∀ j, (tickets j).length > 0
  cauchy : ∀ test : Outcome n → Bool, ∀ k : Nat, k > 0 → ∃ J, ∀ i ≥ J, ∀ j ≥ J,
    let a := ((tickets i).filter test).length
    let b := ((tickets j).filter test).length
    k*a*(tickets j).length ≤ k*b*(tickets i).length + (tickets i).length*(tickets j).length

noncomputable def badCount {n} (L : Law n) (P : Outcome n → Prop) (j : Nat) : Nat := by
  classical
  exact ((L.tickets j).filter (fun o => decide (¬ P o))).length

def WithHighProbability (L : (n : Nat) → Law n) (P : (n : Nat) → Outcome n → Prop) : Prop :=
  ∀ k : Nat, k > 0 → ∃ N, ∀ n ≥ N, ∃ J, ∀ j ≥ J,
    k*badCount (L n) (P n) j ≤ ((L n).tickets j).length

private theorem whp_mono_on {L : (n : Nat) → Law n} {P Q : (n : Nat) → Outcome n → Prop}
    (h : WithHighProbability L P) (himp : ∀ n j o, o ∈ (L n).tickets j → P n o → Q n o) : WithHighProbability L Q := by
  classical
  intro k hk
  obtain ⟨N,hN⟩ := h k hk
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨J,hJ⟩ := hN n hn
  refine ⟨J,?_⟩
  intro j hj
  have hsub : badCount (L n) (Q n) j ≤ badCount (L n) (P n) j := by
    unfold badCount
    apply List.Sublist.length_le
    apply List.sublist_filter_iff.mpr
    refine ⟨((L n).tickets j).filter (fun o => decide (¬ Q n o)),List.filter_sublist,?_⟩
    symm
    apply List.filter_eq_self.mpr
    intro o ho
    exact decide_eq_true (fun hp => (of_decide_eq_true (List.mem_filter.mp ho).2) (himp n j o (List.mem_filter.mp ho).1 hp))
  exact Nat.le_trans (Nat.mul_le_mul_left k hsub) (hJ j hj)

/-- Comparing the scaled deletions to the rational sequence fixes precisely
the constants 7/(10 pi²) for S₁ and 56/(5 pi²) for S₁ ∪ S₂. -/
def InWindow (R : Nat → Nat) (n mult : Nat) (eps : Rat) (d : Nat) : Prop :=
  let center := (mult : Rat)*collinearConstant n*(n : Rat)
  let value := (R n : Rat)*(d : Rat)
  center - eps*(n : Rat) ≤ value ∧ value ≤ center + eps*(n : Rat)

def DeletionLimits (L : (n : Nat) → Law n) (R : Nat → Nat) : Prop :=
  ∀ eps : Rat, eps > 0 → WithHighProbability L (fun n o =>
    InWindow R n 1 eps (deletionNumber o.first) ∧
    InWindow R n 16 eps (deletionNumber o.firstTwo))

/-- This stronger event demands concentration of both endpoints of the
finite deletion sandwich. Establishing it for the manuscript's generation
law requires the spread, shell-count and second-moment estimates. -/
def CountLimits (L : (n : Nat) → Law n) (R : Nat → Nat) : Prop :=
  ∀ eps : Rat, eps > 0 → WithHighProbability L (fun n o =>
    ∀ A mult, (A = o.first ∧ mult = 1 ∨ A = o.firstTwo ∧ mult = 16) →
      let qs := blocks A
      InWindow R n mult eps (qs.length - Deletion.intersectingPairs qs) ∧
      InWindow R n mult eps qs.length)

theorem deletion_limits_of_count_limits {L : (n : Nat) → Law n} {R : Nat → Nat}
    (h : CountLimits L R) : DeletionLimits L R := by
  intro eps heps
  apply whp_mono_on (h eps heps)
  intro n _ o _ ho
  have hs (A : List GridPoint) (mult : Nat)
      (hA : A = o.first ∧ mult = 1 ∨ A = o.firstTwo ∧ mult = 16) :
      InWindow R n mult eps (deletionNumber A) := by
    obtain ⟨hlo,hhi⟩ := deletion_sandwich A
    obtain ⟨lh,uh⟩ := ho A mult hA
    have lower : ((blocks A).length - Deletion.intersectingPairs (blocks A) : Nat) ≤
        deletionNumber A := hlo
    unfold InWindow at *
    constructor
    · exact Rat.le_trans lh.1 (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr lower) Rat.natCast_nonneg)
    · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hhi) Rat.natCast_nonneg) uh.2
  exact ⟨hs _ _ (Or.inl ⟨rfl,rfl⟩), hs _ _ (Or.inr ⟨rfl,rfl⟩)⟩

private theorem collinearBlock_has_omission {A b : List GridPoint}
    (hadm : IsAdmissible A) (hb : CollinearBlock b) : ∃ p ∈ b, p ∉ A := by
  classical
  apply Classical.byContradiction
  intro h
  have hm : ∀ p ∈ b, p ∈ A := by
    intro p hp
    by_cases ha : p ∈ A
    · exact ha
    · exact False.elim (h ⟨p,hp,ha⟩)
  match b with
  | [p,q,r,s] =>
    exact hadm.2 p (hm _ (by simp)) q (hm _ (by simp)) r (hm _ (by simp)) s (hm _ (by simp))
      ((forbidden_iff_geometry p q r s).2 ⟨hb.1,Or.inl hb.2⟩)
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => exact hb

/-- Each admissible subset omits at least D(T) sites of the whole outcome. -/
theorem admissible_size_plus_deletion {T full A : List GridPoint}
    (hT : T.Sublist full) (hA : A.Sublist full) (hadm : IsAdmissible A) :
    A.length + deletionNumber T ≤ full.length := by
  classical
  let keep : GridPoint → Bool := fun p => decide (p ∈ A)
  let hits := full.filter (fun p => ! keep p)
  have hcov : Deletion.HitsAll (blocks T) hits := by
    intro b hb
    obtain ⟨p,hp,hnot⟩ := collinearBlock_has_omission hadm (mem_blocks.mp hb).2
    refine ⟨p,hp,List.mem_filter.mpr ⟨hT.subset ((mem_blocks.mp hb).1.subset hp),?_⟩⟩
    simp [keep,hnot]
  have left := (hA.filter keep).length_le
  have hkeep : A.filter keep = A := List.filter_eq_self.mpr (by simp [keep])
  rw [hkeep] at left
  have right := deletion_le_hits T hits hcov
  have total := List.length_eq_countP_add_countP keep (l := full)
  simp only [List.countP_eq_length_filter] at total
  change deletionNumber T ≤ (full.filter (fun p => !keep p)).length at right
  have he : (fun p => decide (¬ keep p = true)) = (fun p => ! keep p) := by
    funext p
    cases keep p <;> decide
  rw [he] at total
  omega

def TypicalSizeBound (L : (n : Nat) → Law n) (R : Nat → Nat) : Prop :=
  ∀ eps : Rat, eps > 0 → WithHighProbability L (fun n o =>
    ∀ A, A.Sublist o.allThree → IsAdmissible A →
      (R n : Rat)*(A.length : Rat) + 16*collinearConstant n*(n : Rat) ≤
        (R n : Rat)*(((5*n-3)/2 : Nat) : Rat) + eps*(n : Rat))

/-- The horizontal chord estimate only has to hold on sampled outcomes. -/
def UnionSizeCap (L : (n : Nat) → Law n) : Prop :=
  ∀ n j o, o ∈ (L n).tickets j → o.allThree.length ≤ (5*n-3)/2

theorem typical_size_of_deletion_limits {L : (n : Nat) → Law n} {R : Nat → Nat}
    (h : DeletionLimits L R) (hcap : UnionSizeCap L) : TypicalSizeBound L R := by
  intro eps heps
  apply whp_mono_on (h eps heps)
  intro n j o ho hlimits A hA hadm
  have hsz := Nat.le_trans (admissible_size_plus_deletion o.secondIncluded hA hadm) (hcap n j o ho)
  have hm := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hsz)
    (Rat.natCast_nonneg (a := R n))
  have hlo := hlimits.2.1
  change 16*collinearConstant n*(n : Rat)-eps*(n : Rat) ≤
    (R n : Rat)*(deletionNumber o.firstTwo : Rat) at hlo
  rw [Rat.natCast_add, Rat.mul_add] at hm
  grind

/-- Section 7.1 for a supplied law of the manuscript's generation algorithm.
The construction of that law and the asymptotic count estimates are inputs. -/
def SectionSevenClaim (L : (n : Nat) → Law n) (R : Nat → Nat) : Prop :=
  PaperCutoff R ∧ DeletionLimits L R ∧ TypicalSizeBound L R

theorem section_seven_of_counts {L : (n : Nat) → Law n} {R : Nat → Nat}
    (hr : PaperCutoff R) (hcounts : CountLimits L R) (hcap : UnionSizeCap L) :
    SectionSevenClaim L R :=
  let hd := deletion_limits_of_count_limits hcounts
  ⟨hr,hd,typical_size_of_deletion_limits hd hcap⟩

end PackingLaw


end NoFourCircle

namespace NoFourCircle
/-! ## One round of the typed matching procedure (Section 2)

Condition on the hypergraph at the start of the round. The cylinder below
specifies which edge proposals and vertex-heads decisions have to occur to
accept the due targets and preserve the rest. Free coordinates are summed
out. Probabilities are rational; the polynomial identities also make sense
for formal weights outside the unit interval. -/

namespace Nibble

def product : List Rat → Rat
  | [] => 1
  | x :: xs => x * product xs

private theorem sumAppend (a b : List Rat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp [Rat.zero_add]
  | cons x a ih => simp [ih,Rat.add_assoc]

structure Coin where
  heads : Rat
  required : Option Bool

def allows : Option Bool → Bool → Bool
  | none, _ => true
  | some b, v => b == v

/-- Sum the probabilities over leaves of the independent Bernoulli tree. -/
def cylinder : List Coin → Rat
  | [] => 1
  | a :: as =>
    (if allows a.required true then a.heads * cylinder as else 0) +
    (if allows a.required false then (1-a.heads) * cylinder as else 0)

theorem cylinder_cons (a : Coin) (as : List Coin) :
    cylinder (a::as) = (match a.required with
      | none => 1 | some true => a.heads | some false => 1-a.heads) * cylinder as := by
  cases a with
  | mk q req =>
    cases req with
    | none => simp [cylinder,allows]; grind only
    | some b => cases b <;> simp [cylinder,allows,Rat.add_zero,Rat.zero_add]

theorem cylinder_append (a b : List Coin) :
    cylinder (a++b) = cylinder a * cylinder b := by
  induction a with
  | nil => simp [cylinder]
  | cons c a ih =>
    rw [List.cons_append,cylinder_cons,cylinder_cons,ih,Rat.mul_assoc]

private theorem ratPowerAdd (p : Rat) (i j : Nat) : p^(i+j) = p^i*p^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

/-- One potential proposal. Contacts count its vertices in the remaining
target set U. Due proposals must have at least one contact. -/
structure Proposal where
  contacts : Nat
  due : Bool
  touches_of_due : due = true → 0 < contacts

def Proposal.trial (p : Rat) (e : Proposal) : Coin :=
  ⟨p, if e.due then some true else if e.contacts=0 then none else some false⟩

def Proposal.correction (e : Proposal) : Nat := (if e.due then 1 else 0)+(e.contacts-1)

private theorem term_correction (p : Rat) (e : Proposal) :
    (match (e.trial p).required with
     | none => 1 | some true => p | some false => 1-p) * (1-p)^e.correction =
       p^(if e.due then 1 else 0) * (1-p)^e.contacts := by
  cases e with
  | mk k isDue h =>
    cases isDue <;> cases k <;> simp_all [Proposal.trial,Proposal.correction,Rat.pow_succ]
    all_goals grind only

theorem proposal_cylinder (p : Rat) (edges : List Proposal) :
    cylinder (edges.map (Proposal.trial p)) * (1-p)^(edges.map Proposal.correction).sum =
    p^(edges.countP Proposal.due) * (1-p)^(edges.map Proposal.contacts).sum := by
  induction edges with
  | nil => simp [cylinder]
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    rw [cylinder_cons,ratPowerAdd,ratPowerAdd,ratPowerAdd]
    have term := term_correction p e
    change (match (e.trial p).required with
      | none => 1 | some true => p | some false => 1-p) * _ = _ at term
    have same : (e.trial p).heads = p := rfl
    rw [same]
    grind only

private theorem cube_heads {V : Type} (vs : List V) (c : V → Rat) :
    cylinder (vs.map fun v => ⟨c v,some true⟩) = product (vs.map c) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.map_cons,cylinder_cons,List.map_cons,product,ih]

private theorem split_vertex_product {V : Type} (p : Rat) (vs : List V)
    (c : V → Rat) (d : V → Nat) :
    product (vs.map (fun v => c v*(1-p)^d v)) = product (vs.map c)*(1-p)^(vs.map d).sum := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons,List.sum_cons,product,ratPowerAdd]
    rw [ih]; grind only

private theorem sumMapAdd {α : Type} (xs : List α) (a b : α → Nat) :
    (xs.map (fun v => a v+b v)).sum = (xs.map a).sum+(xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem sumIndicator {α : Type} (xs : List α) (inc : α → Bool) :
    (xs.map (fun x => if inc x then 1 else 0)).sum = xs.countP inc := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
    cases inc x <;> simp <;> omega

/-- Double counting the incidence pairs (edge, target vertex). -/
private theorem incidenceSwap {A B : Type} (as : List A) (bs : List B) (inc : A → B → Bool) :
    (as.map (fun a => bs.countP (inc a))).sum =
      (bs.map (fun b => as.countP (fun a => inc a b))).sum := by
  induction as with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.countP_nil]
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.zero_add]
      exact ih
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.countP_cons]
    rw [sumMapAdd]
    rw [sumIndicator]
    omega

abbrev contacts (G : FiniteTypedHypergraph) (U : List G.Vertex) (e : G.Edge) : Nat :=
  U.countP (fun v => decide (v ∈ G.verticesOf e))

def graphProposals (G : FiniteTypedHypergraph) (U : List G.Vertex) (due : G.Edge → Bool)
    (hd : ∀ e, due e = true → 0 < contacts G U e) : List Proposal :=
  (List.finRange G.edgeCount).map (fun e => ⟨contacts G U e,due e,hd e⟩)

private theorem sumPenalty (es : List Proposal) :
    (es.map Proposal.correction).sum = es.countP Proposal.due + (es.map (fun e => e.contacts-1)).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,List.countP_cons,ih,Proposal.correction]
    cases e.due <;> simp <;> omega

/-- Exact target-assignment probability before the degree check, equation
(2.5) in its division-free form. The product on the right uses each
vertex's marginal survival q(v)=heads(v)(1-p)^degree(v). U enumerates the
surviving target vertices once each; the displayed identity is valid even
for repeated rows in the incidence array. -/
theorem graph_target_probability (G : FiniteTypedHypergraph) (p : Rat)
    (U : List G.Vertex) (due : G.Edge → Bool) (heads : G.Vertex → Rat)
    (hd : ∀ e, due e = true → 0 < contacts G U e) :
    let es := graphProposals G U due hd
    let numDue := es.countP Proposal.due
    let excess := (es.map (fun e => e.contacts-1)).sum
    cylinder (es.map (Proposal.trial p) ++ U.map (fun v => ⟨heads v,some true⟩)) *
        (1-p)^(numDue+excess) =
      p^numDue * product (U.map (fun v => heads v*(1-p)^(G.degree v))) := by
  dsimp only
  let es := graphProposals G U due hd
  change cylinder (es.map _ ++ _) * (1-p)^(_+_) = p^_ * _
  rw [←sumPenalty,cylinder_append,cube_heads,split_vertex_product]
  have eqDeg : (es.map Proposal.contacts).sum = (U.map G.degree).sum := by
    simpa [es,graphProposals,FiniteTypedHypergraph.degree,List.map_map,Function.comp_def] using
      incidenceSwap (List.finRange G.edgeCount) U (fun e v => decide (v ∈ G.verticesOf e))
  have law := proposal_cylinder p es
  rw [eqDeg] at law
  grind only

/-- Number of unordered pairs of positions in a list of length k. -/
def pairCount : Nat → Nat
  | 0 => 0
  | k+1 => k+pairCount k

theorem twice_pair_count (k : Nat) : 2*pairCount k = k*(k-1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [pairCount,Nat.succ_sub_one] at ih ⊢
      grind only

def overlapExcess (G : FiniteTypedHypergraph) (U : List G.Vertex) : Nat :=
  ((List.finRange G.edgeCount).map (fun e => contacts G U e - 1)).sum

private theorem sumBoundBy {α : Type} (xs : List α) (a b : α → Nat)
    (hab : ∀ x ∈ xs, a x ≤ b x) : (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := hab x (by simp)
    have hxs := ih (fun y hy => hab y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem sumBoundConst {α : Type} (xs : List α) (a : α → Nat) (c : Nat)
    (hab : ∀ x ∈ xs, a x ≤ c) : (xs.map a).sum ≤ xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hab x (by simp)
    have hxs := ih (fun y hy => hab y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem countOff {α : Type} (xs : List α) :
    xs.countP (fun _ => false) = 0 := by induction xs <;> simp_all

private theorem countByMembership (G : FiniteTypedHypergraph) (U : List G.Vertex)
    (x : G.Vertex) (e : G.Edge) :
    U.countP (fun y => decide (x ∈ G.verticesOf e ∧ y ∈ G.verticesOf e)) =
        if x ∈ G.verticesOf e then contacts G U e else 0 := by
  by_cases hx : x ∈ G.verticesOf e <;> simp [hx,contacts,countOff]

/-- Finite codegree budget for the extra exponents in the survival law.
This is E(U) ≤ C binom(|U|,2), for an arbitrary set of vertices U. -/
theorem overlap_excess_le (G : FiniteTypedHypergraph) {C : Nat} (cap : G.CodegreeCap C)
    (U : List G.Vertex) (hU : U.Nodup) : overlapExcess G U ≤ pairCount U.length*C := by
  induction U with
  | nil =>
    simp only [overlapExcess,contacts,List.countP_nil,Nat.zero_sub,List.length_nil,
      pairCount,Nat.zero_mul]
    let allEdges := List.finRange G.edgeCount
    change (allEdges.map (fun _ => 0)).sum ≤ 0
    exact Nat.le_trans (sumBoundConst allEdges (fun _ => 0) 0 (by intros; exact Nat.le_refl _))
      (by simp)
  | cons v vs ih =>
    let edges := List.finRange G.edgeCount
    let patch := fun e => if v ∈ G.verticesOf e then contacts G vs e else 0
    have proj : (edges.map patch).sum = (vs.map (fun u => G.codegree v u)).sum := by
      have trans := incidenceSwap edges vs
        (fun e u => decide (v ∈ G.verticesOf e ∧ u ∈ G.verticesOf e))
      simpa only [patch,countByMembership,FiniteTypedHypergraph.codegree,edges] using trans
    have capAll : (vs.map (fun u => G.codegree v u)).sum ≤ vs.length*C :=
      sumBoundConst vs _ C (by
        intro u hu
        exact cap v u (fun h => (List.nodup_cons.mp hU).1 (h ▸ hu)))
    have step : overlapExcess G (v::vs) ≤ overlapExcess G vs+(edges.map patch).sum := by
      change _ ≤ (edges.map (fun e => contacts G vs e-1)).sum + (edges.map patch).sum
      rw [← sumMapAdd]
      apply sumBoundBy
      intro e _
      unfold contacts patch
      rw [List.countP_cons]
      by_cases hx : v ∈ G.verticesOf e <;> simp [hx] <;> omega
    rw [proj] at step
    have ht := ih (List.nodup_cons.mp hU).2
    simp only [List.length_cons,pairCount,Nat.add_mul]
    omega

/-- Enumerate one round choice for each of s labelled targets. -/
def assignments {α : Type} (rounds : List α) : Nat → List (List α)
  | 0 => [[]]
  | s+1 => rounds.flatMap fun t => (assignments rounds s).map (List.cons t)

private theorem sumScaled {α : Type} (xs : List α) (w : α → Rat) (a : Rat) :
    (xs.map (fun x => a*w x)).sum = a*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs h => simp only [List.map_cons,List.sum_cons,h,Rat.mul_add]

private theorem sumBranches {α : Type} (rounds : List α) (target : List (List α)) (w : α → Rat) :
    ((rounds.flatMap (fun t => target.map (List.cons t))).map (fun xs => product (xs.map w))).sum =
    (rounds.map w).sum * (target.map (fun xs => product (xs.map w))).sum := by
  induction rounds with
  | nil => simp
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.map_append,sumAppend,ih,List.map_map,Function.comp_def,
      List.map_cons,product,List.sum_cons,Rat.add_mul,sumScaled]

/-- Summing the independent per-target assignment weights gives S^s,
including assignments in which several targets are due in the same round. -/
theorem sum_assignment_weights {α : Type} (rounds : List α) (w : α → Rat) (s : Nat) :
    ((assignments rounds s).map (fun xs => product (xs.map w))).sum = (rounds.map w).sum ^ s := by
  induction s with
  | zero => simp [assignments,product,Rat.add_zero]
  | succ s ih =>
    rw [assignments,sumBranches,ih,Rat.pow_succ,Rat.mul_comm]

end Nibble

end NoFourCircle


namespace NoFourCircle
namespace Nibble

/-- Probability that all the vertices of U survive before the stopping
test, marginalized over proposals not meeting U and over coins outside U. -/
def survives (G : FiniteTypedHypergraph) (p : Rat) (U : List G.Vertex)
    (heads : G.Vertex → Rat) : Rat :=
  let es := graphProposals G U (fun _ => false) (by simp)
  cylinder (es.map (Proposal.trial p) ++ U.map (fun v => ⟨heads v,some true⟩))

def marginal (G : FiniteTypedHypergraph) (p : Rat) (heads : G.Vertex → Rat)
    (v : G.Vertex) : Rat := heads v*(1-p)^G.degree v

theorem survival_correction (G : FiniteTypedHypergraph) (p : Rat) (U : List G.Vertex)
    (heads : G.Vertex → Rat) :
    survives G p U heads*(1-p)^overlapExcess G U = product (U.map (marginal G p heads)) := by
  have h := graph_target_probability G p U (fun _ => false) heads (by simp)
  simpa [survives,graphProposals,overlapExcess,marginal,List.countP_map,List.map_map,Function.comp_def,
    countOff,Rat.one_mul] using h

theorem survives_single (G : FiniteTypedHypergraph) (p : Rat) (v : G.Vertex)
    (heads : G.Vertex → Rat) : survives G p [v] heads = marginal G p heads v := by
  have h := survival_correction G p [v] heads
  have cap : G.CodegreeCap G.edgeCount := by
    intro i j _
    have hlen := List.countP_le_length (p := fun e => decide (i ∈ G.verticesOf e ∧ j ∈ G.verticesOf e))
      (l := List.finRange G.edgeCount)
    simpa [FiniteTypedHypergraph.codegree] using hlen
  have hx := overlap_excess_le G cap [v] (by simp)
  have he : overlapExcess G [v] = 0 := by simpa [pairCount] using hx
  simpa [he,product] using h

private theorem cylinder_positive (cs : List Coin)
    (hyp : ∀ a ∈ cs, 0 ≤ a.heads ∧ a.heads ≤ 1) : 0 ≤ cylinder cs := by
  induction cs with
  | nil => simp [cylinder]; grind only
  | cons a cs ih =>
    rw [cylinder_cons]
    apply Rat.mul_nonneg _ (ih (fun b hb => hyp b (List.mem_cons_of_mem _ hb)))
    have ht := hyp a (by simp)
    cases a.required with
    | none => change (0:Rat) ≤ 1; grind only
    | some b => cases b <;> dsimp only <;> grind only

private theorem survival_nonneg (G : FiniteTypedHypergraph) (p : Rat) (U : List G.Vertex)
    (heads : G.Vertex → Rat) (hp : 0 ≤ p ∧ p ≤ 1) (hv : ∀ v, 0 ≤ heads v ∧ heads v ≤ 1) :
    0 ≤ survives G p U heads := by
  unfold survives
  apply cylinder_positive
  intro a ha
  rcases List.mem_append.mp ha with he | he
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp he
    exact hp
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    exact hv v

private theorem powerDown (b : Rat) (lo : 0 ≤ b) (hi : b ≤ 1)
    (k l : Nat) (h : k ≤ l) : b^l ≤ b^k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  induction t with
  | zero => simp; exact Rat.le_refl
  | succ t ih =>
    rw [Nat.add_succ,Rat.pow_succ]
    have hm := Rat.mul_le_mul_of_nonneg_left hi (Rat.pow_nonneg (n := k+t) lo)
    rw [Rat.mul_one] at hm
    exact Rat.le_trans hm (ih (by omega))

private theorem scaledSumBound {α : Type} (xs : List α) (w : α → Rat) (scale cap : Rat)
    (h : ∀ x ∈ xs, w x*scale ≤ cap) : (xs.map w).sum*scale ≤ (xs.length : Rat)*cap := by
  induction xs with
  | nil => simp [Rat.zero_mul]; exact Rat.le_refl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul]
    grind only

def through (G : FiniteTypedHypergraph) (v : G.Vertex) : List G.Edge :=
  (List.finRange G.edgeCount).filter (fun e => decide (v ∈ G.verticesOf e))

/-- Conditional expected post-round degree given the survival of v, summed
over incident edges by the indicator formula for expected cardinality. -/
def conditionalDegree (G : FiniteTypedHypergraph) (p : Rat) (heads : G.Vertex → Rat)
    (v : G.Vertex) : Rat :=
  ((through G v).map (fun e => survives G p (G.verticesOf e) heads)).sum /
    survives G p [v] heads

/-- The degree-control estimate before Freedman's inequality, with the
capacity multiplier cleared. Q is the common product of the marginal
survival probabilities on each edge (as supplied by fixed type slots). -/
theorem conditional_degree_bound (G : FiniteTypedHypergraph) (p : Rat) (heads : G.Vertex → Rat)
    (v : G.Vertex) (r C : Nat) (Q : Rat) (hp : 0 ≤ p ∧ p ≤ 1)
    (hcoins : ∀ w, 0 ≤ heads w ∧ heads w ≤ 1) (hqv : 0 < marginal G p heads v)
    (cap : G.CodegreeCap C) (rank : ∀ e, (G.verticesOf e).length = r)
    (common : ∀ e, product ((G.verticesOf e).map (marginal G p heads)) = Q) :
    conditionalDegree G p heads v * marginal G p heads v * (1-p)^(pairCount r*C) ≤
      (G.degree v : Rat)*Q := by
  unfold conditionalDegree
  rw [survives_single,Rat.div_mul_cancel (by grind only : marginal G p heads v ≠ 0)]
  have total := scaledSumBound (through G v) (fun e => survives G p (G.verticesOf e) heads)
    ((1-p)^(pairCount r*C)) Q (by
      intro e _
      have hx := overlap_excess_le G cap (G.verticesOf e) (G.distinctVertices e)
      rw [rank] at hx
      have hl := powerDown (1-p) (by grind only) (by grind only) _ _ hx
      have hm := Rat.mul_le_mul_of_nonneg_left hl
        (survival_nonneg G p (G.verticesOf e) heads hp hcoins)
      rw [survival_correction,common] at hm
      exact hm)
  simpa [through,FiniteTypedHypergraph.degree,List.countP_eq_length_filter] using total

/-- A single rare independent coordinate. Given previous bits, the two
conditional means can differ by at most c. This is the variance estimate
used before summing the predictable quadratic variation in Section 2. -/
theorem bernoulli_variation (a lo hi c : Rat) (ha : 0 ≤ a ∧ a ≤ 1)
    (hlo : -c ≤ hi-lo) (hhi : hi-lo ≤ c) :
    let m := (1-a)*lo+a*hi
    (1-a)*(lo-m)^2+a*(hi-m)^2 ≤ a*c^2 := by
  dsimp only
  have hvar : (1-a)*(lo-((1-a)*lo+a*hi))^2+a*(hi-((1-a)*lo+a*hi))^2 =
      a*(1-a)*(hi-lo)^2 := by grind only
  rw [hvar]
  have hs := Rat.mul_nonneg (show 0 ≤ c-(hi-lo) by grind only) (show 0 ≤ c+(hi-lo) by grind only)
  have hmul := Rat.mul_le_mul_of_nonneg_left (show (hi-lo)^2 ≤ c^2 by grind only) ha.1
  have xs : 0 ≤ (hi-lo)^2 := by
    by_cases h : 0 ≤ hi-lo
    · exact Rat.pow_nonneg h
    · have h' : 0 ≤ lo-hi := by grind only
      have hh := Rat.pow_nonneg (n := 2) h'
      grind only
  have hscale := Rat.mul_nonneg (Rat.mul_nonneg ha.1 ha.1) xs
  grind only

end Nibble

end NoFourCircle


namespace NoFourCircle
/-! ## Successive conditioning and summation over prescribed rounds -/
namespace Nibble

/-- A substochastic transition records histories that obey both the
target assignment and the degree check. Children corresponding to
discarded histories do not contribute. Bounds are uniform in the parent. -/
structure RestrictedRound (State : Type) where
  children : State → List (Rat × State)
  nonnegative : ∀ x atom, atom ∈ children x → 0 ≤ atom.1
  lower : Rat
  upper : Rat
  bounds : ∀ x, lower ≤ ((children x).map Prod.fst).sum ∧
    ((children x).map Prod.fst).sum ≤ upper
  lowerNonneg : 0 ≤ lower
  upperLeOne : upper ≤ 1

/-- The probability that all remaining restrictions are met. -/
def pathMass {State : Type} : List (RestrictedRound State) → State → Rat
  | [], _ => 1
  | r :: rs, x => ((r.children x).map (fun atom => atom.1*pathMass rs atom.2)).sum

private theorem finite_sum_bounds {α : Type} (xs : List (Rat × α)) (val : α → Rat) (l u : Rat)
    (nonneg : ∀ atom ∈ xs, 0 ≤ atom.1)
    (inside : ∀ atom ∈ xs, l ≤ val atom.2 ∧ val atom.2 ≤ u) :
    (xs.map Prod.fst).sum*l ≤ (xs.map (fun a => a.1*val a.2)).sum ∧
    (xs.map (fun a => a.1*val a.2)).sum ≤ (xs.map Prod.fst).sum*u := by
  induction xs with
  | nil => simp [Rat.zero_mul]; exact Rat.le_refl
  | cons a xs ih =>
    obtain ⟨lb,ub⟩ := ih (fun v hv => nonneg v (List.mem_cons_of_mem _ hv))
      (fun v hv => inside v (List.mem_cons_of_mem _ hv))
    have ha := nonneg a (by simp)
    have hl := Rat.mul_le_mul_of_nonneg_left (inside a (by simp)).1 ha
    have hu := Rat.mul_le_mul_of_nonneg_left (inside a (by simp)).2 ha
    simp only [List.map_cons,List.sum_cons,Rat.add_mul]
    grind only

private theorem productNonnegative (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ product xs := by
  induction xs with
  | nil => change (0:Rat) ≤ 1; grind only
  | cons x xs ih =>
    exact Rat.mul_nonneg (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Chain rule with uniform conditional errors for an arbitrary number
of rounds and an adaptive history-dependent transition kernel. -/
theorem adaptive_path_envelope {State : Type} (rounds : List (RestrictedRound State)) (x : State) :
    product (rounds.map RestrictedRound.lower) ≤ pathMass rounds x ∧
    pathMass rounds x ≤ product (rounds.map RestrictedRound.upper) := by
  induction rounds generalizing x with
  | nil => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons r rs ih =>
    let l := product (rs.map RestrictedRound.lower)
    let u := product (rs.map RestrictedRound.upper)
    obtain ⟨low,high⟩ := finite_sum_bounds (r.children x) (pathMass rs) l u (r.nonnegative x)
      (fun a _ => ih a.2)
    have l0 : 0 ≤ l := productNonnegative _ (by
      intro a ha; obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha; exact s.lowerNonneg)
    have u0 : 0 ≤ u := productNonnegative _ (by
      intro a ha; obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
      exact Rat.le_trans s.lowerNonneg (Rat.le_trans (s.bounds x).1 (s.bounds x).2))
    exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (r.bounds x).1 l0) low,
      Rat.le_trans high (Rat.mul_le_mul_of_nonneg_right (r.bounds x).2 u0)⟩

/-- If stopping has unconditional conditional-on-history mass at most
fail and the pre-check assignment has mass at least base>0, imposing the
check loses at most fail/base in relative probability. -/
theorem degree_check_relative (assigned stopped assignedAndStopped base fail : Rat)
    (hbase : 0<base) (hgood : base ≤ assigned) (hfail : stopped ≤ fail)
    (hsub : assignedAndStopped ≤ stopped) (hzero : 0 ≤ assignedAndStopped) :
    (1-fail/base)*assigned ≤ assigned-assignedAndStopped ∧ assigned-assignedAndStopped ≤ assigned := by
  have hf : 0 ≤ fail := Rat.le_trans hzero (Rat.le_trans hsub hfail)
  have hratio : 0 ≤ fail/base := by
    rw [Rat.div_def]; exact Rat.mul_nonneg hf (Rat.le_of_lt (Rat.inv_pos.mpr hbase))
  have hscale := Rat.mul_le_mul_of_nonneg_left hgood hratio
  rw [Rat.div_mul_cancel (by grind only)] at hscale
  grind only

private theorem bounded_by_scaled_sum {α : Type} (xs : List α) (f w : α → Rat) (l u : Rat)
    (h : ∀ x ∈ xs, l*w x ≤ f x ∧ f x ≤ u*w x) :
    l*(xs.map w).sum ≤ (xs.map f).sum ∧ (xs.map f).sum ≤ u*(xs.map w).sum := by
  induction xs with
  | nil => simp [Rat.mul_zero]; exact Rat.le_refl
  | cons a xs ih =>
    obtain ⟨hl,hu⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨al,au⟩ := h a (by simp)
    simp only [List.map_cons,List.sum_cons,Rat.mul_add]
    grind only

/-- Relative errors remain uniform when the disjoint round assignments
are summed. No independence between accepted edges is assumed. -/
theorem assignment_envelope {α : Type} (rounds : List α) (w : α → Rat) (s : Nat)
    (actual : List α → Rat) (l u : Rat) (h : ∀ a ∈ assignments rounds s,
      l*product (a.map w) ≤ actual a ∧ actual a ≤ u*product (a.map w)) :
    l*(rounds.map w).sum^s ≤ ((assignments rounds s).map actual).sum ∧
    ((assignments rounds s).map actual).sum ≤ u*(rounds.map w).sum^s := by
  have hh := bounded_by_scaled_sum (assignments rounds s) actual (fun a => product (a.map w)) l u h
  rwa [sum_assignment_weights] at hh

end Nibble

end NoFourCircle


namespace NoFourCircle
/-! ### Accumulation of overlap corrections when the rank and target count vary -/
namespace Nibble

/-- Bernoulli's inequality for a rational per-round proposal probability. -/
theorem power_survival_lower (p : Rat) (hp : 0 ≤ p ∧ p ≤ 1) (k : Nat) :
    1-(k : Rat)*p ≤ (1-p)^k := by
  induction k with
  | zero => simp [Rat.zero_mul]; grind only
  | succ k ih =>
    rw [Rat.pow_succ]
    have h := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1-p by grind only)
    have sq := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) hp.1) hp.1
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    grind only

structure CorrectionRound where
  prob : Rat
  multiplicity : Nat
  range : 0 ≤ prob ∧ prob ≤ 1

def CorrectionRound.budget (r : CorrectionRound) : Rat := (r.multiplicity : Rat)*r.prob
def CorrectionRound.factor (r : CorrectionRound) : Rat := (1-r.prob)^r.multiplicity

private theorem sumNonneg (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have a := h x (by simp)
    simp only [List.sum_cons]
    grind only

/-- Product of all inverse corrections in (2.5), in division-free form.
The error is controlled by the sum of proposal probability times the
number of excess incidences, with arbitrary varying ranks and histories. -/
theorem correction_product_bounds (rs : List CorrectionRound) :
    1-(rs.map CorrectionRound.budget).sum ≤ product (rs.map CorrectionRound.factor) ∧
      product (rs.map CorrectionRound.factor) ≤ 1 := by
  induction rs with
  | nil => simp [product]; grind only
  | cons r rs ih =>
    let tail := product (rs.map CorrectionRound.factor)
    let cost := (rs.map CorrectionRound.budget).sum
    have hz : 0 ≤ cost := sumNonneg _ (by
      intro z hz; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact Rat.mul_nonneg Rat.natCast_nonneg a.range.1)
    have hc : 0 ≤ r.budget := Rat.mul_nonneg Rat.natCast_nonneg r.range.1
    have t0 : 0 ≤ tail := by
      apply productNonnegative
      intro y hy; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
      exact Rat.pow_nonneg (show 0 ≤ 1-a.prob by have hh := a.range; grind only)
    have f0 : 0 ≤ r.factor := Rat.pow_nonneg (show 0 ≤ 1-r.prob by have hh := r.range; grind only)
    have f1 : r.factor ≤ 1 := by
      have h := powerDown (1-r.prob) (by have hh := r.range; grind only)
        (by have hh := r.range; grind only) 0 r.multiplicity (Nat.zero_le _)
      simpa [CorrectionRound.factor] using h
    have a := power_survival_lower r.prob r.range r.multiplicity
    change 1-r.budget ≤ r.factor at a
    change 1-cost ≤ tail ∧ tail ≤ 1 at ih
    change 1-(r.budget+cost) ≤ r.factor*tail ∧ r.factor*tail ≤ 1
    have hlow := Rat.mul_le_mul_of_nonneg_right a t0
    have hloss := Rat.mul_le_mul_of_nonneg_left ih.2 hc
    have hup := Rat.mul_le_mul_of_nonneg_right f1 t0
    grind only

/-- If the total multiplicity budget z≤1/2, the multiplicative inflation
over all rounds lies between 1 and 1+2z. -/
theorem inverse_correction_bound (rs : List CorrectionRound)
    (small : 2*(rs.map CorrectionRound.budget).sum ≤ 1) :
    1 ≤ 1/product (rs.map CorrectionRound.factor) ∧
    1/product (rs.map CorrectionRound.factor) ≤ 1+2*(rs.map CorrectionRound.budget).sum := by
  let z := (rs.map CorrectionRound.budget).sum
  let f := product (rs.map CorrectionRound.factor)
  obtain ⟨hlo,hhi⟩ := correction_product_bounds rs
  change 1-z ≤ f at hlo
  change f ≤ 1 at hhi
  change 2*z ≤ 1 at small
  have hz : 0 ≤ z := sumNonneg _ (by
    intro x hx; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact Rat.mul_nonneg Rat.natCast_nonneg a.range.1)
  have hf : 0 < f := by grind only
  have cancel : (1/f)*f = 1 := Rat.div_mul_cancel (by grind only)
  change 1 ≤ 1/f ∧ 1/f ≤ 1+2*z
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hf
    simpa only [Rat.one_mul,cancel] using hhi
  · apply Rat.le_of_mul_le_mul_right _ hf
    rw [cancel]
    have compare := Rat.mul_le_mul_of_nonneg_left hlo (show 0 ≤ 1+2*z by grind only)
    have sq := Rat.mul_nonneg hz (show 0 ≤ 1-2*z by grind only)
    grind only

end Nibble

end NoFourCircle


namespace NoFourCircle
/-! ## Finite exponential concentration for rare Bernoulli coordinates

An integer-valued martingale on a finite binary tree admits an exponential
tail bound with predictable variance along each path. The multiplicative
potential uses rational powers with integer exponents. Branch probabilities
and moment inequalities are checked separately at every node. -/

namespace NibbleTail

private theorem sqnn (a : Rat) : 0 ≤ a^2 := by
  by_cases h : 0 ≤ a
  · exact Rat.pow_nonneg h
  · have h2 := Rat.pow_nonneg (n := 2) (show 0 ≤ -a by grind only)
    grind only

private theorem lower_power (h : Rat) (hp : 0 ≤ h) (k : Nat) :
    1+(k : Rat)*h ≤ (1+h)^k := by
  induction k with
  | zero => simp [Rat.zero_mul]; grind only
  | succ k ih =>
    have step := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+h by grind only)
    have ho := Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (sqnn h)
    rw [Rat.pow_succ]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    grind only

private theorem geom_upper (h : Rat) (hp : 0 ≤ h) (k : Nat) :
    (1-(k : Rat)*h)*(1+h)^k ≤ 1 := by
  induction k with
  | zero => simp [Rat.zero_mul]; grind only
  | succ k ih =>
    have hsq := Rat.mul_nonneg (Rat.natCast_nonneg (a := k+1)) (sqnn h)
    have sub : (1-((k : Rat)+1)*h)*(1+h) ≤ 1-(k : Rat)*h := by
      simp only [Rat.natCast_add,Rat.natCast_ofNat] at hsq; grind only
    have step := Rat.mul_le_mul_of_nonneg_right sub
      (Rat.pow_nonneg (n := k) (show 0 ≤ 1+h by grind only))
    rw [Rat.pow_succ]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    calc
      _ = ((1-((k : Rat)+1)*h)*(1+h))*(1+h)^k := by grind only
      _ ≤ _ := Rat.le_trans step ih

private theorem pos_taylor (h : Rat) (hp : 0 ≤ h) (k : Nat)
    (small : 2*((k : Rat)*h) ≤ 1) :
    (1+h)^k ≤ 1+(k : Rat)*h + 2*((k : Rat)*h)^2 := by
  let u := (k : Rat)*h
  change 2*u ≤ 1 at small
  change (1+h)^k ≤ 1+u+2*u^2
  have hh := geom_upper h hp k
  change (1-u)*(1+h)^k ≤ 1 at hh
  have margin := Rat.mul_nonneg (sqnn u) (show 0 ≤ 1-2*u by grind only)
  apply Rat.le_of_mul_le_mul_left _ (show 0 < 1-u by grind only)
  exact Rat.le_trans hh (by grind only)

private theorem neg_taylor (h : Rat) (hp : 0 ≤ h) (k : Nat) :
    ((1+h)^k)⁻¹ ≤ 1-(k : Rat)*h + 2*((k : Rat)*h)^2 := by
  let u := (k : Rat)*h
  change ((1+h)^k)⁻¹ ≤ 1-u+2*u^2
  have u0 : 0 ≤ u := Rat.mul_nonneg Rat.natCast_nonneg hp
  have lower := lower_power h hp k
  change 1+u ≤ (1+h)^k at lower
  have candidate : 0 ≤ 1-u+2*u^2 := by have := sqnn (1-u); have := sqnn u; grind only
  have hh := Rat.mul_le_mul_of_nonneg_right lower candidate
  have cube := Rat.mul_nonneg (sqnn u) u0
  have hq := sqnn u
  have hp0 := Rat.pow_pos (n := k) (show (0:Rat)<1+h by grind only)
  apply Rat.le_of_mul_le_mul_right _ hp0
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hp0)]
  have h' : 1 ≤ (1+u)*(1-u+2*u^2) := by grind only
  calc
    _ ≤ _ := Rat.le_trans h' hh
    _ = _ := Rat.mul_comm _ _

/-- Uniform quadratic upper bound for the exponential potential on a
single signed jump with twice the scaled positive jump at most one. -/
theorem jump_taylor (h : Rat) (hp : 0 ≤ h) (z : Int)
    (small : 2*(z : Rat)*h ≤ 1) :
    (1+h)^z ≤ 1+(z : Rat)*h + 2*((z : Rat)*h)^2 := by
  cases z with
  | ofNat k =>
    change (1+h)^k ≤ 1+(k : Rat)*h + 2*((k : Rat)*h)^2
    apply pos_taylor h hp k
    change 2*(k : Rat)*h ≤ 1 at small
    grind only
  | negSucc k =>
    change (1+h)^(-((k+1 : Nat) : Int)) ≤ _
    rw [Rat.zpow_neg,Rat.zpow_natCast]
    have hneg : ((Int.negSucc k) : Rat) = -((k+1 : Nat) : Rat) := rfl
    rw [hneg]
    have ht := neg_taylor h hp (k+1)
    grind only

private theorem power_mono (a : Rat) (ha : 1 ≤ a) {i j : Nat} (h : i ≤ j) : a^i ≤ a^j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp; exact Rat.le_refl
  | succ k ih =>
    rw [Nat.add_succ,Rat.pow_succ]
    have left := ih (by omega)
    have right := Rat.mul_le_mul_of_nonneg_left ha
      (Rat.pow_nonneg (n := i+k) (show 0 ≤ a by grind only))
    rw [Rat.mul_one] at right
    exact Rat.le_trans left right

private theorem power_plus (a : Rat) (i j : Nat) : a^(i+j) = a^i*a^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

/-- The two increments and their conditional variance charge are attached
to a node before the independent Bernoulli coordinate is exposed. -/
inductive Tree where
  | leaf
  | split (prob : Rat) (z₀ z₁ : Int) (charge : Nat) (zero one : Tree)

def Valid (h δ : Rat) : Tree → Prop
  | .leaf => True
  | .split p z₀ z₁ c t₀ t₁ =>
    0 ≤ p ∧ p ≤ 1 ∧
    2*(z₀ : Rat)*h ≤ 1 ∧ 2*(z₁ : Rat)*h ≤ 1 ∧
    (1-p)*(z₀ : Rat)+p*(z₁ : Rat)=0 ∧
    2*h^2*((1-p)*(z₀ : Rat)^2+p*(z₁ : Rat)^2) ≤ (c : Rat)*δ ∧
    Valid h δ t₀ ∧ Valid h δ t₁

/-- Maximum accumulated variance charge over paths. -/
def budget : Tree → Nat
  | .leaf => 0
  | .split _ _ _ c t₀ t₁ => c + max (budget t₀) (budget t₁)

def mean (f : Int → Rat) : Tree → Int → Rat
  | .leaf, s => f s
  | .split p z₀ z₁ _ t₀ t₁, s => (1-p)*mean f t₀ (s+z₀)+p*mean f t₁ (s+z₁)

private theorem branch_mgf {h δ p : Rat} (hp : 0 ≤ h) (hd : 0 ≤ δ)
    (z₀ z₁ : Int) (cost : Nat) (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (s0 : 2*(z₀ : Rat)*h ≤ 1) (s1 : 2*(z₁ : Rat)*h ≤ 1)
    (center : (1-p)*(z₀ : Rat)+p*(z₁ : Rat)=0)
    (var : 2*h^2*((1-p)*(z₀ : Rat)^2+p*(z₁ : Rat)^2) ≤ (cost : Rat)*δ) :
    (1-p)*(1+h)^z₀+p*(1+h)^z₁ ≤ (1+δ)^cost := by
  have h0 := Rat.mul_le_mul_of_nonneg_left (jump_taylor h hp z₀ s0) (show 0 ≤ 1-p by grind only)
  have h1 := Rat.mul_le_mul_of_nonneg_left (jump_taylor h hp z₁ s1) p0
  have c : ((1-p)*(z₀ : Rat)+p*(z₁ : Rat))*h=0 := by rw [center]; simp
  apply Rat.le_trans _ (lower_power δ hd cost)
  grind only

/-- Exponential supermartingale bound with a pathwise predictable budget;
the distribution and jump range can change after every exposure. -/
theorem mgf_tree (t : Tree) (h δ : Rat) (hp : 0 ≤ h) (hd : 0 ≤ δ) (valid : Valid h δ t)
    (s : Int) : mean (fun x => (1+h)^x) t s ≤ (1+h)^s*(1+δ)^budget t := by
  induction t generalizing s with
  | leaf => simp [mean,budget]; exact Rat.le_refl
  | split p z₀ z₁ c t₀ t₁ ih₀ ih₁ =>
    obtain ⟨p0,p1,s0,s1,center,var,v0,v1⟩ := valid
    let m := max (budget t₀) (budget t₁)
    have hb : (0:Rat)<1+h := by grind only
    have hg : (1:Rat)≤1+δ := by grind only
    have common (tree : Tree) (z : Int) (ih : mean (fun x => (1+h)^x) tree (s+z) ≤
        (1+h)^(s+z)*(1+δ)^budget tree) (bm : budget tree ≤ m) :
        mean (fun x => (1+h)^x) tree (s+z) ≤ ((1+h)^z)*((1+h)^s*(1+δ)^m) := by
      have q := Rat.mul_le_mul_of_nonneg_left (power_mono _ hg bm)
          (Rat.zpow_nonneg (n := s+z) (Rat.le_of_lt hb))
      have eq : (1+h)^(s+z)*(1+δ)^m = (1+h)^z*((1+h)^s*(1+δ)^m) := by
        rw [Rat.zpow_add (by grind only)]; grind only
      exact Rat.le_trans ih (eq ▸ q)
    have lo := common t₀ z₀ (ih₀ v0 (s+z₀)) (Nat.le_max_left _ _)
    have hi := common t₁ z₁ (ih₁ v1 (s+z₁)) (Nat.le_max_right _ _)
    have a := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ 1-p by grind only)
    have b := Rat.mul_le_mul_of_nonneg_left hi p0
    have localBound := branch_mgf hp hd z₀ z₁ c p0 p1 s0 s1 center var
    have factor := Rat.mul_nonneg (Rat.zpow_nonneg (n := s) (Rat.le_of_lt hb))
      (Rat.pow_nonneg (n := m) (show 0 ≤ 1+δ by grind only))
    have bound2 := Rat.mul_le_mul_of_nonneg_right localBound factor
    change _+_ ≤ (1+h)^s*(1+δ)^(c+m)
    rw [power_plus]
    grind only

private theorem zmonotone (b : Rat) (hb : 1 ≤ b) {i j : Int} (le : i ≤ j) : b^i ≤ b^j := by
  let d := (j-i).toNat
  have eqn : j=i+(d : Int) := by omega
  rw [eqn,Rat.zpow_add (by grind only),Rat.zpow_natCast]
  have hd : 1 ≤ b^d := by simpa using power_mono b hb (Nat.zero_le d)
  have h := Rat.mul_le_mul_of_nonneg_left hd (Rat.zpow_nonneg (n := i) (show 0 ≤ b by grind only))
  simpa only [Rat.mul_one] using h

private theorem mean_mono {f g : Int → Rat} {t : Tree} (h δ : Rat) (valid : Valid h δ t)
    (order : ∀ s, f s ≤ g s) (s : Int) : mean f t s ≤ mean g t s := by
  induction t generalizing s with
  | leaf => exact order s
  | split p z₀ z₁ c t₀ t₁ ih₀ ih₁ =>
    have h0 := ih₀ valid.2.2.2.2.2.2.1 (s+z₀)
    have h1 := ih₁ valid.2.2.2.2.2.2.2 (s+z₁)
    have a := Rat.mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1-p by have := valid.2.1; grind only)
    have b := Rat.mul_le_mul_of_nonneg_left h1 valid.1
    change _+_ ≤ _+_
    grind only

private theorem mean_scaled (f : Int → Rat) (b : Rat) (t : Tree) (s : Int) :
    mean (fun x => b*f x) t s = b*mean f t s := by
  induction t generalizing s with
  | leaf => rfl
  | split p z₀ z₁ c t₀ t₁ ih₀ ih₁ =>
    simp only [mean,ih₀,ih₁]; grind only

def tail (t : Tree) (x : Int) : Rat := mean (fun s => if x ≤ s then 1 else 0) t 0

/-- Finite Bernstein–Freedman tail before simplifying the exponential bases. -/
theorem concentration (t : Tree) (x : Int) (h δ : Rat) (hp : 0 ≤ h) (hd : 0 ≤ δ)
    (valid : Valid h δ t) : (1+h)^x*tail t x ≤ (1+δ)^budget t := by
  let f := fun s : Int => if x ≤ s then (1:Rat) else 0
  have hm := mean_mono (f := fun s => (1+h)^x*f s) (g := fun s => (1+h)^s)
    h δ valid (by
      intro s
      by_cases hs : x≤s
      · simpa [f,hs] using zmonotone (1+h) (by grind only) hs
      · simp [f,hs,Rat.mul_zero]
        exact Rat.zpow_nonneg (show 0 ≤ 1+h by grind only)) 0
  rw [mean_scaled] at hm
  have hv := mgf_tree t h δ hp hd valid 0
  simpa [tail,f,Rat.one_mul] using Rat.le_trans hm hv


private theorem power_blocks (q : Rat) (m n : Nat) : q^(m*n) = (q^m)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,power_plus,ih,Rat.pow_succ]

private theorem power_base_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) :
    a^n ≤ b^n := by
  induction n with
  | zero => simp; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have x := Rat.mul_le_mul_of_nonneg_right ih ha
    have y := Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (n := n) (Rat.le_trans ha h))
    exact Rat.le_trans x y

private theorem mean_nonneg {t : Tree} {h δ : Rat} (hv : Valid h δ t) (f : Int → Rat)
    (h0 : ∀ i, 0 ≤ f i) (s : Int) : 0 ≤ mean f t s := by
  induction t generalizing s with
  | leaf => exact h0 _
  | split p z₀ z₁ c t₀ t₁ ih₀ ih₁ =>
    have hA := Rat.mul_nonneg (show 0 ≤ 1-p by have := hv.2.1; grind only)
      (ih₀ hv.2.2.2.2.2.2.1 (s+z₀))
    have hB := Rat.mul_nonneg hv.1 (ih₁ hv.2.2.2.2.2.2.2 (s+z₁))
    change 0 ≤ _+_
    grind only

/-- An explicit dyadic tail. Choose h=1/H and δ=1/(2M). For a deviation
of at least x, one obtains Pr(deviation≥x)·2^j ≤ 2^k whenever
jH≤x and the predictable variance charge is at most kM. Taking
j=floor(x/H), k=ceil(budget/M) yields the exponential probability. -/
theorem dyadic_tail (t : Tree) (x H M j k : Nat) (h δ : Rat) (hp : 0 ≤ h) (hd : 0 ≤ δ)
    (unitH : 1 ≤ (H : Rat)*h) (unitM : 2*(M : Rat)*δ ≤ 1)
    (valid : Valid h δ t) (threshold : H*j ≤ x) (variance : budget t ≤ M*k) :
    (2 : Rat)^j * tail t x ≤ (2 : Rat)^k := by
  have hlo : 2 ≤ (1+h)^H := by
    have z := lower_power h hp H
    apply Rat.le_trans _ z
    grind only
  have baseH := power_base_mono (by grind only : (0:Rat) ≤ 2) hlo j
  have rangeH := power_mono (1+h) (by grind only) threshold
  rw [← power_blocks] at baseH
  have hleft := Rat.le_trans baseH rangeH
  have hr : (1+δ)^M ≤ 2 := by
    have hh := geom_upper δ hd M
    apply Rat.le_of_mul_le_mul_left _ (show 0 < 1-(M : Rat)*δ by grind only)
    apply Rat.le_trans hh
    grind only
  have baseM := power_base_mono (Rat.pow_nonneg (n := M) (show 0 ≤ 1+δ by grind only)) hr k
  rw [← power_blocks] at baseM
  have right := Rat.le_trans (power_mono (1+δ) (by grind only) variance) baseM
  have tail0 : 0 ≤ tail t x := mean_nonneg valid _ (by intro i; split <;> grind only) 0
  have c := concentration t x h δ hp hd valid
  rw [Rat.zpow_natCast] at c
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hleft tail0) (Rat.le_trans c right)

end NibbleTail

end NoFourCircle


namespace NoFourCircle
/-! ### Rational martingale differences and arbitrary predictable variance -/

namespace NibbleTail

inductive RationalTree where
  | leaf
  | split (prob jumpZero jumpOne : Rat) (zero one : RationalTree)

def nodeVariance (p above below : Rat) : Rat := (1-p)*above^2+p*below^2

def Admissible (slope : Rat) : RationalTree → Prop
  | .leaf => True
  | .split p a b l r => 0 ≤ p ∧ p ≤ 1 ∧ 2*slope*a ≤ 1 ∧ 2*slope*b ≤ 1 ∧
      (1-p)*a+p*b=0 ∧ Admissible slope l ∧ Admissible slope r

/-- The sum of the conditional variances along every path is at most V. -/
def VarianceWithin : RationalTree → Rat → Prop
  | .leaf, V => 0 ≤ V
  | .split p a b l r, V =>
      VarianceWithin l (V-nodeVariance p a b) ∧ VarianceWithin r (V-nodeVariance p a b)

def expectation (f : Rat → Rat) : RationalTree → Rat → Rat
  | .leaf,x => f x
  | .split p a b l r,x => (1-p)*expectation f l (x+a)+p*expectation f r (x+b)

def tailProbability (t : RationalTree) (x : Rat) : Rat :=
  expectation (fun s => if x≤s then 1 else 0) t 0

private def data (s : Rat) : RationalTree → List Rat
  | .leaf => []
  | .split p a b l r => s*a :: s*b :: (4*s^2*nodeVariance p a b) :: (data s l++data s r)

private def denominatorProduct : List Rat → Nat
  | [] => 1
  | q :: qs => q.den * denominatorProduct qs

private theorem denominator_pos (qs : List Rat) : 0 < denominatorProduct qs := by
  induction qs with
  | nil => decide
  | cons q qs ih => exact Nat.mul_pos (Nat.pos_of_ne_zero q.den_nz) ih

private theorem denominator_dvd {qs : List Rat} {z : Rat} (hz : z ∈ qs) :
    z.den ∣ denominatorProduct qs := by
  induction qs with
  | nil => simp at hz
  | cons q qs ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hz) (Nat.dvd_mul_left _ _)

private def scaleInt (Q : Nat) (z : Rat) : Int := z.num * (Q/z.den : Nat)

private theorem scaleInt_spec (Q : Nat) (z : Rat) (h : z.den ∣ Q) :
    (scaleInt Q z : Rat) = (Q : Rat)*z := by
  have num : z*(z.den : Rat) = z.num := by
    have e := Rat.mkRat_self z
    rw [Rat.mkRat_eq_div] at e
    have nz : (z.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero z.den_nz))
    calc
      _ = ((z.num : Rat)/(z.den : Rat))*(z.den : Rat) := congrArg (·*(z.den : Rat)) e.symm
      _ = _ := Rat.div_mul_cancel nz
  have eqQ := Nat.div_mul_cancel h
  have ec := congrArg (fun j : Nat => (j : Rat)) eqQ
  simp only [Rat.natCast_mul] at ec
  unfold scaleInt
  rw [Rat.intCast_mul,Rat.intCast_natCast,←num,←ec]
  grind only

private def integerTree (Q : Nat) (s : Rat) : RationalTree → Tree
  | .leaf => .leaf
  | .split p a b l r => .split p (scaleInt Q (s*a)) (scaleInt Q (s*b))
      (scaleInt Q (4*s^2*nodeVariance p a b)).toNat (integerTree Q s l) (integerTree Q s r)

private def Clear (Q : Nat) (t : RationalTree) (s : Rat) : Prop :=
  ∀ z ∈ data s t, z.den ∣ Q

private theorem clear_split {Q : Nat} {s p a b : Rat} {l r : RationalTree}
    (h : Clear Q (.split p a b l r) s) :
    (scaleInt Q (s*a) : Rat)=(Q : Rat)*(s*a) ∧ (scaleInt Q (s*b) : Rat)=(Q : Rat)*(s*b) ∧
    (scaleInt Q (4*s^2*nodeVariance p a b) : Rat)=(Q : Rat)*(4*s^2*nodeVariance p a b) ∧
    Clear Q l s ∧ Clear Q r s := by
  refine ⟨scaleInt_spec _ _ (h _ (by simp [data])),scaleInt_spec _ _ (h _ (by simp [data])),
      scaleInt_spec _ _ (h _ (by simp [data])),?_,?_⟩
  · intro z hz; exact h _ (by simp [data,hz])
  · intro z hz; exact h _ (by simp [data,hz])

private theorem charge_cast {Q : Nat} {s p a b : Rat} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (eqn : (scaleInt Q (4*s^2*nodeVariance p a b) : Rat)=(Q : Rat)*(4*s^2*nodeVariance p a b)) :
    ((scaleInt Q (4*s^2*nodeVariance p a b)).toNat : Rat) =
        (Q : Rat)*(4*s^2*nodeVariance p a b) := by
  have vA := Rat.mul_nonneg (show 0 ≤ 1-p by grind only) (sqnn a)
  have vB := Rat.mul_nonneg p0 (sqnn b)
  have vv : 0 ≤ nodeVariance p a b := by unfold nodeVariance; grind only
  have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a := Q))
    (Rat.mul_nonneg (show 0 ≤ 4*s^2 by have := sqnn s; grind only) vv)
  have bound := Rat.intCast_le_intCast.mp (show ((0 : Int) : Rat) ≤
      (scaleInt Q (4*s^2*nodeVariance p a b) : Rat) by rw [eqn]; exact nn)
  have hnat := Int.toNat_of_nonneg bound
  rw [←Rat.intCast_natCast,hnat,eqn]

private theorem convert_valid {Q : Nat} {s h δ : Rat} (one : (Q : Rat)*h=1)
    (half : 2*(Q : Rat)*δ=1) (t : RationalTree) (good : Admissible s t)
    (cert : Clear Q t s) : Valid h δ (integerTree Q s t) := by
  induction t with
  | leaf => trivial
  | split p a b l r gl gr =>
    obtain ⟨za,zb,zc,cl,cr⟩ := clear_split cert
    obtain ⟨p0,p1,ba,bb,center,vl,vr⟩ := good
    have c := charge_cast p0 p1 zc
    change 0 ≤ p ∧ p ≤ 1 ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨p0,p1,?_,?_,?_,?_,gl vl cl,gr vr cr⟩
    · rw [za]
      calc
        _ = ((Q : Rat)*h)*(2*s*a) := by grind only
        _ ≤ 1 := by rw [one,Rat.one_mul]; exact ba
    · rw [zb]
      calc
        _ = ((Q : Rat)*h)*(2*s*b) := by grind only
        _ ≤ 1 := by rw [one,Rat.one_mul]; exact bb
    · rw [za,zb]
      calc
        _ = ((Q : Rat)*s)*((1-p)*a+p*b) := by grind only
        _ = 0 := by rw [center,Rat.mul_zero]
    · rw [za,zb,c]
      change 2*h^2*((1-p)*((Q : Rat)*(s*a))^2+p*((Q : Rat)*(s*b))^2) ≤
        (Q : Rat)*(4*s^2*nodeVariance p a b)*δ
      have lhs : 2*h^2*((1-p)*((Q : Rat)*(s*a))^2+p*((Q : Rat)*(s*b))^2) =
          ((Q : Rat)*h)^2*(2*s^2*nodeVariance p a b) := by unfold nodeVariance; grind only
      have rhs : (Q : Rat)*(4*s^2*nodeVariance p a b)*δ =
          (2*(Q : Rat)*δ)*(2*s^2*nodeVariance p a b) := by grind only
      rw [lhs,rhs,one,half]; simp [Rat.pow_succ]; exact Rat.le_refl

private theorem convert_bound {Q : Nat} (s : Rat) (t : RationalTree) (V : Rat)
    (good : Admissible s t) (within : VarianceWithin t V) (cert : Clear Q t s) :
    (budget (integerTree Q s t) : Rat) ≤ (Q : Rat)*(4*s^2*V) := by
  induction t generalizing V with
  | leaf =>
    have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a := Q))
      (Rat.mul_nonneg (show 0 ≤ 4*s^2 by have := sqnn s; grind only) within)
    exact nn
  | split p a b l r il ir =>
    obtain ⟨_,_,ce,cl,cr⟩ := clear_split cert
    obtain ⟨p0,p1,_,_,_,vl,vr⟩ := good
    have c := charge_cast p0 p1 ce
    have t0 := il _ vl within.1 cl
    have t1 := ir _ vr within.2 cr
    change (( _ + max _ _ : Nat) : Rat) ≤ _
    rw [Rat.natCast_add,c]
    cases Nat.le_total (budget (integerTree Q s l)) (budget (integerTree Q s r)) with
    | inl h => rw [Nat.max_eq_right h]; grind only
    | inr h => rw [Nat.max_eq_left h]; grind only

private theorem event_transport {Q : Nat} {s x : Rat} (hscale : 0<(Q : Rat)*s)
    (t : RationalTree) (cert : Clear Q t s) (i m : Int) (z : Rat)
    (hm : (m : Rat)=(Q : Rat)*(s*x)) (hi : (i : Rat)=(Q : Rat)*(s*z)) :
    mean (fun w => if m≤w then 1 else 0) (integerTree Q s t) i =
      expectation (fun w => if x≤w then 1 else 0) t z := by
  induction t generalizing i z with
  | leaf =>
    have eq (w : Rat) : (Q : Rat)*(s*w)=((Q : Rat)*s)*w := by grind only
    have iff' : m ≤ i ↔ x ≤ z := by
      rw [←Rat.intCast_le_intCast,hm,hi,eq x,eq z]
      exact ⟨fun h => Rat.le_of_mul_le_mul_left h hscale,
        fun h => Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hscale)⟩
    simp only [integerTree,mean,expectation,iff']
  | split p a b l r il ir =>
    obtain ⟨za,zb,_,cl,cr⟩ := clear_split cert
    simp only [integerTree,mean,expectation]
    rw [il cl (i+_) (z+a) (by rw [Rat.intCast_add,hi,za]; grind only),
        ir cr (i+_) (z+b) (by rw [Rat.intCast_add,hi,zb]; grind only)]

/-- A finite rational Bernstein–Freedman inequality with no integrality
restrictions. If the increments have mean zero and 2s·jump ≤ 1 at every
node, and the sum of conditional variances along every path is at most V,
then Pr(S≥x)·2^j ≤ 2^k for j ≤ sx and 4s²V ≤ k. This includes fully
adaptive exposures. The polynomial certificates above construct the
exponential bound for the supplied hypotheses. -/
theorem rational_freedman (t : RationalTree) (x V s : Rat) (j k : Nat)
    (spos : 0<s) (hx : 0≤x) (good : Admissible s t) (within : VarianceWithin t V)
    (thresh : (j : Rat) ≤ s*x) (var : 4*s^2*V ≤ (k : Rat)) :
    (2 : Rat)^j * tailProbability t x ≤ (2 : Rat)^k := by
  let qs := (s*x)::data s t
  let Q := denominatorProduct qs
  have qp : 0 < Q := denominator_pos qs
  have qpos : 0 < (Q : Rat) := Rat.natCast_pos.mpr qp
  have eh : (Q : Rat)*(1/(Q : Rat))=1 := by rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt qpos)
  have q2 : 0 < 2*(Q : Rat) := by grind only
  have ed : 2*(Q : Rat)*(1/(2*(Q : Rat)))=1 := by
    rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt q2)
  have cert : Clear Q t s := fun z hz => denominator_dvd (qs := qs) (List.mem_cons_of_mem _ hz)
  let m := scaleInt Q (s*x)
  have em : (m : Rat)=(Q : Rat)*(s*x) := scaleInt_spec _ _ (denominator_dvd (qs := qs) (by simp [qs]))
  have znon := Rat.mul_nonneg (Rat.le_of_lt qpos) (Rat.mul_nonneg (Rat.le_of_lt spos) hx)
  have mz : 0 ≤ m := Rat.intCast_le_intCast.mp (by change (0:Rat) ≤ (m : Rat); rw [em]; exact znon)
  have mcast := Int.toNat_of_nonneg mz
  have a := Rat.mul_le_mul_of_nonneg_left thresh (Rat.le_of_lt qpos)
  have tj : Q*j ≤ m.toNat := Rat.natCast_le_natCast.mp (by
    rw [Rat.natCast_mul,←Rat.intCast_natCast m.toNat,mcast,em]; exact a)
  have vb := convert_bound s t V good within cert
  have v2 := Rat.mul_le_mul_of_nonneg_left var (Rat.le_of_lt qpos)
  have bud : budget (integerTree Q s t) ≤ Q*k := Rat.natCast_le_natCast.mp (by
    rw [Rat.natCast_mul]; exact Rat.le_trans vb v2)
  have hp : 0 ≤ 1/(Q : Rat) := by rw [Rat.div_def,Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr qpos)
  have hd : 0 ≤ 1/(2*(Q : Rat)) := by rw [Rat.div_def,Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr q2)
  have d := dyadic_tail (integerTree Q s t) m.toNat Q Q j k _ _ hp hd
        (by rw [eh]; exact Rat.le_refl) (by rw [ed]; exact Rat.le_refl) (convert_valid eh ed t good cert) tj bud
  have transfer := event_transport (Rat.mul_pos qpos spos) t cert 0 m 0 em (by grind only)
  change mean _ _ _ = tailProbability t x at transfer
  unfold tail at d
  rw [mcast,transfer] at d
  exact d

end NibbleTail

end NoFourCircle


namespace NoFourCircle
/-! ### Rare independent coordinates and bounded differences -/
namespace NibbleTail

structure Coordinate where
  probability : Rat
  influence : Rat
  bounds : 0 ≤ probability ∧ probability ≤ 1
  influenceNonneg : 0 ≤ influence

/-- Exact finite expectation under independent Bernoulli coordinates.
The function is evaluated only on lists of the correct length. -/
def average : List Coordinate → (List Bool → Rat) → Rat
  | [], f => f []
  | c :: cs, f => (1-c.probability)*average cs (fun xs => f (false::xs))+
        c.probability*average cs (fun xs => f (true::xs))

/-- The maximum change when one coordinate is switched, with the same
remaining coordinates on the two sides. -/
def BoundedChanges : List Coordinate → (List Bool → Rat) → Prop
  | [], _ => True
  | c :: cs, f =>
    (∀ xs : List Bool, xs.length=cs.length →
      -c.influence ≤ f (true::xs)-f (false::xs) ∧ f (true::xs)-f (false::xs) ≤ c.influence) ∧
    BoundedChanges cs (fun xs => f (false::xs)) ∧ BoundedChanges cs (fun xs => f (true::xs))

private theorem average_diff (cs : List Coordinate) (f g : List Bool → Rat) (lo hi : Rat)
    (h : ∀ xs, xs.length=cs.length → lo ≤ f xs-g xs ∧ f xs-g xs ≤ hi) :
    lo ≤ average cs f-average cs g ∧ average cs f-average cs g ≤ hi := by
  induction cs generalizing f g with
  | nil => exact h [] rfl
  | cons c cs ih =>
    have z (b : Bool) := ih (fun xs => f (b::xs)) (fun xs => g (b::xs))
      (fun xs hx => h (b::xs) (by simp [hx]))
    have cl := c.bounds
    have nz : 0 ≤ 1-c.probability := by grind only
    have l0 := Rat.mul_le_mul_of_nonneg_left (z false).1 nz
    have u0 := Rat.mul_le_mul_of_nonneg_left (z false).2 nz
    have l1 := Rat.mul_le_mul_of_nonneg_left (z true).1 cl.1
    have u1 := Rat.mul_le_mul_of_nonneg_left (z true).2 cl.1
    simp only [average]
    grind only

/-- The Doob martingale obtained by revealing the inputs from left to
right. Each child increment is its conditional mean minus the old mean. -/
def reveal : List Coordinate → (List Bool → Rat) → RationalTree
  | [], _ => .leaf
  | c::cs, f =>
    let f₀ := fun xs => f (false::xs)
    let f₁ := fun xs => f (true::xs)
    let m₀ := average cs f₀
    let m₁ := average cs f₁
    let m := (1-c.probability)*m₀ + c.probability*m₁
    .split c.probability (m₀-m) (m₁-m) (reveal cs f₀) (reveal cs f₁)

def varianceProxy : List Coordinate → Rat
  | [] => 0
  | c :: cs => c.probability*c.influence^2+varianceProxy cs

private theorem within_mono (t : RationalTree) {a b : Rat} (h : a ≤ b) (va : VarianceWithin t a) :
    VarianceWithin t b := by
  induction t generalizing a b with
  | leaf => exact Rat.le_trans va h
  | split p x y l r il ir =>
    have hm : a-nodeVariance p x y ≤ b-nodeVariance p x y := by grind only
    exact ⟨il hm va.1,ir hm va.2⟩

private theorem reveal_moments (cs : List Coordinate) (f : List Bool → Rat) (s : Rat) (hs : 0 ≤ s)
    (h : BoundedChanges cs f) (jumps : ∀ c ∈ cs, 2*s*c.influence ≤ 1) :
    Admissible s (reveal cs f) ∧ VarianceWithin (reveal cs f) (varianceProxy cs) := by
  induction cs generalizing f with
  | nil => exact ⟨trivial,Rat.le_refl⟩
  | cons c cs ih =>
    let f₀ := fun xs => f (false::xs)
    let f₁ := fun xs => f (true::xs)
    let m₀ := average cs f₀
    let m₁ := average cs f₁
    let p := c.probability
    let m := (1-p)*m₀+p*m₁
    have bound : -c.influence ≤ m₁-m₀ ∧ m₁-m₀ ≤ c.influence := average_diff cs f₁ f₀ _ _ h.1
    have tailJ := fun a (ha : a∈cs) => jumps a (List.mem_cons_of_mem _ ha)
    have zl := ih f₀ h.2.1 tailJ
    have zr := ih f₁ h.2.2 tailJ
    have pp : 0 ≤ p ∧ p ≤ 1 := c.bounds
    have pn : 0 ≤ 1-p := by grind only
    have cp := c.influenceNonneg
    have c0 := Rat.mul_le_mul_of_nonneg_left (show m₀-m₁ ≤ c.influence by grind only) pp.1
    have c1 := Rat.mul_le_mul_of_nonneg_left bound.2 pn
    have big := Rat.mul_le_mul_of_nonneg_right pp.2 cp
    have big' := Rat.mul_le_mul_of_nonneg_right (show 1-p ≤ 1 by grind only) cp
    have q0 : m₀-m ≤ c.influence := by dsimp [m]; grind only
    have q1 : m₁-m ≤ c.influence := by dsimp [m]; grind only
    have s2 : 0 ≤ 2*s := by grind only
    have J := jumps c (by simp)
    have v := Nibble.bernoulli_variation p m₀ m₁ c.influence pp bound.1 bound.2
    change nodeVariance p (m₀-m) (m₁-m) ≤ p*c.influence^2 at v
    change Admissible s (.split p (m₀-m) (m₁-m) (reveal cs f₀) (reveal cs f₁)) ∧
      VarianceWithin (.split p (m₀-m) (m₁-m) (reveal cs f₀) (reveal cs f₁))
        (p*c.influence^2+varianceProxy cs)
    have sv : varianceProxy cs ≤ p*c.influence^2+varianceProxy cs-nodeVariance p (m₀-m) (m₁-m) := by
      grind only
    refine ⟨⟨pp.1,pp.2,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left q0 s2) J,
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left q1 s2) J,?_,zl.1,zr.1⟩,
      within_mono _ sv zl.2,within_mono _ sv zr.2⟩
    dsimp [m]; grind only

private theorem average_congr (cs : List Coordinate) (f g : List Bool → Rat) (h : ∀ xs, f xs = g xs) :
    average cs f=average cs g := by rw [show f=g from funext h]

private theorem reveal_terminal (cs : List Coordinate) (f : List Bool → Rat) (g : Rat → Rat) (z : Rat) :
    expectation g (reveal cs f) z = average cs (fun a => g (z+f a-average cs f)) := by
  induction cs generalizing f z with
  | nil => simp only [reveal,expectation,average]; congr 1; grind only
  | cons c cs ih =>
    simp only [reveal,expectation,average]
    rw [ih,ih]
    congr 1
    · congr 1
      apply average_congr; intro a; congr 1; grind only
    · congr 1
      apply average_congr; intro a; congr 1; grind only

/-- Bounded-differences Bernstein inequality for independent Bernoulli
coordinates, with variance proxy Σ p_i c_i². In particular rare
proposals and rare tails pay their probabilities in the variance bound. -/
theorem product_concentration (cs : List Coordinate) (f : List Bool → Rat)
    (x s : Rat) (j k : Nat) (sx : 0 ≤ x) (ss : 0 < s) (changeBound : BoundedChanges cs f)
    (jumps : ∀ c ∈ cs, 2*s*c.influence ≤ 1)
    (thresh : (j : Rat) ≤ s*x) (var : 4*s^2*varianceProxy cs ≤ (k : Rat)) :
    (2 : Rat)^j * average cs (fun a => if x ≤ f a-average cs f then 1 else 0) ≤ (2 : Rat)^k := by
  obtain ⟨v,b⟩ := reveal_moments cs f s (Rat.le_of_lt ss) changeBound jumps
  have r := rational_freedman (reveal cs f) x (varianceProxy cs) s j k ss sx v b thresh var
  simpa only [tailProbability,reveal_terminal,Rat.zero_add] using r

end NibbleTail

end NoFourCircle


namespace NoFourCircle
/-! ### Surviving incident edges after rare proposals and vertex deletions -/
namespace NibbleTail

/-- Revealing an active coordinate eliminates all objects on its incidence
list. After conditioning on a vertex's survival, the objects are its
incident edges and the coordinates are remaining proposals and tails. -/
structure Killer (E : Type) where
  prob : Rat
  range : 0 ≤ prob ∧ prob ≤ 1
  kills : E → Bool

def live {E : Type} : List (Killer E) → List Bool → E → Bool
  | [], _, _ => true
  | _::_, [], _ => true
  | c::cs, b::bs, e => (!(b && c.kills e)) && live cs bs e

def survivingCount {E : Type} (edges : List E) (enabled : E → Bool)
    (cs : List (Killer E)) (bits : List Bool) : Nat :=
  edges.countP (fun e => enabled e && live cs bits e)

def killerCoordinate {E : Type} (edges : List E) (c : Killer E) : Coordinate :=
  ⟨c.prob,(edges.countP c.kills : Rat),c.range,Rat.natCast_nonneg⟩

private theorem count_switch {E : Type} (edges : List E) (A K : E → Bool) :
    edges.countP (fun e => A e && !K e) ≤ edges.countP A ∧
    edges.countP A ≤ edges.countP (fun e => A e && !K e) + edges.countP K := by
  induction edges with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons e es ih =>
    simp only [List.countP_cons]
    cases A e <;> cases K e <;> simp <;> omega

private theorem bounded_live {E : Type} (edges : List E) (cs : List (Killer E)) (enabled : E → Bool) :
    BoundedChanges (cs.map (killerCoordinate edges)) (fun bits => (survivingCount edges enabled cs bits : Rat)) := by
  induction cs generalizing enabled with
  | nil => trivial
  | cons c cs ih =>
    let new := fun e => enabled e && !c.kills e
    have off (bits) : survivingCount edges enabled (c::cs) (false::bits) =
        survivingCount edges enabled cs bits := by simp [survivingCount,live]
    have on (bits) : survivingCount edges enabled (c::cs) (true::bits) =
        survivingCount edges new cs bits := by
      unfold survivingCount
      congr 1
      funext e
      simp only [live,Bool.true_and]
      dsimp only [new]
      cases enabled e <;> cases c.kills e <;> cases live cs bits e <;> rfl
    change BoundedChanges (_::_) _
    refine ⟨?_,?_,?_⟩
    · intro bits _
      let pred := fun e => enabled e && live cs bits e
      have h := count_switch edges pred c.kills
      have he : (fun e => enabled e && !c.kills e && live cs bits e) = (fun e => pred e && !c.kills e) := by
        funext e
        simp only [pred]
        cases enabled e <;> cases c.kills e <;> cases live cs bits e <;> rfl
      dsimp only
      rw [on,off]
      have hlo := Rat.natCast_le_natCast.mpr h.1
      have hup := Rat.natCast_le_natCast.mpr h.2
      rw [Rat.natCast_add] at hup
      have nn : (0 : Rat) ≤ (edges.countP c.kills : Rat) := Rat.natCast_nonneg
      have conv : survivingCount edges new cs bits = edges.countP (fun e => pred e && !c.kills e) :=
        congrArg (fun g => edges.countP g) he
      rw [conv]
      change -((edges.countP c.kills : Nat) : Rat) ≤ _-(edges.countP pred : Rat) ∧
        _-(edges.countP pred : Rat) ≤ (edges.countP c.kills : Rat)
      grind only
    · simpa only [off] using ih enabled
    · simpa only [on] using ih new

/-- Concentration of the actual edge count after independent killing
coordinates. The influences are computed from the edge incidence
matrix, with no bounded-differences assumption left as input. -/
theorem surviving_edge_concentration {E : Type} (edges : List E) (coords : List (Killer E))
    (enabled : E → Bool) (x s : Rat) (j k : Nat) (sx : 0 ≤ x) (ss : 0 < s)
    (jumps : ∀ c ∈ coords, 2*s*(edges.countP c.kills : Rat) ≤ 1)
    (thresh : (j : Rat) ≤ s*x)
    (var : 4*s^2*varianceProxy (coords.map (killerCoordinate edges)) ≤ (k : Rat)) :
    let cs := coords.map (killerCoordinate edges)
    let f := fun a => (survivingCount edges enabled coords a : Rat)
    (2 : Rat)^j * average cs (fun a => if x ≤ f a-average cs f then 1 else 0) ≤ (2 : Rat)^k := by
  apply product_concentration _ _ _ _ _ _ sx ss (bounded_live _ _ _) _ thresh var
  intro c hc
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
  exact jumps v hv

end NibbleTail

end NoFourCircle


namespace NoFourCircle
/-! ### Codegrees and variance for the post-round vertex degree -/
namespace NibbleTail

def load {E : Type} (coords : List (Killer E)) (e : E) : Rat :=
  (coords.map (fun c => if c.kills e then c.prob else 0)).sum

private theorem weighted_column {E : Type} (es : List E) (a : E → Bool) (p : Rat) :
    p*(es.countP a : Rat) = (es.map (fun e => if a e then p else 0)).sum := by
  induction es with
  | nil => simp [Rat.mul_zero]
  | cons e es ih =>
    simp only [List.countP_cons,List.map_cons,List.sum_cons]
    cases a e <;> simp [Rat.natCast_add,ih,Rat.mul_add,Rat.zero_add,Rat.add_comm]

private theorem rat_sum_add {E : Type} (es : List E) (f g : E → Rat) :
    (es.map (fun e => f e+g e)).sum=(es.map f).sum+(es.map g).sum := by
  induction es with
  | nil => simp [Rat.zero_add]
  | cons e es ih => simp only [List.map_cons,List.sum_cons,ih]; grind only

private theorem load_swap {E : Type} (es : List E) (coords : List (Killer E)) :
    (coords.map (fun c => c.prob*(es.countP c.kills : Rat))).sum =
      (es.map (load coords)).sum := by
  induction coords with
  | nil =>
    induction es with
    | nil => rfl
    | cons e es ie =>
      simp only [List.map_cons,List.sum_cons,load,List.map_nil,List.sum_nil,Rat.zero_add] at *
      exact ie
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [weighted_column]
    rw [←rat_sum_add]
    rfl

private theorem proxy_pointwise {E : Type} (es : List E) (coords : List (Killer E)) (M : Rat)
    (cap : ∀ c ∈ coords, (es.countP c.kills : Rat) ≤ M) :
    varianceProxy (coords.map (killerCoordinate es)) ≤
      M*(coords.map (fun c => c.prob*(es.countP c.kills : Rat))).sum := by
  induction coords with
  | nil => simp [varianceProxy,Rat.mul_zero]; exact Rat.le_refl
  | cons c cs ih =>
    have hc := cap c (by simp)
    have wt := Rat.mul_nonneg c.range.1 (Rat.natCast_nonneg (a := es.countP c.kills))
    have csq := Rat.mul_le_mul_of_nonneg_left hc wt
    have it := ih (fun d hd => cap d (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons,List.sum_cons,varianceProxy,killerCoordinate,Rat.mul_add]
    grind only

private theorem sum_cap {E : Type} (es : List E) (f : E → Rat) (C : Rat)
    (cap : ∀ e ∈ es, f e ≤ C) : (es.map f).sum ≤ (es.length : Rat)*C := by
  induction es with
  | nil => simp [Rat.zero_mul]; exact Rat.le_refl
  | cons e es ih =>
    have he := cap e (by simp)
    have ht := ih (fun d hd => cap d (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul]
    grind only

theorem variance_from_incidence {E : Type} (es : List E) (coords : List (Killer E)) (M A : Rat)
    (nonneg : 0 ≤ M) (maxCol : ∀ c ∈ coords, (es.countP c.kills : Rat) ≤ M)
    (maxRow : ∀ e ∈ es, load coords e ≤ A) :
    varianceProxy (coords.map (killerCoordinate es)) ≤ M*((es.length : Rat)*A) := by
  have h := proxy_pointwise es coords M maxCol
  rw [load_swap] at h
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (sum_cap es _ A maxRow) nonneg)

private theorem union_count {A B : Type} (as : List A) (bs : List B) (f : A → B → Bool) :
    bs.countP (fun b => as.any (fun a => f a b)) ≤ (as.map (fun a => bs.countP (f a))).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have union (p q : B → Bool) : bs.countP (fun b => p b || q b) ≤ bs.countP p+bs.countP q := by
      clear ih
      induction bs with
      | nil => exact Nat.le_refl _
      | cons b bs ib =>
        simp only [List.countP_cons]
        cases p b <;> cases q b <;> simp <;> omega
    have j := union (f a) (fun b => as.any (fun u => f u b))
    simp only [List.any_cons,List.map_cons,List.sum_cons]
    omega

def proposalKiller (G : FiniteTypedHypergraph) (p : Rat) (hp : 0 ≤ p ∧ p ≤ 1)
    (f : G.Edge) : Killer G.Edge := ⟨p,hp,fun e =>
      (G.verticesOf f).any (fun w => decide (w ∈ G.verticesOf e))⟩

def tailKiller (G : FiniteTypedHypergraph) (tail : G.Vertex → Rat)
    (ht : ∀ w, 0 ≤ tail w ∧ tail w ≤ 1) (w : G.Vertex) : Killer G.Edge :=
  ⟨tail w,ht w,fun e => decide (w ∈ G.verticesOf e)⟩

/-- The remaining coordinates after conditioning on v surviving. All
proposals through v and its own vertex coin have already been fixed. -/
def conditionalCoordinates (G : FiniteTypedHypergraph) (v : G.Vertex) (p : Rat)
    (hp : 0 ≤ p ∧ p ≤ 1) (tail : G.Vertex → Rat) (ht : ∀ w, 0 ≤ tail w ∧ tail w ≤ 1) :=
  ((List.finRange G.edgeCount).filter (fun f => decide (v ∉ G.verticesOf f))).map (proposalKiller G p hp) ++
    ((List.finRange G.vertexCount).filter (fun w => decide (w ≠ v))).map (tailKiller G tail ht)

private theorem through_count (G : FiniteTypedHypergraph) (v w : G.Vertex) :
    (Nibble.through G v).countP (fun e => decide (w ∈ G.verticesOf e)) = G.codegree v w := by
  unfold Nibble.through FiniteTypedHypergraph.codegree
  rw [List.countP_filter]
  apply List.countP_congr
  intros
  simp
  exact and_comm

/-- Switching one conditional degree coordinate changes at most rC
incident edges: one codegree for a vertex coin and a sum of at most r
codegrees for an edge proposal. -/
theorem graph_column_cap (G : FiniteTypedHypergraph) (v : G.Vertex) (r C : Nat)
    (rpos : 0<r) (rank : ∀ e, (G.verticesOf e).length ≤ r)
    (cap : G.CodegreeCap C) (p : Rat) (hp : 0 ≤ p ∧ p ≤ 1)
    (tails : G.Vertex → Rat) (ht : ∀ w, 0 ≤ tails w ∧ tails w ≤ 1) :
    ∀ c ∈ conditionalCoordinates G v p hp tails ht, (Nibble.through G v).countP c.kills ≤ r*C := by
  intro c hc
  rcases List.mem_append.mp hc with m | m
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp m
    have hn : v ∉ G.verticesOf f := of_decide_eq_true (List.mem_filter.mp hf).2
    have u := union_count (G.verticesOf f) (Nibble.through G v) (fun w e => decide (w ∈ G.verticesOf e))
    have cs (w) (hw : w ∈ G.verticesOf f) :
        (Nibble.through G v).countP (fun e => decide (w ∈ G.verticesOf e)) ≤ C := by
      rw [through_count]
      exact cap v w (fun e => hn (e ▸ hw))
    have total := Nibble.sumBoundConst (G.verticesOf f) _ C cs
    exact Nat.le_trans u (Nat.le_trans total (Nat.mul_le_mul_right _ (rank f)))
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    have ne : w ≠ v := of_decide_eq_true (List.mem_filter.mp hw).2
    change (Nibble.through G v).countP (fun e => decide (w ∈ G.verticesOf e)) ≤ r*C
    rw [through_count]
    have h := Nat.mul_le_mul_right C (show 1≤r by omega)
    rw [Nat.one_mul] at h
    exact Nat.le_trans (cap v w ne.symm) h


private theorem subset_count {α : Type} [DecidableEq α] (xs ys : List α) (hx : xs.Nodup)
    (sub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp hx
    have hm : a ∈ ys := sub a (by simp)
    have hy : 0 < ys.length := List.length_pos_of_mem hm
    have hle := ih (ys.erase a) nd (by
      intro b hb
      have ne : b ≠ a := by intro eq; subst b; exact fresh hb
      apply (List.mem_erase_of_ne ne).2
      exact sub b (List.mem_cons_of_mem _ hb))
    rw [List.length_erase_of_mem hm] at hle
    simp only [List.length_cons]; omega

private theorem fin_range_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨?_,List.pairwise_map.mpr (ih.imp ?_)⟩
    · intro h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      have he := congrArg Fin.val eq
      simp at he
    · intro a b h eq
      exact h (Fin.succ_inj.mp eq)

private theorem weighted_hits {α : Type} (xs : List α) (f : α → Bool) (wt : α → Rat) (T : Rat)
    (cap : ∀ w ∈ xs, wt w ≤ T) :
    (xs.map (fun w => if f w then wt w else 0)).sum ≤ T*(xs.countP f : Rat) := by
  induction xs with
  | nil => simp [Rat.mul_zero]; exact Rat.le_refl
  | cons x xs ih =>
    have h := cap x (by simp)
    have it := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    cases f x <;> simp [Rat.natCast_add,Rat.mul_add,Rat.zero_add] <;> grind only

private theorem proposals_meeting (G : FiniteTypedHypergraph) (v : G.Vertex) (e : G.Edge)
    (D : Nat) (deg : ∀ w, G.degree w ≤ D) :
    let fs := (List.finRange G.edgeCount).filter (fun f => decide (v ∉ G.verticesOf f))
    fs.countP (fun f => (G.verticesOf f).any (fun w => decide (w ∈ G.verticesOf e))) ≤
      (G.verticesOf e).length*D := by
  dsimp only
  let fs := (List.finRange G.edgeCount).filter (fun f => decide (v ∉ G.verticesOf f))
  have swap (f : G.Edge) : (G.verticesOf f).any (fun w => decide (w ∈ G.verticesOf e)) =
      (G.verticesOf e).any (fun w => decide (w ∈ G.verticesOf f)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨w,hw,he⟩ => ⟨w,he,hw⟩,fun ⟨w,he,hw⟩ => ⟨w,hw,he⟩⟩
  simp only [swap]
  have sub (w : G.Vertex) : fs.countP (fun f => decide (w ∈ G.verticesOf f)) ≤ D := by
    apply Nat.le_trans _ (deg w)
    unfold fs FiniteTypedHypergraph.degree
    rw [List.countP_filter]
    apply List.countP_mono_left
    intro f _ h
    exact (Bool.and_eq_true_iff.mp h).1
  exact Nat.le_trans (union_count (G.verticesOf e) fs (fun w f => decide (w ∈ G.verticesOf f)))
    (Nibble.sumBoundConst _ _ _ (fun w _ => sub w))

/-- Each incident edge pays for at most rD possible competing proposals
and for at most r remaining vertex coins. -/
theorem graph_row_load (G : FiniteTypedHypergraph) (v : G.Vertex) (e : G.Edge) (r D : Nat)
    (rank : ∀ f, (G.verticesOf f).length ≤ r) (degree : ∀ w, G.degree w ≤ D)
    (p T : Rat) (hp : 0 ≤ p ∧ p ≤ 1) (hT : 0 ≤ T)
    (tails : G.Vertex → Rat) (ht : ∀ w, 0 ≤ tails w ∧ tails w ≤ 1) (bound : ∀ w, tails w ≤ T) :
    load (conditionalCoordinates G v p hp tails ht) e ≤ (r : Rat)*(p*(D : Rat)+T) := by
  let fs := (List.finRange G.edgeCount).filter (fun f => decide (v ∉ G.verticesOf f))
  let ws := (List.finRange G.vertexCount).filter (fun w => decide (w ≠ v))
  let hits := fun f => (G.verticesOf f).any (fun w => decide (w ∈ G.verticesOf e))
  let contains := fun w => decide (w ∈ G.verticesOf e)
  have fCount : fs.countP hits ≤ r*D := Nat.le_trans (proposals_meeting G v e D degree)
    (Nat.mul_le_mul_right D (rank e))
  have wCount : ws.countP contains ≤ r := by
    rw [List.countP_eq_length_filter]
    exact Nat.le_trans (subset_count _ (G.verticesOf e)
      (((fin_range_nodup G.vertexCount).sublist List.filter_sublist).sublist List.filter_sublist)
      (fun w hw => of_decide_eq_true (List.mem_filter.mp hw).2)) (rank e)
  have hb := weighted_hits ws contains tails T (fun w _ => bound w)
  have wp := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr wCount) hT
  have fp := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr fCount) hp.1
  rw [Rat.natCast_mul] at fp
  unfold load conditionalCoordinates
  rw [List.map_append,Nibble.sumAppend]
  simp only [List.map_map,Function.comp_def,proposalKiller,tailKiller]
  change (fs.map (fun f => if hits f then p else 0)).sum+
    (ws.map (fun w => if contains w then tails w else 0)).sum ≤ _
  rw [←weighted_column]
  grind only

/-- The full finite graph degree tail, conditional on v surviving. Here
degree means the number of its original incident edges left after rare
independent proposals and vertex tails. All incidence and bounded-change
estimates in the concentration step are proved from rank and codegree. -/
theorem post_degree_tail (G : FiniteTypedHypergraph) (v : G.Vertex) (r C D : Nat)
    (hr : 0<r) (rank : ∀ e, (G.verticesOf e).length ≤ r) (cap : G.CodegreeCap C)
    (deg : ∀ w, G.degree w ≤ D)
    (p T : Rat) (hp : 0 ≤ p ∧ p ≤ 1) (hT : 0 ≤ T)
    (tails : G.Vertex → Rat) (ht : ∀ w, 0 ≤ tails w ∧ tails w ≤ 1) (bound : ∀ w, tails w ≤ T)
    (x s : Rat) (j k : Nat) (hx : 0 ≤ x) (hs : 0 < s)
    (jump : 2*s*((r*C : Nat) : Rat) ≤ 1) (threshold : (j : Rat) ≤ s*x)
    (variance : 4*s^2*(((r*C : Nat) : Rat)*((G.degree v : Rat)*((r : Rat)*(p*(D : Rat)+T)))) ≤ (k : Rat)) :
    let es := Nibble.through G v
    let ks := conditionalCoordinates G v p hp tails ht
    let cs := ks.map (killerCoordinate es)
    let F := fun bits => (survivingCount es (fun _ => true) ks bits : Rat)
    (2 : Rat)^j * average cs (fun bits => if x ≤ F bits-average cs F then 1 else 0) ≤ (2 : Rat)^k := by
  let es := Nibble.through G v
  let coords := conditionalCoordinates G v p hp tails ht
  have mc := graph_column_cap G v r C hr rank cap p hp tails ht
  have vc := variance_from_incidence es coords ((r*C : Nat) : Rat) ((r : Rat)*(p*(D : Rat)+T))
    Rat.natCast_nonneg (fun c hc => Rat.natCast_le_natCast.mpr (mc c hc))
    (fun e _ => graph_row_load G v e r D rank deg p T hp hT tails ht bound)
  have hl : es.length=G.degree v := by simp [es,Nibble.through,FiniteTypedHypergraph.degree,List.countP_eq_length_filter]
  rw [hl] at vc
  apply surviving_edge_concentration _ _ _ _ _ _ _ hx hs _ threshold
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left vc (show 0 ≤ 4*s^2 by have := sqnn s; grind only)) variance
  · intro c hc
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (mc c hc))
      (show 0 ≤ 2*s by grind only)) jump

end NibbleTail

end NoFourCircle


namespace NoFourCircle

namespace NibbleProcess
open FiniteTypedHypergraph

private instance edgeDisjointDec (G : FiniteTypedHypergraph) (e f : G.Edge) :
    Decidable (G.EdgeDisjoint e f) := by
  unfold EdgeDisjoint
  infer_instance

private theorem disjoint_symm {G : FiniteTypedHypergraph} {e f : G.Edge}
    (h : G.EdgeDisjoint e f) : G.EdgeDisjoint f e := fun v hv he => h v he hv

/-- The combinatorial state holds the accepted matching and the surviving
edges. The initial live list has one entry for every edge index. -/
structure State (G : FiniteTypedHypergraph) where
  chosen : List G.Edge
  live : List G.Edge

def Sound {G : FiniteTypedHypergraph} (s : State G) : Prop :=
  G.IsMatching s.chosen ∧ s.live.Nodup ∧
  ∀ e ∈ s.chosen, ∀ f ∈ s.live, e ≠ f ∧ G.EdgeDisjoint e f

def initial (G : FiniteTypedHypergraph) : State G := ⟨[],List.finRange G.edgeCount⟩

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    refine ⟨?_,List.pairwise_map.mpr (ih.imp (fun hn he => hn (Fin.succ_inj.mp he)))⟩
    intro h
    obtain ⟨i,_,he⟩ := List.mem_map.mp h
    exact Fin.succ_ne_zero i he

theorem initial_sound (G : FiniteTypedHypergraph) : Sound (initial G) := by
  refine ⟨⟨.nil,by simp [initial]⟩,?_,by simp [initial]⟩
  exact finRange_nodup _

structure Choices (G : FiniteTypedHypergraph) where
  propose : G.Edge → Bool
  heads : G.Vertex → Bool

def Proposed {G : FiniteTypedHypergraph} (live : List G.Edge) (b : Choices G) := live.filter b.propose

def Accept {G : FiniteTypedHypergraph} (P : List G.Edge) (b : Choices G) (e : G.Edge) : Prop :=
    (∀ v ∈ G.verticesOf e, b.heads v = true) ∧
     ∀ f ∈ P, f ≠ e → G.EdgeDisjoint e f

instance {G : FiniteTypedHypergraph} (P : List G.Edge) (b : Choices G) (e : G.Edge) :
    Decidable (Accept P b e) := by unfold Accept; infer_instance

def Survive {G : FiniteTypedHypergraph} (P : List G.Edge) (b : Choices G) (e : G.Edge) : Prop :=
    e ∉ P ∧ (∀ v ∈ G.verticesOf e, b.heads v = true) ∧
      ∀ f ∈ P, G.EdgeDisjoint e f

instance {G : FiniteTypedHypergraph} (P : List G.Edge) (b : Choices G) (e : G.Edge) :
    Decidable (Survive P b e) := by unfold Survive; infer_instance

/-- On the positive-rank hypergraphs in Lemma 2.1, a proposed edge loses all
its vertices. The explicit e∉P condition also handles empty incidence lists. -/
def step {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) : State G :=
  let P := Proposed s.live b
  let accepted := P.filter (fun e => decide (Accept P b e))
  let next := s.live.filter (fun e => decide (Survive P b e))
  ⟨s.chosen++accepted,next⟩

theorem step_sound {G : FiniteTypedHypergraph} (s : State G) (h : Sound s) (b : Choices G) :
    Sound (step s b) := by
  let P := Proposed s.live b
  let accepted := P.filter (fun e => decide (Accept P b e))
  let next := s.live.filter (fun e => decide (Survive P b e))
  have hp : P.Sublist s.live := List.filter_sublist
  have ha : accepted.Sublist P := List.filter_sublist
  have hn : next.Sublist s.live := List.filter_sublist
  have aok {e : G.Edge} (he : e ∈ accepted) : Accept P b e :=
    of_decide_eq_true (List.mem_filter.mp he).2
  have nok {e : G.Edge} (he : e ∈ next) : Survive P b e :=
    of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨old,liveNd,cross⟩ := h
  change G.IsMatching (s.chosen++accepted) ∧ next.Nodup ∧ _
  refine ⟨⟨List.nodup_append.mpr ⟨old.1,(liveNd.sublist hp).sublist ha,
    fun e he f hf => (cross e he f (hp.subset (ha.subset hf))).1⟩,?_⟩,liveNd.sublist hn,?_⟩
  · intro e he f hf hne
    rcases List.mem_append.mp he with he | he <;> rcases List.mem_append.mp hf with hf | hf
    · exact old.2 e he f hf hne
    · exact (cross e he f (hp.subset (ha.subset hf))).2
    · exact disjoint_symm (cross f hf e (hp.subset (ha.subset he))).2
    · exact (aok he).2 f (ha.subset hf) hne.symm
  · intro e he f hf
    change e ∈ s.chosen++accepted at he
    rcases List.mem_append.mp he with he | he
    · exact cross e he f (hn.subset hf)
    · exact ⟨fun h => (nok hf).1 (h ▸ ha.subset he),
        disjoint_symm ((nok hf).2.2 e (ha.subset he))⟩

/-- The degree test checks every vertex on the residual hypergraph. -/
def degreeCheck {G : FiniteTypedHypergraph} (s : State G) (bound : G.Vertex → Rat) : Bool :=
  (List.finRange G.vertexCount).all (fun v => decide (
    ((s.live.countP (fun e => decide (v ∈ G.verticesOf e)) : Nat) : Rat) ≤ bound v))

/-- A failed round discards the complete output, including earlier accepted edges. -/
def run {G : FiniteTypedHypergraph} (s : State G) : List (Choices G × (G.Vertex → Rat)) → List G.Edge
  | [] => s.chosen
  | (b,bound)::rest =>
    let next := step s b
    if degreeCheck next bound then run next rest else []

theorem run_matching {G : FiniteTypedHypergraph} (s : State G) (h : Sound s)
    (rounds : List (Choices G × (G.Vertex → Rat))) : G.IsMatching (run s rounds) := by
  induction rounds generalizing s with
  | nil => exact h.1
  | cons x xs ih =>
    rcases x with ⟨b,cap⟩
    simp only [run]
    split
    · exact ih _ (step_sound s h b)
    · exact ⟨.nil,by simp⟩

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess

/-- An adaptive finite binary experiment with rational branch probabilities. -/
inductive Draw (α : Type) where
  | pure (value : α)
  | flip (p : Rat) (valid : 0 ≤ p ∧ p ≤ 1) (heads tails : Draw α)

def Draw.bind {α β : Type} (x : Draw α) (f : α → Draw β) : Draw β :=
  match x with
  | .pure a => f a
  | .flip p h a b => .flip p h (a.bind f) (b.bind f)

def Draw.atoms {α : Type} : Draw α → List (α × Rat)
  | .pure a => [(a,1)]
  | .flip p _ a b =>
    (a.atoms.map (fun z => (z.1,p*z.2))) ++ (b.atoms.map (fun z => (z.1,(1-p)*z.2)))

private theorem normalized_scale {α : Type} (xs : List (α × Rat)) (c : Rat) :
    ((xs.map (fun z => (z.1,c*z.2))).map Prod.snd).sum = c*(xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [Rat.mul_zero]
  | cons a xs ih => simp only [List.map_cons,List.sum_cons] at *; grind only

private theorem ratSumAppend (xs ys : List Rat) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp [Rat.zero_add]
  | cons a xs ih => simp only [List.cons_append,List.sum_cons,ih,Rat.add_assoc]

theorem Draw.normalized {α : Type} (x : Draw α) :
    (x.atoms.map Prod.snd).sum = 1 := by
  induction x with
  | pure a => simp [Draw.atoms,Rat.add_zero]
  | flip p hp a b ha hb =>
    simp only [Draw.atoms,List.map_append,ratSumAppend,normalized_scale,ha,hb]
    grind only

theorem Draw.positive {α : Type} (x : Draw α) (z : α × Rat) (hz : z ∈ x.atoms) : 0 ≤ z.2 := by
  induction x generalizing z with
  | pure a =>
    obtain rfl : z=(a,1) := by simpa [Draw.atoms] using hz
    change (0:Rat) ≤ 1
    grind only
  | flip p hp a b ha hb =>
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact Rat.mul_nonneg hp.1 (ha _ hv)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact Rat.mul_nonneg (by grind only) (hb _ hv)

def randomSubset {α : Type} (idx : List α) (p : α → Rat) (ok : ∀ x, 0≤p x ∧ p x≤1) :
    Draw (List α) :=
  match idx with
  | [] => .pure []
  | a::xs =>
    let rest := randomSubset xs p ok
    .flip (p a) (ok a) (rest.bind (fun L => .pure (a::L))) rest

/-- The head probabilities may depend on the current residual degrees. The
type allows any valid rational compensating coins. The schedule giving the
uniform matching lemma has further quantitative requirements. -/
structure Round (G : FiniteTypedHypergraph) where
  proposal : Rat
  proposalValid : 0 ≤ proposal ∧ proposal ≤ 1
  head : State G → G.Vertex → Rat
  headValid : ∀ s v, 0 ≤ head s v ∧ head s v ≤ 1
  nextCap : G.Vertex → Rat

def drawChoices {G : FiniteTypedHypergraph} (s : State G) (r : Round G) : Draw (Choices G) :=
  (randomSubset s.live (fun _ => r.proposal) (fun _ => r.proposalValid)).bind (fun proposed =>
    (randomSubset (List.finRange G.vertexCount) (r.head s) (r.headValid s)).bind (fun heads =>
      .pure ⟨(fun e => decide (e ∈ proposed)), (fun v => decide (v ∈ heads))⟩))

def runRandom {G : FiniteTypedHypergraph} (s : State G) (hs : Sound s) :
    List (Round G) → Draw {M : List G.Edge // G.IsMatching M}
  | [] => .pure ⟨s.chosen,hs.1⟩
  | r::rs =>
    (drawChoices s r).bind (fun b =>
      let next := step s b
      if degreeCheck next r.nextCap then runRandom next (step_sound s hs b) rs
      else .pure ⟨[],.nil,by simp⟩)

/-- The protocol gives a normalized probability law supported on matchings,
for every supplied finite schedule. This does not yet assert its spread. -/
def matchingLaw (G : FiniteTypedHypergraph) (rounds : List (Round G)) : G.MatchingLaw :=
  let tree := runRandom (initial G) (initial_sound G) rounds
  { atoms := tree.atoms.map (fun z => (z.1.val,z.2))
    matching := by
      intro z hz
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact a.1.property
    nonnegative := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact tree.positive _ ha
    totalMass := by simpa only [List.map_map,Function.comp_def] using tree.normalized }

end NibbleProcess

end NoFourCircle



namespace NoFourCircle.FourDirectionLaw

def sumBy {α : Type} (xs : List α) (f : α → Rat) : Rat := (xs.map f).sum

private theorem add_sum {α : Type} (xs : List α) (f g : α → Rat) :
    sumBy xs (fun a => f a+g a) = sumBy xs f + sumBy xs g := by
  induction xs with
  | nil => simp [sumBy]; grind only
  | cons a xs ih => simp only [sumBy,List.map_cons,List.sum_cons] at *; grind only

private theorem scale_sum {α : Type} (xs : List α) (c : Rat) (f : α → Rat) :
    sumBy xs (fun a => c*f a) = c*sumBy xs f := by
  induction xs with
  | nil => simp [sumBy,Rat.mul_zero]
  | cons a xs ih => simp only [sumBy,List.map_cons,List.sum_cons] at *; grind only

private theorem zero_sum {α : Type} (xs : List α) :
    sumBy xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change 0+sumBy xs (fun _ => 0)=0; rw [ih,Rat.zero_add]

def present {α : Type} [DecidableEq α] (chosen targets : List α) : Rat :=
  if targets.all (fun a => decide (a ∈ chosen)) then 1 else 0

private theorem present_cons {α : Type} [DecidableEq α] (chosen : List α) (a : α) (I : List α) :
    present chosen (a::I) = present chosen I * present chosen [a] := by
  by_cases hm : a ∈ chosen <;> cases hh : I.all (fun a => decide (a ∈ chosen)) <;>
    simp [present,hm,hh,Rat.mul_zero]

abbrev Stencil (α : Type) := List (α × Rat)

/-- One factor 1+sum (K−1) 1_u in the second-layer weight. -/
def lineFactor {α : Type} [DecidableEq α] (M : List α) (line : Stencil α) : Rat :=
  1 + sumBy line (fun pc => pc.2*present M [pc.1])

def productWeight {α : Type} [DecidableEq α] (M : List α) : List (Stencil α) → Rat
  | [] => 1
  | line::ls => lineFactor M line * productWeight M ls

/-- Evaluate the polynomial from actual multi-site inclusion masses. Each
additional mark is adjoined to the prescribed family. This convention also
treats repeated points exactly since their inclusion indicator is idempotent. -/
def evaluate {α : Type} (joint : List α → Rat) (I : List α) : List (Stencil α) → Rat
  | [] => joint I
  | line::ls => evaluate joint I ls +
       sumBy line (fun pc => pc.2 * evaluate joint (pc.1::I) ls)

private theorem eval_atom {α : Type} [DecidableEq α] (M I : List α) (ls : List (Stencil α)) :
    evaluate (present M) I ls = present M I * productWeight M ls := by
  induction ls generalizing I with
  | nil => simp [evaluate,productWeight,Rat.mul_one]
  | cons line ls ih =>
    have he : sumBy line (fun pc => pc.2*evaluate (present M) (pc.1::I) ls) =
       (present M I * productWeight M ls)*sumBy line (fun pc => pc.2*present M [pc.1]) := by
      rw [←scale_sum]
      unfold sumBy
      congr 1
      apply List.map_congr_left
      intro pc _
      rw [ih,present_cons]
      grind only
    simp only [evaluate,productWeight,lineFactor]
    rw [he,ih]
    grind only

private theorem eval_superpose {α : Type} (f g : List α → Rat) (c : Rat)
    (I : List α) (ls : List (Stencil α)) :
    evaluate (fun v => c*f v+g v) I ls = c*evaluate f I ls+evaluate g I ls := by
  induction ls generalizing I with
  | nil => rfl
  | cons line ls ih =>
    have he : sumBy line (fun pc => pc.2 * evaluate (fun v => c*f v+g v) (pc.1::I) ls) =
       c*sumBy line (fun pc => pc.2*evaluate f (pc.1::I) ls)+
       sumBy line (fun pc => pc.2*evaluate g (pc.1::I) ls) := by
      rw [←scale_sum,←add_sum]
      unfold sumBy
      congr 1
      apply List.map_congr_left
      intro pc _
      rw [ih]
      grind only
    simp only [evaluate]
    rw [he,ih]
    grind only

private theorem evaluate_zero {α : Type} (ls : List (Stencil α)) (I : List α) :
    evaluate (fun _ => 0) I ls = 0 := by
  induction ls generalizing I with
  | nil => rfl
  | cons line ls ih => simp only [evaluate,ih,Rat.mul_zero,zero_sum,Rat.zero_add]

def jointMass {α Ω : Type} [DecidableEq α] (xs : List Ω) (w : Ω → Rat)
    (chosen : Ω → List α) (I : List α) : Rat :=
  sumBy xs (fun o => w o*present (chosen o) I)

/-- Exact averaging on a single old history law, before all asymptotic
approximations in Lemma 3.1. The root event and all of the line factors
are evaluated on the same atom. -/
theorem weighted_joint_expansion {α Ω : Type} [DecidableEq α] (xs : List Ω)
    (w : Ω → Rat) (chosen : Ω → List α) (I : List α) (ls : List (Stencil α)) :
    sumBy xs (fun o => w o*(present (chosen o) I * productWeight (chosen o) ls)) =
      evaluate (jointMass xs w chosen) I ls := by
  induction xs with
  | nil =>
    change 0 = evaluate (fun _ => 0) I ls
    rw [evaluate_zero]
  | cons a xs ih =>
    change w a*(present (chosen a) I * productWeight (chosen a) ls) + _ =
      evaluate (fun J => w a*present (chosen a) J + jointMass xs w chosen J) I ls
    rw [eval_superpose,eval_atom,←ih]
    rfl

end NoFourCircle.FourDirectionLaw


namespace NoFourCircle
/-! ### Independent subset sampling and the target cylinder of the actual step -/
namespace NibbleProcess

def Draw.expect {α : Type} (f : α → Rat) : Draw α → Rat
  | .pure a => f a
  | .flip p _ a b => p*a.expect f+(1-p)*b.expect f

theorem Draw.expect_bind {α β : Type} (x : Draw α) (f : α → Draw β) (g : β → Rat) :
    (x.bind f).expect g = x.expect (fun i => (f i).expect g) := by
  induction x with
  | pure _ => rfl
  | flip p hp a b ia ib => simp only [Draw.bind,Draw.expect,ia,ib]

private theorem Draw.expect_scale {α : Type} (x : Draw α) (c : Rat) (f : α → Rat) :
    x.expect (fun a => c*f a)=c*x.expect f := by
  induction x with
  | pure _ => rfl
  | flip p hp a b ia ib => simp only [Draw.expect,ia,ib]; grind only

private def Draw.every {α : Type} (P : α → Prop) : Draw α → Prop
  | .pure a => P a
  | .flip _ _ a b => a.every P ∧ b.every P

private theorem Draw.every_bind {α β : Type} (x : Draw α) (f : α → Draw β) (P : β → Prop) :
    (x.bind f).every P ↔ x.every (fun i => (f i).every P) := by
  induction x with
  | pure _ => rfl
  | flip p hp a b ia ib => simp only [Draw.bind,Draw.every,ia,ib]

private theorem Draw.every_imp {α : Type} (x : Draw α) {A B : α → Prop}
    (h : x.every A) (im : ∀ a, A a → B a) : x.every B := by
  induction x with
  | pure a => exact im a h
  | flip p hp a b ia ib => exact ⟨ia h.1,ib h.2⟩

private theorem Draw.expect_congr_on {α : Type} (x : Draw α) {f g : α → Rat}
    (h : x.every (fun a => f a=g a)) : x.expect f=x.expect g := by
  induction x with
  | pure a => exact h
  | flip p hp a b ia ib => simp only [Draw.expect,ia h.1,ib h.2]

private theorem sampled_sublists {α : Type} (xs : List α) (p : α → Rat)
    (ok : ∀ a, 0≤p a ∧ p a≤1) : (randomSubset xs p ok).every (fun ys => ys.Sublist xs) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons a xs ih =>
    change _ ∧ _
    constructor
    · apply (Draw.every_bind _ _ _).mpr
      exact Draw.every_imp _ ih (fun ys h => List.Sublist.cons₂ a h)
    · exact Draw.every_imp _ ih (fun ys h => List.Sublist.cons a h)

def satisfies {α : Type} (xs : List α) (req : α → Option Bool) (bits : α → Bool) : Bool :=
  xs.all (fun a => Nibble.allows (req a) (bits a))

def indicator (b : Bool) : Rat := if b then 1 else 0

private theorem ind_and (a b : Bool) : indicator (a&&b)=indicator a*indicator b := by
  cases a <;> cases b <;> simp [indicator]

theorem randomSubset_cylinder {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (p : α → Rat) (ok : ∀ a, 0≤p a ∧ p a≤1) (req : α → Option Bool) :
    (randomSubset xs p ok).expect (fun A => indicator (satisfies xs req (fun a => decide (a∈A)))) =
      Nibble.cylinder (xs.map (fun a => ⟨p a,req a⟩)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let rest := randomSubset xs p ok
    let aval := fun (ys : List α) => indicator (satisfies xs req (fun b => decide (b∈ys)))
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    let pred := fun (ys : List α) => indicator (satisfies (a::xs) req (fun b => decide (b∈ys)))
    have left : (rest.bind (fun ys => .pure (a::ys))).expect pred =
        indicator (Nibble.allows (req a) true)*rest.expect aval := by
      rw [Draw.expect_bind,←Draw.expect_scale]
      apply Draw.expect_congr_on
      apply Draw.every_imp _ (sampled_sublists xs p ok)
      intro ys _
      have eq : xs.all (fun b => Nibble.allows (req b) (decide (b∈a::ys))) =
          xs.all (fun b => Nibble.allows (req b) (decide (b∈ys))) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        apply forall_congr'
        intro b
        by_cases hb : b ∈ xs
        · have ne : b≠a := by intro e; subst b; exact fresh hb
          simp [hb,ne]
        · simp [hb]
      simp only [pred,Draw.expect,satisfies,aval,List.all_cons,List.mem_cons_self,decide_true,eq,ind_and]
    have right : rest.expect pred=indicator (Nibble.allows (req a) false)*rest.expect aval := by
      rw [←Draw.expect_scale]
      apply Draw.expect_congr_on
      apply Draw.every_imp _ (sampled_sublists xs p ok)
      intro ys hy
      have ha : a∉ys := fun hm => fresh (hy.subset hm)
      simp only [pred,satisfies,aval,List.all_cons,ha,decide_false,ind_and]
    change p a*(rest.bind (fun ys => .pure (a::ys))).expect pred+(1-p a)*rest.expect pred=_
    rw [left,right]
    have htail : rest.expect aval=_ := ih nd'
    rw [htail,List.map_cons,Nibble.cylinder_cons]
    cases h : req a with
    | none => simp [Nibble.allows,indicator]; grind only
    | some b => cases b <;> simp [Nibble.allows,indicator,Rat.add_zero,Rat.zero_add,Rat.mul_zero]

/-- The concrete choices drawn at a real live state have exactly the
independent cylinder probability, for arbitrary required edge and vertex bits. -/
theorem drawChoices_cylinder {G : FiniteTypedHypergraph} (s : State G) (nd : s.live.Nodup) (r : Round G)
    (edges : G.Edge → Option Bool) (vertices : G.Vertex → Option Bool) :
    (drawChoices s r).expect (fun b => indicator
      (satisfies s.live edges b.propose && satisfies (List.finRange G.vertexCount) vertices b.heads)) =
    Nibble.cylinder (s.live.map (fun e => ⟨r.proposal,edges e⟩) ++
      (List.finRange G.vertexCount).map (fun v => ⟨r.head s v,vertices v⟩)) := by
  let V := List.finRange G.vertexCount
  let ES := randomSubset s.live (fun _ => r.proposal) (fun _ => r.proposalValid)
  let VS := randomSubset V (r.head s) (r.headValid s)
  let I := fun (E : List G.Edge) => indicator (satisfies s.live edges (fun e => decide (e∈E)))
  let J := fun (A : List G.Vertex) => indicator (satisfies V vertices (fun v => decide (v∈A)))
  have equation (E : List G.Edge) :
      (VS.bind (fun A => Draw.pure (⟨fun e => decide (e∈E),fun v => decide (v∈A)⟩ : Choices G))).expect
      (fun b => indicator (satisfies s.live edges b.propose && satisfies V vertices b.heads)) =
        (VS.expect J)*I E := by
    rw [Draw.expect_bind]
    simp only [Draw.expect,ind_and]
    change VS.expect (fun A => I E*J A) = _
    rw [Draw.expect_scale,Rat.mul_comm]
  unfold drawChoices
  rw [Draw.expect_bind,Nibble.cylinder_append]
  change ES.expect _ = _
  change ES.expect (fun E => (VS.bind (fun A => Draw.pure (⟨fun e => decide (e∈E),fun v => decide (v∈A)⟩ : Choices G))).expect
      (fun b => indicator (satisfies s.live edges b.propose && satisfies V vertices b.heads))) = _
  simp only [equation]
  rw [Draw.expect_scale]
  have e0 := randomSubset_cylinder s.live nd (fun _ => r.proposal) (fun _ => r.proposalValid) edges
  have v0 := randomSubset_cylinder V (finRange_nodup _) (r.head s) (r.headValid s) vertices
  change ES.expect I=_ at e0
  change VS.expect J=_ at v0
  rw [v0,e0,Rat.mul_comm]

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
/-! ### Target assignments in the actual transition -/
namespace NibbleProcess

def targetVertices (G : FiniteTypedHypergraph) (targets : List G.Edge) : List G.Vertex :=
  targets.flatMap G.verticesOf

def meetsTargets (G : FiniteTypedHypergraph) (targets : List G.Edge) (f : G.Edge) : Bool :=
  (G.verticesOf f).any (fun v => decide (v ∈ targetVertices G targets))

def proposalRequirement (G : FiniteTypedHypergraph) (targets : List G.Edge)
    (due : G.Edge → Bool) (e : G.Edge) : Option Bool :=
  if due e then some true else if meetsTargets G targets e then some false else none

def headRequirement (G : FiniteTypedHypergraph) (targets : List G.Edge) (v : G.Vertex) : Option Bool :=
  if v ∈ targetVertices G targets then some true else none

def obligations {G : FiniteTypedHypergraph} (s : State G) (b : Choices G)
    (targets : List G.Edge) (due : G.Edge → Bool) : Bool :=
  satisfies s.live (proposalRequirement G targets due) b.propose &&
    satisfies (List.finRange G.vertexCount) (headRequirement G targets) b.heads

/-- This expresses acceptance for this very round (before appending to
the old matching), and survival through this particular transition. -/
def assigned {G : FiniteTypedHypergraph} (s : State G) (b : Choices G)
    (targets : List G.Edge) (due : G.Edge → Bool) : Prop :=
  ∀ e ∈ targets, if due e then e ∈ Proposed s.live b ∧ Accept (Proposed s.live b) b e
    else Survive (Proposed s.live b) b e

instance {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) (targets : List G.Edge)
    (due : G.Edge → Bool) : Decidable (assigned s b targets due) := by
  unfold assigned
  infer_instance

private theorem meet_iff {G : FiniteTypedHypergraph} {targets : List G.Edge} {f : G.Edge} :
    meetsTargets G targets f=true ↔ ∃ e ∈ targets, ∃ w ∈ G.verticesOf e, w ∈ G.verticesOf f := by
  simp only [meetsTargets,List.any_eq_true,decide_eq_true_eq,targetVertices,List.mem_flatMap]
  exact ⟨fun ⟨w,hw,e,he,hv⟩ => ⟨e,he,w,hv,hw⟩,fun ⟨e,he,w,hv,hw⟩ => ⟨w,hw,e,he,hv⟩⟩

/-- For disjoint, nonempty targets present in the state, the product-space
cylinder is exactly the event of accepting those due and keeping all
the others alive. No degree check has yet been applied. -/
theorem obligations_iff_assigned {G : FiniteTypedHypergraph} (s : State G) (b : Choices G)
    (targets : List G.Edge) (due : G.Edge → Bool) (matching : G.IsMatching targets)
    (inside : ∀ e ∈ targets, e ∈ s.live)
    (nonempty : ∀ e ∈ targets, G.verticesOf e ≠ [])
    (due_in : ∀ e, due e = true → e ∈ targets) :
    obligations s b targets due=true ↔ assigned s b targets due := by
  change (s.live.all (fun e => _) && (List.finRange G.vertexCount).all (fun v => _))=true ↔ _
  rw [Bool.and_eq_true]
  simp only [List.all_eq_true,List.mem_finRange,forall_const]
  constructor
  · rintro ⟨edges,vertices⟩ e he
    have hd (v) (hv : v ∈ G.verticesOf e) : b.heads v = true := by
      have h := vertices v
      have hmem : v ∈ targetVertices G targets := List.mem_flatMap.mpr ⟨e,he,hv⟩
      simpa [headRequirement,hmem,Nibble.allows] using h
    have classify (f) (hf : f ∈ Proposed s.live b) (w) (we : w ∈ G.verticesOf e)
        (wf : w ∈ G.verticesOf f) : due f=true := by
      have fi := List.mem_filter.mp hf
      have h := edges f fi.1
      have meet := meet_iff.mpr ⟨e,he,w,we,wf⟩
      cases dh : due f with
      | true => rfl
      | false => simp [proposalRequirement,dh,meet,Nibble.allows,fi.2] at h
    cases d : due e with
    | true =>
      simp only [if_true]
      have h := edges e (inside _ he)
      have hp : b.propose e=true := by simpa [proposalRequirement,d,Nibble.allows] using h
      refine ⟨List.mem_filter.mpr ⟨inside _ he,hp⟩,hd,?_⟩
      intro f hf ne w hw hfw
      have hf' := due_in f (classify f hf w hw hfw)
      exact matching.2 e he f hf' ne.symm w hw hfw
    | false =>
      simp only [Bool.false_eq_true,if_false]
      refine ⟨?_,hd,?_⟩
      · intro hp
        obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ (nonempty _ he)
        have z := classify e hp w hw hw
        simp [d] at z
      · intro f hf w hw hfw
        have df := classify f hf w hw hfw
        have ne : e≠f := by rintro rfl; simp [d] at df
        exact matching.2 e he f (due_in _ df) ne w hw hfw
  · intro ha
    constructor
    · intro f hf
      by_cases d : due f=true
      · have h := ha f (due_in f d)
        simp only [d,if_true] at h
        have p := (List.mem_filter.mp h.1).2
        simp [proposalRequirement,d,p,Nibble.allows]
      · cases hm : meetsTargets G targets f with
        | false => simp [proposalRequirement,d,hm,Nibble.allows]
        | true =>
          obtain ⟨e,he,w,we,wf⟩ := meet_iff.mp hm
          have out : b.propose f=false := by
            cases hp : b.propose f with
            | false => rfl
            | true =>
              have hP : f ∈ Proposed s.live b := List.mem_filter.mpr ⟨hf,hp⟩
              have z := ha e he
              cases ed : due e with
              | false =>
                simp only [ed,Bool.false_eq_true,if_false] at z
                exact False.elim (z.2.2 f hP w we wf)
              | true =>
                simp only [ed,if_true] at z
                have ne : f≠e := by rintro rfl; exact d ed
                exact False.elim (z.2.2 f hP ne w we wf)
          simp [proposalRequirement,d,hm,out,Nibble.allows]
    · intro v
      by_cases hv : v ∈ targetVertices G targets
      · obtain ⟨e,he,we⟩ := List.mem_flatMap.mp hv
        have z := ha e he
        have q : b.heads v=true := by
          cases ed : due e <;> simp only [ed,Bool.false_eq_true,if_false,if_true] at z
          · exact z.2.1 v we
          · exact z.2.1 v we
        simp [headRequirement,hv,Nibble.allows,q]
      · simp [headRequirement,hv,Nibble.allows]

/-- Consequently the actual single-round success probability has the
product cylinder given by the edge and vertex constraints. -/
theorem assigned_probability {G : FiniteTypedHypergraph} (s : State G) (nd : s.live.Nodup)
    (r : Round G) (targets : List G.Edge) (due : G.Edge → Bool)
    (matching : G.IsMatching targets) (inside : ∀ e ∈ targets, e∈s.live)
    (nonempty : ∀ e ∈ targets, G.verticesOf e ≠ []) (due_in : ∀ e, due e=true → e ∈ targets) :
    (drawChoices s r).expect (fun b => indicator (decide (assigned s b targets due))) =
      Nibble.cylinder (s.live.map (fun e => ⟨r.proposal,proposalRequirement G targets due e⟩) ++
        (List.finRange G.vertexCount).map (fun v => ⟨r.head s v,headRequirement G targets v⟩)) := by
  have hx (b : Choices G) : decide (assigned s b targets due)=obligations s b targets due := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact (obligations_iff_assigned s b targets due matching inside nonempty due_in).symm
  simpa only [hx,obligations] using drawChoices_cylinder s nd r
    (proposalRequirement G targets due) (headRequirement G targets)

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
/-! ## A rational type-dependent schedule

The binomial inequality allows the choice q = 1−pD_i in place of the
real power (1−p)^D_i used in Section 2. The head probabilities are rational,
and the cumulative survival z_i then has an exact arithmetic formula. -/
namespace NibbleSchedule

def geometricTime (η : Rat) : Nat → Rat
  | 0 => 0
  | t+1 => geometricTime η t + (1+η)^t

def z (θ h η : Rat) (t : Nat) : Rat := 1-θ*h*geometricTime η t

def slotProduct {I : Type} (slots : List I) (f : I → Rat) : Rat :=
  Nibble.product (slots.map f)

def P {I : Type} (slots : List I) (θ : I → Rat) (h η : Rat) (t : Nat) : Rat :=
  slotProduct slots (fun i => z (θ i) h η t)

def probability {I : Type} (slots : List I) (θ : I → Rat) (h η D : Rat) (t : Nat) : Rat :=
  h / (D*P slots θ h η t)

def capacity {I : Type} (slots : List I) (θ : I → Rat) (h η D : Rat) (t : Nat) (i : I) : Rat :=
  θ i*D*(1+η)^t*P slots θ h η t / z (θ i) h η t

def q {I : Type} (slots : List I) (θ : I → Rat) (h η D : Rat) (t : Nat) (i : I) : Rat :=
  1-probability slots θ h η D t*capacity slots θ h η D t i

private theorem factor_product {I : Type} (slots : List I) (f g c : I → Rat)
    (rec : ∀ i ∈ slots, c i=f i*g i) : slotProduct slots c=slotProduct slots f*slotProduct slots g := by
  induction slots with
  | nil => simp [slotProduct,Nibble.product]
  | cons i is ih =>
    have hr := rec i (by simp)
    have ht := ih (fun j hj => rec j (List.mem_cons_of_mem _ hj))
    change c i*slotProduct is c=(f i*slotProduct is f)*(g i*slotProduct is g)
    rw [hr,ht]; grind only

theorem z_recurrence {I : Type} (slots : List I) (θ : I → Rat) (h η D : Rat) (t : Nat) (i : I)
    (hd : D*P slots θ h η t ≠ 0) (hz : z (θ i) h η t ≠ 0) :
    z (θ i) h η (t+1)=z (θ i) h η t*q slots θ h η D t i := by
  let p := probability slots θ h η D t
  let d := capacity slots θ h η D t i
  let zz := z (θ i) h η t
  let A := (1+η)^t
  let pr := P slots θ h η t
  have pp : p*(D*pr)=h := Rat.div_mul_cancel hd
  have cc : d*zz=θ i*D*A*pr := Rat.div_mul_cancel hz
  have reduced : p*d*zz=θ i*h*A := by
    calc
      _ = p*(d*zz) := by grind only
      _ = (p*(D*pr))*(θ i*A) := by rw [cc]; grind only
      _ = _ := by rw [pp]; grind only
  have drop : z (θ i) h η (t+1) = zz-θ i*h*A := by
    simp only [z,geometricTime,zz,A]; grind only
  change _=zz*(1-p*d)
  rw [drop,←reduced]; grind only

theorem common_product_recurrence {I : Type} (slots : List I) (θ : I → Rat) (h η D : Rat) (t : Nat)
    (hd : D*P slots θ h η t≠0) (nz : ∀ i ∈ slots, z (θ i) h η t ≠ 0) :
    P slots θ h η (t+1) = P slots θ h η t * slotProduct slots (q slots θ h η D t) :=
  factor_product slots _ _ _ (fun i hi => z_recurrence slots θ h η D t i hd (nz i hi))

/-- The exact type-capacity update, in division-free form. -/
theorem capacity_recurrence {I : Type} (slots : List I) (θ : I → Rat) (h η D : Rat) (t : Nat) (i : I)
    (hd : D*P slots θ h η t≠0) (nz : ∀ j ∈ slots, z (θ j) h η t ≠ 0)
    (hz : z (θ i) h η t ≠ 0) (hn : z (θ i) h η (t+1) ≠ 0) :
    capacity slots θ h η D (t+1) i*q slots θ h η D t i =
      capacity slots θ h η D t i*(1+η)*slotProduct slots (q slots θ h η D t) := by
  let p := P slots θ h η t
  let qprod := slotProduct slots (q slots θ h η D t)
  let cap := capacity slots θ h η D t i
  let next := capacity slots θ h η D (t+1) i
  let zz := z (θ i) h η t
  let qv := q slots θ h η D t i
  have rc : cap*zz=θ i*D*(1+η)^t*p := Rat.div_mul_cancel hz
  have rn : next*z (θ i) h η (t+1)=θ i*D*(1+η)^(t+1)*P slots θ h η (t+1) := Rat.div_mul_cancel hn
  rw [z_recurrence slots θ h η D t i hd hz,common_product_recurrence slots θ h η D t hd nz,
      Rat.pow_succ] at rn
  change next*(zz*qv)=θ i*D*((1+η)^t*(1+η))*(p*qprod) at rn
  have eq : (next*qv)*zz=(cap*(1+η)*qprod)*zz := by
    calc
      _ = next*(zz*qv) := by grind only
      _ = (cap*zz)*((1+η)*qprod) := by rw [rn,rc]; grind only
      _ = _ := by grind only
  have undo := congrArg (fun a : Rat => a/zz) eq
  change (next*qv)*zz/zz=(cap*(1+η)*qprod)*zz/zz at undo
  have nn : zz ≠ 0 := hz
  rw [Rat.mul_div_cancel nn,Rat.mul_div_cancel nn] at undo
  exact undo

/-- A valid coin is provided at every state, including states outside the
degree bound. On all admissible histories its value is the exact quotient. -/
def compensated (p q : Rat) (degree : Nat) : Rat := min 1 (max 0 (q/(1-p)^degree))

theorem compensated_valid (p q : Rat) (d : Nat) :
    0 ≤ compensated p q d ∧ compensated p q d ≤ 1 := by
  simp only [compensated,Rat.min_def,Rat.max_def]
  split <;> split <;> grind only

theorem exact_compensation (p cap : Rat) (degree : Nat) (hp : 0 ≤ p ∧ p < 1)
    (qnonnegative : 0 ≤ 1-p*cap) (degreeCap : (degree : Rat) ≤ cap) :
    compensated p (1-p*cap) degree*(1-p)^degree=1-p*cap := by
  let denom := (1-p)^degree
  let want := 1-p*cap
  have hden : 0 < denom := Rat.pow_pos (by grind only)
  have b := Nibble.power_survival_lower p ⟨hp.1,Rat.le_of_lt hp.2⟩ degree
  have c := Rat.mul_le_mul_of_nonneg_left degreeCap hp.1
  have hle : want ≤ denom := by
    change 1-p*cap ≤ (1-p)^degree
    apply Rat.le_trans _ b; grind only
  have eq : want/denom*denom=want := Rat.div_mul_cancel (Rat.ne_of_gt hden)
  have hpos : 0 ≤ want/denom := by
    rw [Rat.div_def]; exact Rat.mul_nonneg qnonnegative (Rat.le_of_lt (Rat.inv_pos.mpr hden))
  have hu : want/denom ≤ 1 := Rat.le_of_mul_le_mul_right (by rw [eq,Rat.one_mul]; exact hle) hden
  change min 1 (max 0 (want/denom))*denom=want
  rw [Rat.max_def,if_pos hpos,Rat.min_def]
  split
  next high =>
    have e := Rat.le_antisymm hu high
    exact e ▸ eq
  next => exact eq

/-- For this rational schedule the cumulative type survival is
z_i(t)=1−theta_i h Σ_{a<t}(1+η)^a by definition. A bound on this
single common sum controls all type trajectories. -/
theorem cumulative_lower (θ h η b : Rat) (t : Nat) (theta : 0≤θ)
    (elapsed : h*geometricTime η t ≤ 1-b) :
    1-θ*(1-b) ≤ z θ h η t := by
  have h0 := Rat.mul_le_mul_of_nonneg_left elapsed theta
  unfold z; grind only

end NibbleSchedule

end NoFourCircle


namespace NoFourCircle
namespace NibbleSchedule

private theorem slot_product_perm {I : Type} {xs ys : List I} (f : I → Rat) (h : xs.Perm ys) :
    slotProduct xs f = slotProduct ys f := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    exact congrArg (f x*·) ih
  | swap x y zs =>
    change f y*(f x*_) = f x*(f y*_)
    grind only
  | trans _ _ ih jh => exact ih.trans jh

/-- The common slot list depends only on the type counts. -/
def canonicalSlots (G : FiniteTypedHypergraph) (k : G.VertexType → Nat) : List G.VertexType :=
  (List.finRange G.typeCount).flatMap (fun i => List.replicate (k i) i)

private theorem count_canonical {I : Type} [DecidableEq I] (xs : List I) (k : I → Nat) (i : I) :
    (xs.flatMap (fun j => List.replicate (k j) j)).count i = xs.count i*k i := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    by_cases eq : j=i
    · subst j; simp [ih,Nat.add_mul,Nat.add_comm]
    · simp [ih,eq,List.count_replicate]

theorem fixed_product (G : FiniteTypedHypergraph) (k : G.VertexType → Nat) (fixed : G.FixedSlots k)
    (e : G.Edge) (f : G.VertexType → Rat) :
    Nibble.product ((G.verticesOf e).map (fun v => f (G.vertexType v))) =
      slotProduct (canonicalSlots G k) f := by
  have hperm : ((G.verticesOf e).map G.vertexType).Perm (canonicalSlots G k) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [canonicalSlots,count_canonical,(NibbleTail.fin_range_nodup G.typeCount).count]
    simp only [List.mem_finRange,if_true,Nat.one_mul]
    have particular := fixed e i
    change _ = k i
    rw [List.count_eq_countP,List.countP_map]
    rw [←particular]
    apply List.countP_congr
    intros
    simp
  simpa [slotProduct,List.map_map,Function.comp_def] using slot_product_perm f hperm

/-- The head law used directly in the existing sampler. If a state exceeds
a cap, clipping still produces a legitimate law on all future choices. -/
def scheduledRound (G : FiniteTypedHypergraph) (k : G.VertexType → Nat) (θ : G.VertexType → Rat)
    (h η D : Rat) (t : Nat)
    (validP : 0 ≤ probability (canonicalSlots G k) θ h η D t ∧
      probability (canonicalSlots G k) θ h η D t ≤ 1) : NibbleProcess.Round G :=
  let slots := canonicalSlots G k
  let p := probability slots θ h η D t
  { proposal := p
    proposalValid := validP
    head := fun state v => compensated p (q slots θ h η D t (G.vertexType v))
      (state.live.countP (fun e => decide (v ∈ G.verticesOf e)))
    headValid := fun _ _ => compensated_valid _ _ _
    nextCap := fun v => capacity slots θ h η D (t+1) (G.vertexType v) }

/-- All edges of this state have exactly the same product of marginal
survivals Q_t. This identity uses actual degrees in the live edge set. -/
theorem round_common_marginals (G : FiniteTypedHypergraph) (k : G.VertexType → Nat)
    (fixed : G.FixedSlots k) (θ : G.VertexType → Rat) (h η D : Rat) (t : Nat)
    (hp : 0 ≤ probability (canonicalSlots G k) θ h η D t ∧
      probability (canonicalSlots G k) θ h η D t < 1)
    (state : NibbleProcess.State G)
    (cap : ∀ v, (state.live.countP (fun e => decide (v ∈ G.verticesOf e)) : Rat) ≤
        capacity (canonicalSlots G k) θ h η D t (G.vertexType v))
    (qpos : ∀ i, 0 ≤ q (canonicalSlots G k) θ h η D t i) (e : G.Edge) :
    let slots := canonicalSlots G k
    let r := scheduledRound G k θ h η D t ⟨hp.1,Rat.le_of_lt hp.2⟩
    Nibble.product ((G.verticesOf e).map (fun v => r.head state v *
      (1-r.proposal)^(state.live.countP (fun f => decide (v ∈ G.verticesOf f))))) =
      slotProduct slots (q slots θ h η D t) := by
  dsimp only
  rw [←fixed_product G k fixed e]
  congr 1
  apply List.map_congr_left
  intro v _
  exact exact_compensation _ _ _ hp (qpos _) (cap v)

end NibbleSchedule

end NoFourCircle


namespace NoFourCircle
/-! ### Lower bound for the common product with growing type rank -/
namespace NibbleSchedule

private theorem twice_margin (t : Rat) (lo : 0 ≤ t) (hi : 2*t ≤ 1) :
    1 ≤ (1-t)*(1+2*t) := by
  have h := Rat.mul_nonneg lo (show 0 ≤ 1-2*t by grind only)
  grind only

private theorem shift_cost {Q : Nat} (x : Rat) (nn : 0 ≤ x)
    (dvd : x.den ∣ Q) :
    ((NibbleTail.scaleInt Q x).toNat : Rat) = (Q : Rat)*x := by
  have e := NibbleTail.scaleInt_spec Q x dvd
  have p := Rat.mul_nonneg (Rat.natCast_nonneg (a := Q)) nn
  have hz : 0 ≤ NibbleTail.scaleInt Q x :=
    Rat.intCast_le_intCast.mp (by change (0:Rat) ≤ _; rw [e]; exact p)
  rw [←Rat.intCast_natCast (NibbleTail.scaleInt Q x).toNat,Int.toNat_of_nonneg hz,e]

private theorem weak_aux (Q : Nat) (δ : Rat) (eqn : 2*(Q : Rat)*δ=1) (hd : 0 ≤ δ)
    (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x ∧ 2*x ≤ 1 ∧ x.den ∣ Q) :
    let terms := xs.map (fun x => (NibbleTail.scaleInt Q x).toNat)
    ((terms.sum : Nat) : Rat)=(Q : Rat)*xs.sum ∧
      1 ≤ Nibble.product (xs.map (fun x => 1-x)) * (1+δ)^(4*terms.sum) := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Rat.natCast_ofNat,Rat.mul_zero,Nibble.product,Nat.mul_zero,Rat.pow_zero,
      Rat.one_mul, true_and]
    exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨xl,xh,xd⟩ := h x (by simp)
    let u := (NibbleTail.scaleInt Q x).toNat
    let rest := (xs.map (fun z => (NibbleTail.scaleInt Q z).toNat)).sum
    let val := Nibble.product (xs.map (fun z => 1-z))
    obtain ⟨charge,lower⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have equivalent : (u : Rat)=(Q : Rat)*x := shift_cost x xl xd
    have poly := NibbleTail.lower_power δ hd (4*u)
    have rc : 1+2*x ≤ (1+δ)^(4*u) := by
      apply Rat.le_trans _ poly
      rw [Rat.natCast_mul,equivalent,Rat.natCast_ofNat]
      have eq : 4*((Q : Rat)*x)*δ = 2*x := by
        calc
          _ = (2*(Q : Rat)*δ)*(2*x) := by grind only
          _ = _ := by rw [eqn,Rat.one_mul]
      rw [eq]; exact Rat.le_refl
    have f0 : 0 ≤ 1-x := by grind only
    have term := Rat.le_trans (twice_margin x xl xh) (Rat.mul_le_mul_of_nonneg_left rc f0)
    change (rest : Rat)=(Q : Rat)*xs.sum at charge
    change 1 ≤ val*(1+δ)^(4*rest) at lower
    have product := Rat.mul_le_mul_of_nonneg_left lower
      (show 0 ≤ (1-x)*(1+δ)^(4*u) by exact Rat.le_trans (by grind only) term)
    change ((u+rest : Nat) : Rat)=(Q : Rat)*(x+xs.sum) ∧
      1 ≤ ((1-x)*val)*(1+δ)^(4*(u+rest))
    refine ⟨by rw [Rat.natCast_add,equivalent,charge,Rat.mul_add],?_⟩
    rw [Nat.mul_add,NibbleTail.power_plus]
    have result := Rat.le_trans term (by simpa only [Rat.mul_one] using product)
    calc
      _ ≤ _ := result
      _ = _ := by grind only

/-- If each weak slot has theta ≤ 1/2, the product is at least
2^(-4B), where B bounds the sum of capacities across those slots.
This estimate is independent of the number of weak slots. -/
theorem weak_product (xs : List Rat) (B : Nat) (ineq : xs.sum ≤ (B : Rat))
    (h : ∀ x ∈ xs, 0 ≤ x ∧ 2*x ≤ 1) :
    1 ≤ Nibble.product (xs.map (fun x => 1-x))*(2 : Rat)^(4*B) := by
  let Q := NibbleTail.denominatorProduct xs
  let δ := 1/(2*(Q : Rat))
  have qp : 0 < (Q : Rat) := Rat.natCast_pos.mpr (NibbleTail.denominator_pos xs)
  have pp : 0 < 2*(Q : Rat) := by grind only
  have ed : 2*(Q : Rat)*δ = 1 := by
    rw [Rat.mul_comm]; exact Rat.div_mul_cancel (Rat.ne_of_gt pp)
  have hd : 0 ≤ δ := by
    dsimp [δ]; rw [Rat.div_def,Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr pp)
  let charges := (xs.map (fun z => (NibbleTail.scaleInt Q z).toNat)).sum
  obtain ⟨eqn,ine⟩ := weak_aux Q δ ed hd xs (fun x hx => ⟨(h _ hx).1,(h _ hx).2,NibbleTail.denominator_dvd hx⟩)
  have c : charges ≤ Q*B := Rat.natCast_le_natCast.mp (by
    rw [Rat.natCast_mul]
    change (charges : Rat)=(Q : Rat)*xs.sum at eqn
    rw [eqn]; exact Rat.mul_le_mul_of_nonneg_left ineq (Rat.le_of_lt qp))
  have powercap : (1+δ)^Q ≤ 2 := by
    have k := NibbleTail.geom_upper δ hd Q
    apply Rat.le_of_mul_le_mul_left _ (show 0 < 1-(Q : Rat)*δ by grind only)
    apply Rat.le_trans k; grind only
  have c4 : 4*charges ≤ Q*(4*B) := by
    calc
      _ ≤ 4*(Q*B) := Nat.mul_le_mul_left _ c
      _ = _ := by ac_rfl
  have mono := NibbleTail.power_mono (1+δ) (by grind only) c4
  rw [NibbleTail.power_blocks (1+δ) Q (4*B)] at mono
  have coarse := NibbleTail.power_base_mono
    (Rat.pow_nonneg (n := Q) (show 0 ≤ 1+δ by grind only)) powercap (4*B)
  have marg : 0 ≤ Nibble.product (xs.map (fun x => 1-x)) := Nibble.productNonnegative _ (by
    intro v hv; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv; have hx := (h _ hz).2; grind only)
  exact Rat.le_trans ine (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans mono coarse) marg)

private theorem product_monotone {I : Type} (is : List I) (a b : I → Rat)
    (h : ∀ i ∈ is, 0 ≤ a i ∧ a i ≤ b i) : slotProduct is a ≤ slotProduct is b := by
  induction is with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    obtain ⟨q0,qu⟩ := h i (by simp)
    have lo := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have u0 : 0 ≤ slotProduct is b := Nibble.productNonnegative _ (by
      intro v hv; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      obtain ⟨l,u⟩ := h j (List.mem_cons_of_mem _ hj); exact Rat.le_trans l u)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left lo q0) (Rat.mul_le_mul_of_nonneg_right qu u0)

private theorem split_slots {I : Type} (is : List I) (weak : I → Bool) (z : I → Rat) :
    slotProduct is z=slotProduct (is.filter weak) z*slotProduct (is.filter (fun i => !weak i)) z := by
  induction is with
  | nil => simp [slotProduct,Nibble.product]
  | cons i is ih =>
    change z i*slotProduct is z=_
    cases h : weak i <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true]
    all_goals
      simp only [slotProduct,List.map_cons,Nibble.product] at *
      rw [ih]; grind only

private theorem constant_slots {I : Type} (is : List I) (b : Rat) :
    slotProduct is (fun _ => b) = b^is.length := by
  induction is with
  | nil => simp [slotProduct,Nibble.product]
  | cons i is ih =>
    change b*slotProduct is (fun _ => b) = b^(is.length+1)
    rw [ih,Rat.pow_succ,Rat.mul_comm]

/-- Product bound for the actual schedule, including weak and strong
type slots. For the paper take B=80R and J=336. -/
theorem common_product_lower {I : Type} (slots : List I) (θ : I → Rat) (h η b : Rat) (t B J : Nat)
    (elapsed : h*geometricTime η t ≤ 1-b) (t0 : ∀ i ∈ slots, 0 ≤ θ i ∧ θ i ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1)
    (weakSum : ((slots.filter (fun i => decide (2*θ i ≤ 1))).map θ).sum ≤ (B : Rat))
    (strongCount : (slots.filter (fun i => !decide (2*θ i ≤ 1))).length ≤ J) :
    b^J ≤ P slots θ h η t*(2 : Rat)^(4*B) := by
  let weak := fun i => decide (2*θ i ≤ 1)
  let lo := slots.filter weak
  let hi := slots.filter (fun i => !weak i)
  let surv := fun i => z (θ i) h η t
  have bounds (i) (hi : i∈slots) := cumulative_lower (θ i) h η b t (t0 i hi).1 elapsed
  have w1 : 1 ≤ slotProduct lo (fun i => 1-θ i)*(2 : Rat)^(4*B) := by
    have w := weak_product (lo.map θ) B weakSum (by
      intro u hu
      obtain ⟨i,ih,rfl⟩ := List.mem_map.mp hu
      exact ⟨(t0 _ (List.mem_filter.mp ih).1).1,of_decide_eq_true (List.mem_filter.mp ih).2⟩)
    simpa [slotProduct,List.map_map,Function.comp_def] using w
  have w2 : slotProduct lo (fun i => 1-θ i) ≤ slotProduct lo surv := product_monotone _ _ _ (by
    intro i im
    have t := t0 i (List.mem_filter.mp im).1
    have w := bounds i (List.mem_filter.mp im).1
    have mul := Rat.mul_nonneg t.1 hb.1
    exact ⟨by grind only,by dsimp [surv]; grind only⟩)
  have w3 := Rat.mul_le_mul_of_nonneg_right w2 (Rat.pow_nonneg (n := 4*B) (show (0:Rat) ≤ 2 by grind only))
  have w4 := Rat.le_trans w1 w3
  have h2 : b^hi.length ≤ slotProduct hi surv := by
    rw [←constant_slots hi b]
    apply product_monotone
    intro i im
    have t := t0 i (List.mem_filter.mp im).1
    have w := bounds i (List.mem_filter.mp im).1
    have bp := Rat.mul_nonneg (show 0 ≤ 1-θ i by grind only) (show 0 ≤ 1-b by grind only)
    exact ⟨hb.1,by dsimp [surv]; grind only⟩
  have sumh := Rat.le_trans (Nibble.powerDown b hb.1 hb.2 hi.length J strongCount) h2
  have sr : 0 ≤ slotProduct hi surv := Rat.le_trans (Rat.pow_nonneg hb.1) sumh
  have done := Rat.mul_le_mul_of_nonneg_right w4 sr
  rw [Rat.one_mul] at done
  change b^J ≤ slotProduct slots surv*(2:Rat)^(4*B)
  rw [split_slots slots weak surv]
  apply Rat.le_trans sumh
  exact Rat.le_trans done (by change _ ≤ (slotProduct lo surv*slotProduct hi surv)*_; grind only)

end NibbleSchedule

end NoFourCircle


namespace NoFourCircle
namespace NibbleSchedule

private theorem time_upper (η : Rat) (hη : 0≤η) (t : Nat) :
    geometricTime η t ≤ (t : Rat)*(1+η)^t := by
  induction t with
  | zero => simp [geometricTime]; exact Rat.le_refl
  | succ t ih =>
    have hp := Rat.mul_nonneg (Rat.natCast_nonneg (a := t+1))
      (Rat.mul_nonneg (Rat.pow_nonneg (n := t) (show 0≤1+η by grind only)) hη)
    simp only [geometricTime,Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat] at hp ⊢
    grind only

/-- Throughout all T rounds, (1+η)^t ≤ 1+b and the cumulative type
decrement is at most theta(1−b). These bounds only use Tη ≤ b/2 and
Th ≤ 1−2b. -/
theorem elapsed_bound (b h η : Rat) (T t : Nat) (ht : t≤T) (hb : 0≤b ∧ b≤1)
    (h0 : 0≤h) (η0 : 0≤η) (τ : (T:Rat)*h ≤ 1-2*b) (small : 2*((T:Rat)*η) ≤ b) :
    (1+η)^t ≤ 1+b ∧ h*geometricTime η t ≤ 1-b := by
  have t0 := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ht) η0
  have rate : 0 ≤ (t:Rat)*η := Rat.mul_nonneg Rat.natCast_nonneg η0
  have compare := Rat.mul_le_mul_of_nonneg_left (show 1+b ≤ 2 by grind only) rate
  have g := NibbleTail.geom_upper η η0 t
  have powcap : (1+η)^t ≤ 1+b := by
    apply Rat.le_of_mul_le_mul_left _ (show 0<1-(t:Rat)*η by grind only)
    exact Rat.le_trans g (by grind only)
  refine ⟨powcap,?_⟩
  have elapsed := Rat.mul_le_mul_of_nonneg_left (time_upper η η0 t) h0
  have tCap := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ht) h0) τ
  have a := Rat.mul_le_mul_of_nonneg_left powcap (Rat.mul_nonneg h0 (Rat.natCast_nonneg (a := t)))
  have c := Rat.mul_le_mul_of_nonneg_right tCap (show 0 ≤ 1+b by grind only)
  have d := NibbleTail.sqnn b
  grind only

private theorem time_nonnegative (η : Rat) (hη : 0≤η) (t : Nat) : 0≤geometricTime η t := by
  induction t with
  | zero => exact Rat.le_refl
  | succ t ih =>
    have b := Rat.pow_nonneg (n := t) (show 0≤1+η by grind only)
    exact Rat.add_nonneg ih b

theorem z_range (θ b h η : Rat) (T t : Nat) (ht : t≤T) (hb : 0≤b ∧ b≤1)
    (theta : 0≤θ ∧ θ≤1) (h0 : 0≤h) (η0 : 0≤η)
    (τ : (T:Rat)*h ≤ 1-2*b) (small : 2*((T:Rat)*η) ≤ b) :
    b ≤ z θ h η t ∧ z θ h η t ≤ 1 := by
  have elapsed := (elapsed_bound b h η T t ht hb h0 η0 τ small).2
  have lower := cumulative_lower θ h η b t theta.1 elapsed
  have a := Rat.mul_nonneg (show 0 ≤ 1-θ by grind only) (show 0 ≤ 1-b by grind only)
  have c := Rat.mul_nonneg (Rat.mul_nonneg theta.1 h0) (time_nonnegative η η0 t)
  exact ⟨by grind only,by unfold z; grind only⟩

/-- The per-type loss bound is independent of the current type-degree
multiplicities. The final product pays at most once per slot. -/
theorem q_bounds {I : Type} (slots : List I) (θ : I → Rat) (h η D b : Rat) (t : Nat) (i : I)
    (hd : D*P slots θ h η t≠0) (hb : 0<b) (zmin : b ≤ z (θ i) h η t)
    (h0 : 0≤h) (η0 : 0≤η) (theta : 0≤θ i ∧ θ i≤1)
    (powcap : (1+η)^t ≤ 2) :
    1-2*h/b ≤ q slots θ h η D t i ∧ q slots θ h η D t i ≤ 1 := by
  let zz := z (θ i) h η t
  let qq := q slots θ h η D t i
  have pos : 0<zz := by change b ≤ zz at zmin; exact Rat.not_le.mp (fun hq => (Rat.not_le.mpr hb) (Rat.le_trans zmin hq))
  have recurrence := z_recurrence slots θ h η D t i hd (Rat.ne_of_gt pos)
  have drop : zz*qq = zz-θ i*h*(1+η)^t := by
    have geom : z (θ i) h η (t+1)=zz-θ i*h*(1+η)^t := by
      dsimp [zz,z,geometricTime]; grind only
    exact recurrence.symm.trans geom
  have steps := Rat.mul_nonneg (Rat.mul_nonneg theta.1 h0) (Rat.pow_nonneg (n := t) (show 0≤1+η by grind only))
  have limit := Rat.mul_le_mul_of_nonneg_left powcap (Rat.mul_nonneg theta.1 h0)
  have mul := Rat.mul_le_mul_of_nonneg_right theta.2 h0
  have fee : 0≤2*h/b := by
    rw [Rat.div_def]; exact Rat.mul_nonneg (by grind only) (Rat.le_of_lt (Rat.inv_pos.mpr hb))
  have til := Rat.mul_le_mul_of_nonneg_left zmin fee
  have cancel : (2*h/b)*b=2*h := Rat.div_mul_cancel (Rat.ne_of_gt hb)
  rw [cancel] at til
  change 1-2*h/b ≤ qq ∧ qq ≤ 1
  constructor
  · apply Rat.le_of_mul_le_mul_left _ pos
    rw [drop]
    calc
      _ = zz-(2*h/b)*zz := by grind only
      _ ≤ _ := by change 2*h ≤ (2*h/b)*zz at til; grind only
  · apply Rat.le_of_mul_le_mul_left _ pos
    rw [drop,Rat.mul_one]
    grind only

private theorem product_bounds {I : Type} (is : List I) (f : I→Rat) (u : Rat) (u0 : 0≤u)
    (bnd : ∀ i ∈ is, 0≤f i ∧ f i ≤1 ∧ 1-u ≤ f i) :
    1-(is.length : Rat)*u ≤ slotProduct is f ∧ slotProduct is f ≤ 1 := by
  induction is with
  | nil => simp [slotProduct,Nibble.product,Rat.zero_mul]; grind only
  | cons i is ih =>
    obtain ⟨a,b,c⟩ := bnd i (by simp)
    obtain ⟨tl,tu⟩ := ih (fun j hj => bnd j (List.mem_cons_of_mem _ hj))
    have lo := Rat.mul_le_mul_of_nonneg_left tl a
    have m := Rat.mul_le_mul_of_nonneg_right b (Rat.mul_nonneg (Rat.natCast_nonneg (a := is.length)) u0)
    have up := Rat.mul_le_mul_of_nonneg_left tu a
    change 1-((is.length+1 : Nat):Rat)*u ≤ f i*slotProduct is f ∧ f i*slotProduct is f ≤ 1
    rw [Rat.natCast_add,Rat.natCast_ofNat]
    grind only

def intensity {I : Type} (slots : List I) (θ : I→Rat) (h η D : Rat) (T : Nat) : Rat :=
  ((List.range T).map (fun t => probability slots θ h η D t*P slots θ h η (t+1))).sum

/-- All slot counts are kept in the intensity estimate. The normalization
is the one used on summing over all possible acceptance rounds. -/
theorem intensity_bounds {I : Type} (slots : List I) (θ : I→Rat) (h η D u : Rat) (T : Nat)
    (h0 : 0≤h) (u0 : 0≤u)
    (denom : ∀ t<T, D*P slots θ h η t≠0)
    (nz : ∀ t<T, ∀ j∈slots, z (θ j) h η t ≠ 0)
    (qm : ∀ t<T, ∀ i∈slots, 0≤q slots θ h η D t i ∧ q slots θ h η D t i ≤1 ∧
        1-u ≤ q slots θ h η D t i) :
    (T : Rat)*h*(1-(slots.length : Rat)*u) ≤ D*intensity slots θ h η D T ∧
      D*intensity slots θ h η D T ≤ (T:Rat)*h := by
  let term := fun t => probability slots θ h η D t*P slots θ h η (t+1)
  have localEq (t) (ht : t<T) : D*term t=h*slotProduct slots (q slots θ h η D t) := by
    have prop : probability slots θ h η D t*(D*P slots θ h η t)=h := Rat.div_mul_cancel (denom t ht)
    dsimp only [term]
    rw [common_product_recurrence slots θ h η D t (denom t ht) (nz t ht)]
    calc
      _ = (probability slots θ h η D t*(D*P slots θ h η t))*slotProduct slots (q slots θ h η D t) := by grind only
      _ = _ := by rw [prop]
  suffices aux : ∀ xs : List Nat, (∀ i∈xs, i<T) →
      (xs.length : Rat)*h*(1-(slots.length : Rat)*u) ≤ D*(xs.map term).sum ∧
        D*(xs.map term).sum ≤ (xs.length:Rat)*h by
    simpa only [List.length_range,term,intensity] using aux (List.range T) (fun _ hi => List.mem_range.mp hi)
  intro xs
  induction xs with
  | nil => intro _; simp [Rat.zero_mul,Rat.mul_zero]; exact Rat.le_refl
  | cons i xs ih =>
    intro inside
    have ht := inside i (by simp)
    obtain ⟨l,r⟩ := ih (fun j hj => inside j (List.mem_cons_of_mem _ hj))
    obtain ⟨a,b⟩ := product_bounds slots (q slots θ h η D i) u u0 (qm i ht)
    have left := Rat.mul_le_mul_of_nonneg_left a h0
    have right := Rat.mul_le_mul_of_nonneg_left b h0
    rw [←localEq i ht] at left right
    simp only [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,List.map_cons,List.sum_cons,Rat.mul_add]
    grind only

end NibbleSchedule

end NoFourCircle


namespace NoFourCircle
/-! ### Equation (2.5) on an arbitrary live state of the typed sampler -/
namespace NibbleProcess

private theorem target_vertices_nodup (G : FiniteTypedHypergraph) (ts : List G.Edge)
    (hm : G.IsMatching ts) : (targetVertices G ts).Nodup := by
  induction ts with
  | nil => exact .nil
  | cons e es ih =>
    have mt : G.IsMatching es :=
      ⟨(List.nodup_cons.mp hm.1).2,fun a ha b hb h => hm.2 a (List.mem_cons_of_mem e ha) b (List.mem_cons_of_mem e hb) h⟩
    apply List.nodup_append.mpr
    refine ⟨G.distinctVertices e,ih mt,?_⟩
    intro v hv u hu eq
    obtain ⟨f,hf,hu⟩ := List.mem_flatMap.mp hu
    have nef : e≠f := fun h => (List.nodup_cons.mp hm.1).1 (h ▸ hf)
    exact hm.2 e (by simp) f (List.mem_cons_of_mem _ hf) nef v hv (eq ▸ hu)

private theorem masked_heads {V : Type} (vs : List V) (mask : V → Bool) (head : V → Rat) :
    Nibble.cylinder (vs.map (fun v => ⟨head v,if mask v then some true else none⟩)) =
    Nibble.product ((vs.filter mask).map head) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,Nibble.cylinder_cons]
    cases hm : mask v <;> simp [hm,ih,Nibble.product]

private theorem head_factor (G : FiniteTypedHypergraph) (ts : List G.Edge) (h : G.Vertex → Rat)
    (hm : G.IsMatching ts) :
    Nibble.cylinder ((List.finRange G.vertexCount).map (fun v => ⟨h v,headRequirement G ts v⟩)) =
    Nibble.product ((targetVertices G ts).map h) := by
  let U := targetVertices G ts
  let allV := List.finRange G.vertexCount
  let keep := fun v => decide (v∈U)
  have same : (allV.filter keep).Perm U := by
    apply List.perm_iff_count.mpr
    intro v
    rw [((finRange_nodup G.vertexCount).sublist List.filter_sublist).count,(target_vertices_nodup G ts hm).count]
    simp [keep,U]
  have e := NibbleSchedule.slot_product_perm h same
  simpa [keep,U,allV,headRequirement,NibbleSchedule.slotProduct] using (masked_heads allV keep h).trans e

private theorem product_append (as bs : List Rat) :
    Nibble.product (as++bs)=Nibble.product as*Nibble.product bs := by
  induction as with
  | nil => simp [Nibble.product]
  | cons a as ih => simp only [List.cons_append,Nibble.product,ih,Rat.mul_assoc]

private theorem product_target_power (G : FiniteTypedHypergraph) (ts : List G.Edge) (f : G.Vertex → Rat)
    (Q : Rat) (common : ∀ e ∈ ts, Nibble.product ((G.verticesOf e).map f)=Q) :
    Nibble.product ((targetVertices G ts).map f)=Q^ts.length := by
  induction ts with
  | nil => simp [targetVertices,Nibble.product]
  | cons e es ih =>
    have a := common e (by simp)
    have b := ih (fun i hi => common i (List.mem_cons_of_mem _ hi))
    change Nibble.product (((G.verticesOf e)++targetVertices G es).map f)=_
    rw [List.map_append,product_append,a,b,List.length_cons,Rat.pow_succ,Rat.mul_comm]

def liveDegree (G : FiniteTypedHypergraph) (s : State G) (v : G.Vertex) : Nat :=
  s.live.countP (fun e => decide (v∈G.verticesOf e))

def liveExcess (G : FiniteTypedHypergraph) (s : State G) (U : List G.Vertex) : Nat :=
  (s.live.map (fun e => Nibble.contacts G U e - 1)).sum

/-- Exact joint probability, now expressed for the concrete live-state
sampler; the excess correction counts each proposal separately.
The rank and number of prescribed targets may vary. -/
theorem actual_assignment_identity (G : FiniteTypedHypergraph) (s : State G) (hn : s.live.Nodup)
    (r : Round G) (ts : List G.Edge) (due : G.Edge→Bool) (Q : Rat)
    (matching : G.IsMatching ts) (inside : ∀ e∈ts, e∈s.live)
    (nonempty : ∀ e∈ts, G.verticesOf e≠[]) (dueIn : ∀ e, due e=true → e∈ts)
    (common : ∀ e ∈ ts, Nibble.product ((G.verticesOf e).map
      (fun v => r.head s v*(1-r.proposal)^liveDegree G s v))=Q) :
    let u := s.live.countP due
    let U := targetVertices G ts
    (drawChoices s r).expect (fun b => indicator (decide (assigned s b ts due))) *
      (1-r.proposal)^(u+liveExcess G s U) = r.proposal^u*Q^ts.length := by
  let U := targetVertices G ts
  let p := r.proposal
  have rel (e : G.Edge) : meetsTargets G ts e=true ↔ 0<Nibble.contacts G U e := by
    rw [List.countP_pos_iff]
    simp only [meetsTargets,List.any_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨w,hw,hv⟩ => ⟨w,hv,hw⟩,fun ⟨w,hv,hw⟩ => ⟨w,hw,hv⟩⟩
  have dueTouches (e : G.Edge) (d : due e=true) : 0<Nibble.contacts G U e := by
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (nonempty e (dueIn e d))
    exact (rel e).mp (meet_iff.mpr ⟨e,dueIn e d,v,hv,hv⟩)
  let info (e : G.Edge) : Nibble.Proposal := ⟨Nibble.contacts G U e,due e,dueTouches e⟩
  let es := s.live.map info
  have align : s.live.map (fun e => (⟨p,proposalRequirement G ts due e⟩ : Nibble.Coin)) =
      es.map (Nibble.Proposal.trial p) := by
    rw [show es=s.live.map info from rfl,List.map_map]
    apply List.map_congr_left
    intro e _
    have flip : (meetsTargets G ts e = false) ↔ Nibble.contacts G U e=0 := by
      have h := rel e
      cases k : meetsTargets G ts e <;> simp_all
    cases de : due e
    · cases touch : meetsTargets G ts e
      · have z := flip.mp touch
        simp [proposalRequirement,Nibble.Proposal.trial,info,de,touch,z]
      · have z := Nat.ne_of_gt ((rel e).mp touch)
        simp [proposalRequirement,Nibble.Proposal.trial,info,de,touch,z]
    · simp [proposalRequirement,Nibble.Proposal.trial,info,de]
  have order : es.countP Nibble.Proposal.due=s.live.countP due := by
    simp [es,info,List.countP_map,Function.comp_def]
  have cor : (es.map (fun e => e.contacts-1)).sum=liveExcess G s U := by
    simp [es,info,liveExcess,List.map_map,Function.comp_def]
  have im : (es.map Nibble.Proposal.contacts).sum=(U.map (liveDegree G s)).sum := by
    simpa [es,info,List.map_map,Function.comp_def,liveDegree] using
      Nibble.incidenceSwap s.live U (fun e v => decide (v∈G.verticesOf e))
  have law := Nibble.proposal_cylinder p es
  rw [Nibble.sumPenalty,cor,order,im] at law
  have mix := Nibble.split_vertex_product p U (r.head s) (liveDegree G s)
  have pow := product_target_power G ts (fun v => r.head s v*(1-p)^liveDegree G s v) Q common
  change Nibble.product (U.map _) = _ at pow
  rw [mix] at pow
  dsimp only
  rw [assigned_probability s hn r ts due matching inside nonempty dueIn,Nibble.cylinder_append,
    head_factor _ _ _ matching,align]
  change (Nibble.cylinder (es.map _) * Nibble.product (U.map _))*(1-p)^_ = p^_*Q^_
  calc
    _ = (Nibble.cylinder (es.map (Nibble.Proposal.trial p)) *
      (1-p)^(s.live.countP due+liveExcess G s U)) * Nibble.product (U.map (r.head s)) := by grind only
    _ = _ := by rw [law,←pow]; grind only

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
/-! ### Exact centering of the graph degree concentration inequality -/
namespace NibbleTail

private def aliveProb {E : Type} (coords : List (Killer E)) (e : E) : Rat :=
  Nibble.product (coords.map (fun c => if c.kills e then 1-c.prob else 1))

private theorem average_zero (coords : List Coordinate) : average coords (fun _ => 0)=0 := by
  induction coords with
  | nil => rfl
  | cons c cs ih => simp [average,ih,Rat.mul_zero,Rat.zero_add]

private theorem average_plus (cs : List Coordinate) (f g : List Bool → Rat) :
    average cs (fun a => f a+g a)=average cs f+average cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c cs ih =>
    simp only [average]
    rw [ih (fun bs => f (false::bs)) (fun bs => g (false::bs)),
      ih (fun bs => f (true::bs)) (fun bs => g (true::bs))]
    grind only

private theorem mean_live {E : Type} (es : List E) (ks : List (Killer E)) (e : E) :
    average (ks.map (killerCoordinate es)) (fun bs => if live ks bs e then 1 else 0) =
      aliveProb ks e := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,average,live,Bool.false_and,Bool.not_false,Bool.true_and,
      killerCoordinate,aliveProb,Nibble.product] at *
    cases k.kills e <;> simp [ih,average_zero] <;> grind only

private theorem mean_survivors {E : Type} (coordsEdges es : List E) (ks : List (Killer E)) :
    average (ks.map (killerCoordinate coordsEdges))
      (fun bs => (survivingCount es (fun _ => true) ks bs : Rat)) =
    (es.map (aliveProb ks)).sum := by
  induction es with
  | nil =>
    change average _ (fun _ => 0)=0
    exact average_zero _
  | cons e es ih =>
    have split (bs : List Bool) : (survivingCount (e::es) (fun _ => true) ks bs : Rat)=
        (if live ks bs e then 1 else 0)+(survivingCount es (fun _ => true) ks bs : Rat) := by
      simp only [survivingCount,List.countP_cons,Bool.true_and]
      cases live ks bs e <;> simp [Rat.natCast_add,Rat.add_comm,Rat.zero_add]
    simp only [split,List.map_cons,List.sum_cons]
    rw [average_plus,ih,mean_live]

private def factor {E : Type} (xs : List E) (mask : E → Bool) (wt : E → Rat) : Rat :=
  Nibble.product (xs.map (fun e => if mask e then wt e else 1))

private theorem factor_split {E : Type} (xs : List E) (a b : E → Bool) (w : E → Rat)
    (sub : ∀ e∈xs, a e=true → b e=true) :
    factor (xs.filter (fun e => !(a e))) b w * factor xs a w = factor xs b w := by
  induction xs with
  | nil => simp [factor,Nibble.product]
  | cons e xs ih =>
    have it := ih (fun y hy => sub y (List.mem_cons_of_mem _ hy))
    have h := sub e (by simp)
    simp only [factor,List.map_cons,Nibble.product] at *
    cases ha : a e <;> cases hb : b e <;>
      simp [ha,hb,List.map_cons,Nibble.product] at * <;> grind only

private theorem constant_factor {E : Type} (xs : List E) (f : E → Bool) (w : Rat) :
    factor xs f (fun _ => w) = w^(xs.countP f) := by
  induction xs with
  | nil => simp [factor,Nibble.product]
  | cons x xs ih =>
    simp only [factor,List.map_cons,Nibble.product,List.countP_cons] at *
    cases h : f x <;> simp [ih,Rat.pow_succ,Rat.mul_comm]

private theorem factor_filter {E : Type} (xs : List E) (mask : E → Bool) (w : E → Rat) :
    factor xs mask w=Nibble.product ((xs.filter mask).map w) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    simp only [factor,List.map_cons,Nibble.product] at *
    cases h : mask e <;> simp [h,ih,Nibble.product]

private theorem factor_vertices (G : FiniteTypedHypergraph) (vs : List G.Vertex) (nd : vs.Nodup)
    (head : G.Vertex → Rat) :
    factor (List.finRange G.vertexCount) (fun w => decide (w∈vs)) head=Nibble.product (vs.map head) := by
  rw [factor_filter]
  apply NibbleSchedule.slot_product_perm head
  apply List.perm_iff_count.mpr
  intro w
  rw [((fin_range_nodup G.vertexCount).sublist List.filter_sublist).count,nd.count]
  simp

private theorem proposal_factors (G : FiniteTypedHypergraph) (U : List G.Vertex) (p : Rat) :
    Nibble.cylinder ((Nibble.graphProposals G U (fun _ => false) (by simp)).map (Nibble.Proposal.trial p)) =
    factor (List.finRange G.edgeCount)
      (fun f => (G.verticesOf f).any (fun w => decide (w∈U))) (fun _ => 1-p) := by
  let contacts := fun f => Nibble.contacts G U f
  have iff (f) : ((G.verticesOf f).any (fun w => decide (w∈U)))=true ↔ contacts f≠0 := by
    rw [←Nat.pos_iff_ne_zero]
    simp only [contacts,Nibble.contacts,List.countP_pos_iff,List.any_eq_true,decide_eq_true_eq]
    exact ⟨fun ⟨w,hf,hu⟩ => ⟨w,hu,hf⟩,fun ⟨w,hu,hf⟩ => ⟨w,hf,hu⟩⟩
  unfold Nibble.graphProposals
  generalize List.finRange G.edgeCount=fs
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,Nibble.cylinder_cons,Nibble.Proposal.trial,Bool.false_eq_true,
      if_false,factor,Nibble.product] at *
    by_cases z : Nibble.contacts G U f=0
    · have hb : ((G.verticesOf f).any (fun w => decide (w∈U)))=false := by
        cases h : ((G.verticesOf f).any (fun w => decide (w∈U)))
        · rfl
        · exact False.elim (((iff f).mp h) z)
      rw [ih]
      simp [hb,z]
    · have hb := (iff f).mpr z
      rw [ih]
      simp [hb,z]

private theorem survival_factors (G : FiniteTypedHypergraph) (U : List G.Vertex) (nd : U.Nodup)
    (p : Rat) (heads : G.Vertex → Rat) :
    Nibble.survives G p U heads =
      factor (List.finRange G.edgeCount)
        (fun f => (G.verticesOf f).any (fun w => decide (w∈U))) (fun _ => 1-p) *
      factor (List.finRange G.vertexCount) (fun w => decide (w∈U)) heads := by
  rw [Nibble.survives,Nibble.cylinder_append,proposal_factors,Nibble.cube_heads,factor_vertices G U nd]

private theorem conditioned_edge (G : FiniteTypedHypergraph) (v : G.Vertex) (e : G.Edge)
    (inc : v∈G.verticesOf e) (p : Rat) (hp : 0≤p ∧ p≤1) (heads : G.Vertex → Rat)
    (ht : ∀ w, 0≤1-heads w ∧ 1-heads w≤1) :
    aliveProb (conditionalCoordinates G v p hp (fun w => 1-heads w) ht) e *
      Nibble.marginal G p heads v = Nibble.survives G p (G.verticesOf e) heads := by
  let es := List.finRange G.edgeCount
  let ws := List.finRange G.vertexCount
  let hit := fun f => (G.verticesOf f).any (fun w => decide (w∈G.verticesOf e))
  let tagged := fun f => decide (v∈G.verticesOf f)
  let inE := fun w => decide (w∈G.verticesOf e)
  let own := fun w => decide (w=v)
  have pf := factor_split es tagged hit (fun _ => 1-p) (fun f _ h =>
    List.any_eq_true.mpr ⟨v,of_decide_eq_true h,decide_eq_true inc⟩)
  have hf := factor_split ws own inE heads (by
    intro w _ h
    have h' : w=v := of_decide_eq_true h
    exact decide_eq_true (h' ▸ inc))
  have dh : factor es tagged (fun _ => 1-p)=(1-p)^G.degree v :=
    constant_factor es tagged (1-p)
  have hh : factor ws own heads=heads v := by
    have z := factor_vertices G [v] (by simp) heads
    simpa [ws,own,Nibble.product] using z
  have ha : aliveProb (conditionalCoordinates G v p hp (fun w => 1-heads w) ht) e =
      factor (es.filter (fun f => !(tagged f))) hit (fun _ => 1-p) *
      factor (ws.filter (fun w => !(own w))) inE heads := by
    simp only [aliveProb,conditionalCoordinates,List.map_append,NibbleProcess.product_append,List.map_map,
      Function.comp_def,proposalKiller,tailKiller,es,tagged,factor,hit,ws,own,inE]
    have rwHead (w : G.Vertex) : 1-(1-heads w)=heads w := by grind only
    simp [rwHead]
  rw [ha]
  rw [dh] at pf
  rw [hh] at hf
  rw [survival_factors G _ (G.distinctVertices e)]
  change (_*_)*(heads v*(1-p)^G.degree v) = factor es hit _ * factor ws inE _
  rw [←pf,←hf]
  grind only

/-- The center used in the finite Freedman inequality for the conditional
coordinates is the indicator-sum conditional expectation in the degree
recurrence. This identity permits the capacity inflation and tail
estimates to use the very same mean. -/
theorem graph_mean_eq_conditionalDegree (G : FiniteTypedHypergraph) (v : G.Vertex)
    (p : Rat) (hp : 0≤p ∧ p≤1) (heads : G.Vertex → Rat)
    (ht : ∀ w, 0≤1-heads w ∧ 1-heads w≤1) (pos : 0<Nibble.marginal G p heads v) :
    let ks := conditionalCoordinates G v p hp (fun w => 1-heads w) ht
    let es := Nibble.through G v
    average (ks.map (killerCoordinate es))
      (fun bs => (survivingCount es (fun _ => true) ks bs : Rat)) =
    Nibble.conditionalDegree G p heads v := by
  dsimp only
  rw [mean_survivors,Nibble.conditionalDegree,Nibble.survives_single]
  have nn : Nibble.marginal G p heads v ≠ 0 := by grind only
  have scaled : Nibble.marginal G p heads v *
      ((Nibble.through G v).map (aliveProb (conditionalCoordinates G v p hp (fun w => 1-heads w) ht))).sum =
      ((Nibble.through G v).map (fun e => Nibble.survives G p (G.verticesOf e) heads)).sum := by
    rw [←Nibble.sumScaled]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [Rat.mul_comm]
    exact conditioned_edge G v e (of_decide_eq_true (List.mem_filter.mp he).2) p hp heads ht
  rw [←scaled,Rat.mul_comm (Nibble.marginal G p heads v),Rat.mul_div_cancel nn]

end NibbleTail

end NoFourCircle


namespace NoFourCircle
/-! ### Application of graph bounds at an adaptive live state -/
namespace NibbleProcess

/-- A residual graph reindexes the current live edges by their positions
in the state. Vertices and their types retain their original indices. -/
def residual (G : FiniteTypedHypergraph) (s : State G) : FiniteTypedHypergraph where
  vertexCount := G.vertexCount
  edgeCount := s.live.length
  typeCount := G.typeCount
  vertexType := G.vertexType
  verticesOf := fun i => G.verticesOf (s.live.get i)
  distinctVertices := fun i => G.distinctVertices (s.live.get i)

private theorem index_list {E : Type} (xs : List E) :
    (List.finRange xs.length).map xs.get=xs := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp

private theorem count_indices {E : Type} (xs : List E) (f : E → Bool) :
    (List.finRange xs.length).countP (fun i => f (xs.get i)) = xs.countP f := by
  have h := congrArg (fun l => List.countP f l) (index_list xs)
  simpa [List.countP_map,Function.comp_def] using h

theorem residual_degree (G : FiniteTypedHypergraph) (s : State G) (v : G.Vertex) :
    (residual G s).degree v = liveDegree G s v :=
  count_indices s.live (fun e => decide (v∈G.verticesOf e))

theorem residual_fixed (G : FiniteTypedHypergraph) (s : State G) (k : G.VertexType → Nat)
    (fixed : G.FixedSlots k) : (residual G s).FixedSlots k :=
  fun e => fixed (s.live.get e)

theorem residual_codegrees (G : FiniteTypedHypergraph) (s : State G) (nd : s.live.Nodup)
    (C : Nat) (cap : G.CodegreeCap C) : (residual G s).CodegreeCap C := by
  intro u v ne
  apply Nat.le_trans _ (cap u v ne)
  change (List.finRange s.live.length).countP (fun i => decide
    (u∈G.verticesOf (s.live.get i) ∧ v∈G.verticesOf (s.live.get i))) ≤ _
  rw [count_indices s.live (fun e => decide (u∈G.verticesOf e ∧ v∈G.verticesOf e))]
  unfold FiniteTypedHypergraph.codegree
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply NibbleTail.subset_count _ _ (nd.sublist List.filter_sublist)
  intro e he
  exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp he).2⟩

theorem live_excess_le (G : FiniteTypedHypergraph) (s : State G) (nd : s.live.Nodup)
    (C : Nat) (cap : G.CodegreeCap C) (U : List G.Vertex) (hu : U.Nodup) :
    liveExcess G s U ≤ Nibble.pairCount U.length*C := by
  have h := Nibble.overlap_excess_le (residual G s) (residual_codegrees G s nd C cap) U hu
  unfold Nibble.overlapExcess at h
  change ((List.finRange s.live.length).map (fun i => Nibble.contacts G U (s.live.get i)-1)).sum ≤ _ at h
  have eq := congrArg (fun l => (l.map (fun e => Nibble.contacts G U e-1)).sum) (index_list s.live)
  simp only [List.map_map,Function.comp_def] at eq
  simpa only [liveExcess,eq] using h

/-- Converting the overlap-corrected conditional mean into a strict
separation from the next capacity. The margin x is checked by scalar
inequalities independent of the random history. -/
theorem centered_margin (μ d D Q q κ next x : Rat)
    (mean : μ*q*κ ≤ d*Q) (cap : d ≤ D) (qpos : 0<q)
    (qpower : 0<κ) (Qpos : 0≤Q)
    (room : D*Q ≤ (next-x)*q*κ) : μ+x ≤ next := by
  have h := Rat.le_trans mean (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right cap Qpos) room)
  have k : 0<q*κ := Rat.mul_pos qpos qpower
  have ceil : μ*(q*κ)≤(next-x)*(q*κ) := by simpa only [Rat.mul_assoc] using h
  have c := Rat.le_of_mul_le_mul_right ceil k
  grind only

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
/-! ### Explicit intensity for the rational round schedule -/
namespace NibbleSchedule

private theorem product_positive {I : Type} (xs : List I) (f : I → Rat)
    (hp : ∀ i∈xs, 0<f i) : 0<slotProduct xs f := by
  induction xs with
  | nil => change (0:Rat)<1; decide
  | cons i xs ih =>
    exact Rat.mul_pos (hp i (by simp)) (ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)))

/-- Uniform intensity. Its constants are independent of the number of
types. In dyadic applications b is the reciprocal of a power of two. -/
theorem explicit_intensity {I : Type} (slots : List I) (θ : I→Rat) (b η D : Rat) (T : Nat)
    (hb : 0<b ∧ b≤1/2) (η0 : 0≤η) (dpos : 0<D) (theta : ∀ i, 0≤θ i ∧ θ i≤1)
    (endtime : (T:Rat)*b^4=1-2*b) (slow : 2*((T:Rat)*η) ≤ b)
    (rank : (slots.length : Rat)*b ≤ 1) :
    1-3*b ≤ D*intensity slots θ (b^4) η D T ∧ D*intensity slots θ (b^4) η D T ≤ 1-2*b := by
  let h := b^4
  let u := 2*h/b
  have h0 : 0≤h := Rat.pow_nonneg (Rat.le_of_lt hb.1)
  have b0 : 0≤b := Rat.le_of_lt hb.1
  have two : (1/2:Rat)*2=1 := Rat.div_mul_cancel (by decide)
  have twoB := Rat.mul_le_mul_of_nonneg_right hb.2 (show (0:Rat)≤2 by decide)
  rw [two] at twoB
  have b1 : b≤1 := by grind only
  have bb : 0≤b ∧ b≤1 := ⟨b0,b1⟩
  have τ : (T:Rat)*h ≤ 1-2*b := by rw [show (T:Rat)*h=1-2*b from endtime]; exact Rat.le_refl
  have zpos (t : Nat) (ht : t≤T) (i : I) : 0<z (θ i) h η t := by
    have h := (z_range (θ i) b _ η T t ht bb (theta i) h0 η0 τ slow).1
    grind only
  have denom (t : Nat) (ht : t<T) : D*P slots θ h η t≠0 :=
    Rat.ne_of_gt (Rat.mul_pos dpos (product_positive slots _ (fun i _ => zpos t (Nat.le_of_lt ht) i)))
  have u0 : 0≤u := by
    dsimp [u]; rw [Rat.div_def]; exact Rat.mul_nonneg (by grind only) (Rat.le_of_lt (Rat.inv_pos.mpr hb.1))
  have ueq : u=2*b^3 := by
    have eq : u*b=2*h := Rat.div_mul_cancel (Rat.ne_of_gt hb.1)
    have can : u*b=(2*b^3)*b := by rw [eq]; change 2*b^4=_; grind only
    have r := congrArg (fun a : Rat => a/b) can
    change u*b/b=(2*b^3)*b/b at r
    rwa [Rat.mul_div_cancel (Rat.ne_of_gt hb.1),Rat.mul_div_cancel (Rat.ne_of_gt hb.1)] at r
  have b2 : b^2≤b := by
    have r := Rat.mul_le_mul_of_nonneg_right b1 b0
    grind only
  have ru : (slots.length : Rat)*u≤b := by
    have r := Rat.mul_le_mul_of_nonneg_right rank (Rat.pow_nonneg (n:=2) b0)
    have y := Rat.mul_le_mul_of_nonneg_right twoB b0
    rw [ueq]
    grind only
  have ub : u≤1 := by
    rw [ueq]
    have r := Rat.mul_le_mul_of_nonneg_right b2 b0
    grind only
  have qbounds (t : Nat) (ht : t<T) (i : I) : 0≤q slots θ h η D t i ∧ q slots θ h η D t i ≤ 1 ∧
       1-u ≤ q slots θ h η D t i := by
    have tT := Nat.le_of_lt ht
    have a := q_bounds slots θ h η D b t i (denom t ht) hb.1
      (z_range (θ i) b _ η T t tT bb (theta i) h0 η0 τ slow).1 h0 η0 (theta i)
      (Rat.le_trans (elapsed_bound b h η T t tT bb h0 η0 τ slow).1 (by grind only))
    have low : 1-u ≤ q slots θ h η D t i := a.1
    exact ⟨by grind only, a.2, low⟩
  have w := intensity_bounds slots θ h η D u T h0 u0 denom
    (fun t ht j _ => Rat.ne_of_gt (zpos t (Nat.le_of_lt ht) j)) (fun t ht i _ => qbounds t ht i)
  change (T:Rat)*h=1-2*b at endtime
  rw [endtime] at w
  have mult := Rat.mul_le_mul_of_nonneg_left (show 1-b≤1-(slots.length : Rat)*u by grind only)
    (show 0≤1-2*b by grind only)
  exact ⟨by have := NibbleTail.sqnn b; grind only,w.2⟩

end NibbleSchedule

end NoFourCircle


namespace NoFourCircle
namespace NibbleSchedule

private theorem slow_growth (z b : Rat) (cap : z≤(1-2*b)*b^2) (pos : 0≤b^3)
    (sq : b*2*b≤b) : 2*z≤b := by grind only

private theorem pos_from_two (x : Rat) (h : 2≤x) : 0<x := by grind only

def numberOfRounds (B : Nat) := B^3*(B-2)

/-- The integer number of rounds gives exact elapsed time. In particular,
the floor at the terminal time introduces no loss for this schedule. -/
theorem integer_round_parameters (B : Nat) (hB : 2≤B) :
    let b : Rat := 1/(B : Rat)
    let T := numberOfRounds B
    0<b ∧ b≤1/2 ∧ (T : Rat)*b^4=1-2*b ∧ 2*((T : Rat)*b^5000)≤b := by
  let b : Rat := 1/(B : Rat)
  have Br : (2:Rat) ≤ (B:Rat) := Rat.natCast_le_natCast.mpr hB
  have B0 : (0:Rat)<B := pos_from_two _ Br
  have inv : b*(B:Rat)=1 := Rat.div_mul_cancel (Rat.ne_of_gt B0)
  have bpos : 0<b := by dsimp [b]; rw [Rat.div_def,Rat.one_mul]; exact Rat.inv_pos.mpr B0
  have twoB := Rat.mul_le_mul_of_nonneg_left Br (Rat.le_of_lt bpos)
  rw [inv] at twoB
  have half : b≤1/2 := by
    apply Rat.le_of_mul_le_mul_right _ (show (0:Rat)<2 by decide)
    rw [show (1/2:Rat)*2=1 from Rat.div_mul_cancel (by decide)]
    exact twoB
  have sub : (↑(B-2):Rat)=(B:Rat)-2 := by
    have t : B-2+2=B := by omega
    have a := congrArg (fun j : Nat => (j : Rat)) t
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at a
    grind only
  have tval : (numberOfRounds B : Rat)=(B:Rat)^3*((B:Rat)-2) := by
    simp only [numberOfRounds,Rat.natCast_mul,Rat.natCast_pow,sub]
  have pair : ((B:Rat)*b)^3=1 := by rw [Rat.mul_comm,inv]; decide
  have three : (B:Rat)^3*b^3=1 := by
    calc
      _ = ((B:Rat)*b)^3 := by grind only
      _ = 1 := pair
  have exactTime : (numberOfRounds B : Rat)*b^4=1-2*b := by
    rw [tval]
    calc
      _ = ((B:Rat)^3*b^3)*(b*(B:Rat)-2*b) := by grind only
      _ = _ := by rw [three,inv,Rat.one_mul]
  have small := Nibble.powerDown b (Rat.le_of_lt bpos) (by grind only) 6 5000 (by decide)
  have mult := Rat.mul_le_mul_of_nonneg_left small (Rat.natCast_nonneg (a:=numberOfRounds B))
  have fact : (numberOfRounds B : Rat)*b^6=((numberOfRounds B : Rat)*b^4)*b^2 := by rw [show 6=4+2 by decide,Nibble.ratPowerAdd,Rat.mul_assoc]
  rw [fact,exactTime] at mult
  have bb := Rat.mul_le_mul_of_nonneg_right twoB (Rat.le_of_lt bpos)
  rw [Rat.one_mul] at bb
  have b3 := Rat.pow_nonneg (n:=3) (Rat.le_of_lt bpos)
  exact ⟨bpos,half,exactTime,slow_growth _ b mult b3 bb⟩

/-- A single explicit typed-graph-independent intensity with constants
valid for every B≥2 and rank at most B. -/
theorem rational_intensity_bound {I : Type} (slots : List I) (θ : I→Rat) (B : Nat) (D : Rat)
    (hB : 2≤B) (rank : slots.length ≤ B) (dpos : 0<D) (theta : ∀ i, 0≤θ i ∧ θ i≤1) :
    let b : Rat := 1/(B:Rat)
    let S := intensity slots θ (b^4) (b^5000) D (numberOfRounds B)
    1-3*b ≤ D*S ∧ D*S ≤ 1-2*b := by
  obtain ⟨bpos,half,elapsed,slow⟩ := integer_round_parameters B hB
  let b : Rat := 1/(B:Rat)
  have Br : (2:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr hB
  have B0 : (0:Rat)<B := pos_from_two _ Br
  have inv : b*(B:Rat)=1 := Rat.div_mul_cancel (Rat.ne_of_gt B0)
  have lim := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr rank) (Rat.le_of_lt bpos)
  change (slots.length : Rat)*b ≤ (B:Rat)*b at lim
  rw [Rat.mul_comm (B:Rat),inv] at lim
  exact explicit_intensity slots θ b (b^5000) D (numberOfRounds B) ⟨bpos,half⟩
    (Rat.pow_nonneg (Rat.le_of_lt bpos)) dpos theta elapsed slow lim

end NibbleSchedule

end NoFourCircle


namespace NoFourCircle
/-! ### The product over a prescribed timetable of accepting rounds -/
namespace Nibble

private def edgeStep (p Q : Nat→Rat) (t a : Nat) : Rat :=
  (if t=a then p t else 1)*(if t≤a then Q t else 1)

private theorem list_powers (p Q : Nat→Rat) (as : List Nat) (t : Nat) :
    product (as.map (edgeStep p Q t))=
      (p t)^(as.countP (fun a => decide (t=a)))*(Q t)^(as.countP (fun a => decide (t≤a))) := by
  induction as with
  | nil => simp [product]
  | cons a as ih =>
    simp only [List.map_cons,product,ih,List.countP_cons,edgeStep]
    by_cases eq : t=a <;> by_cases le : t≤a <;> simp [eq,le,Rat.pow_succ] <;> grind only

private theorem multiply_columns {A B : Type} (rows : List A) (cols : List B) (f : A→B→Rat) :
    product (rows.map (fun a => product (cols.map (f a)))) =
    product (cols.map (fun b => product (rows.map (fun a => f a b)))) := by
  induction rows with
  | nil =>
    induction cols with
    | nil => rfl
    | cons c cs ih => simpa only [List.map_nil,List.map_cons,product,Rat.one_mul] using ih
  | cons r rs ih =>
    simp only [List.map_cons,product,ih]
    clear ih
    induction cols with
    | nil => simp [product]
    | cons c cs it =>
      simp only [List.map_cons,product] at *
      rw [←it]
      grind only

/-- Pcum(t) is the product of the common marginal factors up to round t.
The stored schedule P starts at one and has this same recurrence. -/
def cumulative (Q : Nat→Rat) (t : Nat) := product ((List.range t).map Q)

private theorem cumulative_next (Q : Nat→Rat) (t : Nat) : cumulative Q (t+1)=cumulative Q t*Q t := by
  simp [cumulative,List.range_succ,NibbleProcess.product_append,product]

private theorem one_column (p Q : Nat→Rat) (T a : Nat) (inside : a<T) :
    product ((List.range T).map (fun t => edgeStep p Q t a))=p a*cumulative Q (a+1) := by
  induction T with
  | zero => omega
  | succ T ih =>
    simp only [List.range_succ,List.map_append,NibbleProcess.product_append,List.map_cons,List.map_nil,
      product,Rat.mul_one]
    by_cases eq : a=T
    · subst a
      have h : (List.range T).map (fun t => edgeStep p Q t T) = (List.range T).map Q := by
        apply List.map_congr_left
        intro t ht
        have lt := List.mem_range.mp ht
        simp [edgeStep,Nat.ne_of_lt lt,Nat.le_of_lt lt]
      rw [h,cumulative_next]
      change cumulative Q T*edgeStep p Q T T=p T*(cumulative Q T*Q T)
      simp only [edgeStep,if_pos,Nat.le_refl]
      grind only
    · have lt : a<T := by omega
      rw [ih lt]
      have tail : edgeStep p Q T a=1 := by simp [edgeStep,Ne.symm eq,Nat.not_le_of_gt lt]
      rw [tail,Rat.mul_one]

/-- Exact telescoping of every one-round baseline, including repeated
values in the list of prescribed rounds. Targets may be accepted
simultaneously. -/
theorem timetable_weight (p Q : Nat→Rat) (T : Nat) (as : List Nat) (within : ∀ a∈as, a<T) :
    product ((List.range T).map (fun t =>
        (p t)^(as.countP (fun a => decide (t=a)))*(Q t)^(as.countP (fun a => decide (t≤a))))) =
      product (as.map (fun a => p a*cumulative Q (a+1))) := by
  have h := multiply_columns (List.range T) as (edgeStep p Q)
  simp only [list_powers] at h
  rw [h]
  congr 1
  apply List.map_congr_left
  exact fun a ha => one_column p Q T a (within a ha)

end Nibble


namespace NibbleSchedule

private theorem initialP {I : Type} (slots : List I) (θ : I→Rat) (h η : Rat) :
    P slots θ h η 0 = 1 := by
  induction slots with
  | nil => rfl
  | cons i is ih =>
    change z (θ i) h η 0 * P is θ h η 0=1
    simp [z,geometricTime,ih,Rat.mul_zero]; grind only

theorem cumulative_eq_P {I : Type} (slots : List I) (θ : I→Rat) (h η D : Rat) (T : Nat)
    (denom : ∀ t<T, D*P slots θ h η t≠0)
    (zpos : ∀ t<T, ∀ i∈slots, z (θ i) h η t≠0) :
    Nibble.cumulative (fun t => slotProduct slots (q slots θ h η D t)) T = P slots θ h η T := by
  induction T with
  | zero => exact (initialP slots θ h η).symm
  | succ T ih =>
    rw [Nibble.cumulative_next,common_product_recurrence slots θ h η D T (denom T (by omega)) (zpos T (by omega)),
      ih (fun t ht => denom t (by omega)) (fun t ht => zpos t (by omega))]

end NibbleSchedule

end NoFourCircle


namespace NoFourCircle
/-! ### Projection and complementation of the actual independent choices -/
namespace NibbleProcess

private def project {A : Type} [DecidableEq A] (xs selected : List A) (keep : A→Bool) (sense : Bool) :=
  xs.filter (fun a => keep a && (decide (a∈selected)==sense))

private def oriented (p : Rat) (sense : Bool) := if sense then p else 1-p

private theorem oriented_ok (p : Rat) (range : 0≤p ∧ p≤1) (sense : Bool) :
    0≤oriented p sense ∧ oriented p sense≤1 := by
  cases sense <;> simp [oriented] <;> grind only

/-- Independent subset sampling commutes with deleting deterministic
coordinates and with turning heads into tails. This law is valid for
arbitrary test functions, including a degree threshold event. -/
theorem projected_sampling {A : Type} [DecidableEq A] (xs : List A) (nd : xs.Nodup)
    (p : A→Rat) (ok : ∀ a, 0≤p a ∧ p a≤1) (keep : A→Bool) (sense : Bool) (f : List A→Rat) :
    (randomSubset xs p ok).expect (fun selected => f (project xs selected keep sense)) =
      (randomSubset (xs.filter keep) (fun a => oriented (p a) sense)
        (fun a => oriented_ok _ (ok a) sense)).expect f := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    let rest := randomSubset xs p ok
    let view := fun L => project xs L keep sense
    let R := randomSubset (xs.filter keep) (fun i => oriented (p i) sense) (fun i => oriented_ok _ (ok i) sense)
    have keepTail (ys : List A) : project xs (a::ys) keep sense=view ys := by
      apply List.filter_congr
      intro v hv
      have ne : v≠a := fun h => fresh (h ▸ hv)
      simp [ne]
    have projectOn (ys : List A) : project (a::xs) (a::ys) keep sense =
        if keep a && sense then a::view ys else view ys := by
      have c := List.filter_cons (p := fun y => keep y && (decide (y∈a::ys)==sense)) (x:=a) (xs:=xs)
      change project (a::xs) (a::ys) keep sense = _ at c
      rw [c]
      change (if keep a && (decide (a∈a::ys)==sense) then a::project xs (a::ys) keep sense
        else project xs (a::ys) keep sense)=_
      rw [keepTail]
      cases keep a <;> cases sense <;> simp
    have projectOff (ys : List A) (sub : ys.Sublist xs) : project (a::xs) ys keep sense =
        if keep a && !sense then a::view ys else view ys := by
      have missing : a∉ys := fun hy => fresh (sub.subset hy)
      have c := List.filter_cons (p := fun y => keep y && (decide (y∈ys)==sense)) (x:=a) (xs:=xs)
      change project (a::xs) ys keep sense = _ at c
      rw [c]
      change (if keep a && (decide (a∈ys)==sense) then a::view ys else view ys)=_
      cases keep a <;> cases sense <;> simp [missing]
    have left : (rest.bind (fun ys => .pure (a::ys))).expect (fun ys =>
        f (project (a::xs) ys keep sense)) =
        R.expect (fun ys => f (if keep a && sense then a::ys else ys)) := by
      rw [Draw.expect_bind]
      change rest.expect (fun ys => f (project (a::xs) (a::ys) keep sense))=_
      simp only [projectOn]
      exact ih nd' (fun ys => f (if keep a && sense then a::ys else ys))
    have right : rest.expect (fun ys => f (project (a::xs) ys keep sense)) =
        R.expect (fun ys => f (if keep a && !sense then a::ys else ys)) := by
      calc
        _ = rest.expect (fun ys => f (if keep a && !sense then a::view ys else view ys)) := by
          apply Draw.expect_congr_on
          apply Draw.every_imp _ (sampled_sublists xs p ok)
          intro ys h
          exact congrArg f (projectOff ys h)
        _ = _ := ih nd' (fun ys => f (if keep a && !sense then a::ys else ys))
    change p a*(_ : Rat)+(1-p a)*rest.expect (fun ys => f (project (a::xs) ys keep sense))=_
    rw [left,right]
    cases k : keep a <;> cases se : sense <;>
      simp [R,oriented,se,k,randomSubset,Draw.expect_bind,Draw.expect] <;> grind only

private theorem Draw.expect_le {A : Type} (tree : Draw A) (f g : A→Rat) (hg : ∀ a, f a≤g a) :
    tree.expect f≤tree.expect g := by
  induction tree with
  | pure a => exact hg a
  | flip p hp a b ha hb =>
    have l := Rat.mul_le_mul_of_nonneg_left ha hp.1
    have r := Rat.mul_le_mul_of_nonneg_left hb (show 0≤1-p by grind only)
    simp only [Draw.expect]; grind only

/-- A coordinate is omitted from the upper comparison when it would
delete the root vertex itself. The root's own head is forced. -/
def forceRoot {G : FiniteTypedHypergraph} (v : G.Vertex) (b : Choices G) : Choices G :=
  ⟨fun e => b.propose e && decide (v∉G.verticesOf e), fun w => b.heads w || decide (w=v)⟩

theorem force_root_domination {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) (v : G.Vertex) :
    liveDegree G (step s b) v ≤ liveDegree G (step s (forceRoot v b)) v := by
  change (s.live.filter (fun e => decide (Survive (Proposed s.live b) b e))).countP _ ≤
    (s.live.filter (fun e => decide (Survive (Proposed s.live (forceRoot v b)) (forceRoot v b) e))).countP _
  rw [List.countP_filter,List.countP_filter]
  apply List.countP_mono_left
  intro e _ he
  obtain ⟨hv,sv⟩ := Bool.and_eq_true_iff.mp he
  refine Bool.and_eq_true_iff.mpr ⟨hv,decide_eq_true ?_⟩
  have old := of_decide_eq_true sv
  have sub : ∀ f∈Proposed s.live (forceRoot v b), f∈Proposed s.live b := by
    intro f hf
    obtain ⟨hl,hh⟩ := List.mem_filter.mp hf
    exact List.mem_filter.mpr ⟨hl,(Bool.and_eq_true_iff.mp hh).1⟩
  exact ⟨fun h => old.1 (sub e h),fun w hw => by simp [forceRoot,old.2.1 w hw],fun f hf => old.2.2 f (sub f hf)⟩

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
/-! ### Upper comparison by the independent graph with the root forced -/
namespace NibbleProcess

/-- Count incident live edges avoiding the two deletion lists. -/
def cleanCount (G : FiniteTypedHypergraph) (s : State G) (v : G.Vertex) (P : List G.Edge)
    (tails : List G.Vertex) : Nat :=
  (s.live.filter (fun e => decide (v∈G.verticesOf e))).countP (fun e =>
    decide ((∀ w∈tails, w∉G.verticesOf e) ∧ ∀ f∈P, G.EdgeDisjoint e f))

private theorem force_count_lists (G : FiniteTypedHypergraph) (s : State G) (v : G.Vertex)
    (proposed : List G.Edge) (heads : List G.Vertex) :
    let b : Choices G := ⟨fun e => decide (e∈proposed), fun w => decide (w∈heads)⟩
    liveDegree G (step s (forceRoot v b)) v =
      cleanCount G s v
      (project s.live proposed (fun f => decide (v∉G.verticesOf f)) true)
      (project (List.finRange G.vertexCount) heads (fun w => decide (w≠v)) false) := by
  let b : Choices G := ⟨fun e => decide (e∈proposed), fun w => decide (w∈heads)⟩
  let b' := forceRoot v b
  let P := project s.live proposed (fun f => decide (v∉G.verticesOf f)) true
  let W := project (List.finRange G.vertexCount) heads (fun w => decide (w≠v)) false
  have proposal (f : G.Edge) : f∈Proposed s.live b' ↔ f∈P := by
    simp [Proposed,b',b,forceRoot,P,project]
    grind
  have tail (w : G.Vertex) : w∈W ↔ b'.heads w=false := by
    simp [W,project,b',forceRoot,b]
    grind
  dsimp only
  change (s.live.filter (fun e => decide (Survive (Proposed s.live b') b' e))).countP
    (fun e => decide (v∈G.verticesOf e)) = cleanCount G s v P W
  unfold cleanCount
  rw [List.countP_filter,List.countP_filter]
  apply List.countP_congr
  intro e _
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨inc,_,hs,nonmeet⟩
    refine ⟨⟨?_,fun f hf => nonmeet f ((proposal f).mpr hf)⟩,inc⟩
    intro w hw he
    have h := (tail w).mp hw
    rw [hs w he] at h
    contradiction
  · rintro ⟨⟨ws,ds⟩,inc⟩
    refine ⟨inc,?_,?_,fun f hf => ds f ((proposal f).mp hf)⟩
    · intro h
      exact ds e ((proposal e).mp h) v inc inc
    · intro w hw
      cases h : b'.heads w
      · exact False.elim (ws w ((tail w).mpr h) hw)
      · rfl

/-- The unconditioned probability of a post-round excess at v is bounded
by sampling only proposals missing v and tail coins away from v. -/
theorem post_degree_projection (G : FiniteTypedHypergraph) (s : State G) (nd : s.live.Nodup)
    (r : Round G) (v : G.Vertex) (threshold : Rat) :
    (drawChoices s r).expect (fun b => indicator (decide (threshold < (liveDegree G (step s b) v : Rat)))) ≤
    ((randomSubset (s.live.filter (fun f => decide (v∉G.verticesOf f))) (fun _ => r.proposal)
      (fun _ => r.proposalValid)).expect (fun proposed =>
      (randomSubset ((List.finRange G.vertexCount).filter (fun w => decide (w≠v)))
        (fun w => 1-r.head s w) (fun w => oriented_ok _ (r.headValid s w) false)).expect (fun tails =>
        indicator (decide (threshold < (cleanCount G s v proposed tails : Rat)))))) := by
  let cut := fun n : Nat => indicator (decide (threshold < (n:Rat)))
  have mono (n m : Nat) (h : n≤m) : cut n≤cut m := by
    have cmp := Rat.natCast_le_natCast.mpr h
    unfold cut indicator
    by_cases a : threshold<(n:Rat)
    · have b : threshold<(m:Rat) := by grind only
      simp [a,b]; exact Rat.le_refl
    · simp [a]
      split <;> decide
  let ep := fun f : G.Edge => decide (v∉G.verticesOf f)
  let vp := fun w : G.Vertex => decide (w≠v)
  let es := s.live
  let vs := List.finRange G.vertexCount
  let hp := r.head s
  let tOk := fun w => oriented_ok (hp w) (r.headValid s w) false
  let g := fun P => (randomSubset (vs.filter vp) (fun w => 1-hp w) tOk).expect
      (fun W => cut (cleanCount G s v P W))
  calc
    _ ≤ (drawChoices s r).expect (fun b => cut (liveDegree G (step s (forceRoot v b)) v)) :=
      Draw.expect_le _ _ _ (fun b => mono _ _ (force_root_domination s b v))
    _ = (randomSubset es (fun _ => r.proposal) (fun _ => r.proposalValid)).expect
          (fun chosen => g (project es chosen ep true)) := by
      rw [drawChoices,Draw.expect_bind]
      congr 1
      funext P
      rw [Draw.expect_bind]
      change (randomSubset vs hp _).expect (fun H =>
        cut (liveDegree G (step s (forceRoot v ⟨fun e => decide (e∈P),fun w => decide (w∈H)⟩)) v))=_
      simp only [force_count_lists]
      exact projected_sampling vs (finRange_nodup _) hp (r.headValid s) vp false
        (fun W => cut (cleanCount G s v (project es P ep true) W))
    _ = _ := projected_sampling es nd _ _ ep true g

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
/-! ### Identifying the independent subset and bit-coordinate experiments -/
namespace NibbleProcess

private def selected {A : Type} : List A → List Bool → List A
  | [], _ => []
  | _::_, [] => []
  | x::xs, b::bs => if b then x::selected xs bs else selected xs bs

private theorem subset_to_average {A : Type} (xs : List A) (p : A→Rat) (ok : ∀ a, 0≤p a ∧ p a≤1)
    (coordinate : A→NibbleTail.Coordinate) (cal : ∀ a, (coordinate a).probability=p a)
    (test : List A→Rat) :
    (randomSubset xs p ok).expect test =
      NibbleTail.average (xs.map coordinate) (fun bs => test (selected xs bs)) := by
  induction xs generalizing test with
  | nil => rfl
  | cons x xs ih =>
    simp only [randomSubset,Draw.expect,Draw.expect_bind,List.map_cons,NibbleTail.average,selected]
    rw [cal,ih (fun ys => test (x::ys)),ih test,Rat.add_comm]
    rfl

private theorem average_append (xs ys : List NibbleTail.Coordinate) (f : List Bool→Rat) :
    NibbleTail.average (xs++ys) f =
      NibbleTail.average xs (fun as => NibbleTail.average ys (fun bs => f (as++bs))) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,NibbleTail.average]
    rw [ih,ih]

private theorem average_congr {cs : List NibbleTail.Coordinate} {f g : List Bool→Rat}
    (h : ∀ bs, bs.length=cs.length → f bs=g bs) : NibbleTail.average cs f=NibbleTail.average cs g := by
  induction cs generalizing f g with
  | nil => exact h [] rfl
  | cons c cs ih =>
    simp only [NibbleTail.average]
    rw [ih (f := fun bs => f (false::bs)) (g := fun bs => g (false::bs)) (fun bs eq => h _ (by simp [eq])),
      ih (f := fun bs => f (true::bs)) (g := fun bs => g (true::bs)) (fun bs eq => h _ (by simp [eq]))]

private theorem live_selected {E A : Type} (xs : List A) (k : A→NibbleTail.Killer E) (bs : List Bool) (e : E) :
    NibbleTail.live (xs.map k) bs e = (selected xs bs).all (fun a => !((k a).kills e)) := by
  induction xs generalizing bs with
  | nil => rfl
  | cons x xs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      cases b <;> simp [List.map_cons,NibbleTail.live,selected,ih]

private theorem live_append {E : Type} (xs ys : List (NibbleTail.Killer E))
    (as bs : List Bool) (lengths : as.length=xs.length) (e : E) :
    NibbleTail.live (xs++ys) (as++bs) e = (NibbleTail.live xs as e && NibbleTail.live ys bs e) := by
  induction xs generalizing as with
  | nil =>
    obtain rfl : as=[] := List.length_eq_zero_iff.mp lengths
    rfl
  | cons x xs ih =>
    cases as with
    | nil => simp at lengths
    | cons a as =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at lengths
      simp only [List.cons_append,NibbleTail.live,ih as lengths,Bool.and_assoc]

/-- Sampling two families of independently active deletion indices gives
exactly the same post-degree distribution as the bounded-difference
product used in the concentration theorem. -/
theorem two_lists_killing {E A B : Type} (es : List E) (xs : List A) (ys : List B)
    (ka : A→NibbleTail.Killer E) (kb : B→NibbleTail.Killer E) (test : Nat→Rat) :
    (randomSubset xs (fun a => (ka a).prob) (fun a => (ka a).range)).expect (fun P =>
      (randomSubset ys (fun b => (kb b).prob) (fun b => (kb b).range)).expect (fun W =>
        test (es.countP (fun e => P.all (fun a => !((ka a).kills e)) && W.all (fun b => !((kb b).kills e)))))) =
    let ks := xs.map ka ++ ys.map kb
    NibbleTail.average (ks.map (NibbleTail.killerCoordinate es)) (fun bs =>
      test (NibbleTail.survivingCount es (fun _ => true) ks bs)) := by
  let ca := fun a => NibbleTail.killerCoordinate es (ka a)
  let cb := fun b => NibbleTail.killerCoordinate es (kb b)
  rw [subset_to_average xs (fun a => (ka a).prob) (fun a => (ka a).range) ca (fun _ => rfl)]
  simp only [subset_to_average ys (fun b => (kb b).prob) (fun b => (kb b).range) cb (fun _ => rfl)]
  rw [List.map_append,average_append]
  simp only [List.map_map,Function.comp_def]
  apply average_congr
  intro as ha
  apply average_congr
  intro bs _
  congr 1
  unfold NibbleTail.survivingCount
  apply List.countP_congr
  intro e _
  rw [live_append _ _ _ _ (by simpa using ha),live_selected,live_selected,Bool.true_and]

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
/-! ### The actual sampler's post-round degree bound -/
namespace NibbleProcess

private theorem randomSubset_image {A B : Type} (xs : List A) (f : A→B) (p : B→Rat)
    (ok : ∀ b, 0≤p b ∧ p b≤1) (test : List B→Rat) :
    (randomSubset (xs.map f) p ok).expect test =
      (randomSubset xs (fun a => p (f a)) (fun a => ok (f a))).expect (fun L => test (L.map f)) := by
  induction xs generalizing test with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,randomSubset,Draw.expect,Draw.expect_bind]
    rw [ih (fun L => test (f x::L)),ih test]

private theorem filtered_indices {A : Type} (xs : List A) (keep : A→Bool) :
    xs.filter keep = ((List.finRange xs.length).filter (fun i => keep (xs.get i))).map xs.get := by
  have z := congrArg (List.filter keep) (index_list xs)
  rw [List.filter_map] at z
  exact z.symm

private theorem clean_reindexed (G : FiniteTypedHypergraph) (s : State G) (v : G.Vertex)
    (P : List (residual G s).Edge) (W : List G.Vertex) (p : Rat) (hp : 0≤p ∧ p≤1)
    (tail : G.Vertex→Rat) (ht : ∀ w, 0≤tail w ∧ tail w≤1) :
    cleanCount G s v (P.map s.live.get) W =
      (Nibble.through (residual G s) v).countP (fun e =>
        P.all (fun f => !((NibbleTail.proposalKiller (residual G s) p hp f).kills e)) &&
        W.all (fun w => !((NibbleTail.tailKiller (residual G s) tail ht w).kills e))) := by
  unfold cleanCount
  rw [filtered_indices,List.countP_map]
  apply List.countP_congr
  intro i _
  simp only [Function.comp_def,decide_eq_true_eq,List.mem_map,forall_exists_index,and_imp,
    Bool.and_eq_true,List.all_eq_true,NibbleTail.proposalKiller,NibbleTail.tailKiller]
  have resolve (f : (residual G s).Edge) :
      (!( (G.verticesOf (s.live.get f)).any (fun w => decide (w∈G.verticesOf (s.live.get i)))))=true ↔
        G.EdgeDisjoint (s.live.get i) (s.live.get f) := by
    simp [FiniteTypedHypergraph.EdgeDisjoint]
    grind
  change _ ↔ ((∀ f∈P, (!((G.verticesOf (s.live.get f)).any (fun w => decide (w∈G.verticesOf (s.live.get i)))))=true)
    ∧ ∀ w∈W, (!(decide (w∈G.verticesOf (s.live.get i))))=true)
  simp only [resolve,Bool.not_eq_true',decide_eq_false_iff_not]
  grind

/-- Distributional comparison for each vertex of the *actual* adaptive
sampler. The graph used by concentration is the residual reindexing of
this state and all tree, subset, and degree-count identities are explicit. -/
theorem draw_degree_to_product (G : FiniteTypedHypergraph) (s : State G) (nd : s.live.Nodup)
    (r : Round G) (v : G.Vertex) (cap : Rat) :
    let H := residual G s
    let tail := fun w => 1-r.head s w
    let ht := fun w => oriented_ok _ (r.headValid s w) false
    let ks := NibbleTail.conditionalCoordinates H v r.proposal r.proposalValid tail ht
    let es := Nibble.through H v
    (drawChoices s r).expect (fun b => indicator (decide (cap < (liveDegree G (step s b) v : Rat)))) ≤
      NibbleTail.average (ks.map (NibbleTail.killerCoordinate es)) (fun bs =>
        indicator (decide (cap < (NibbleTail.survivingCount es (fun _ => true) ks bs : Rat)))) := by
  let H := residual G s
  let tail := fun w => 1-r.head s w
  let ht := fun w => oriented_ok _ (r.headValid s w) false
  let ks := NibbleTail.conditionalCoordinates H v r.proposal r.proposalValid tail ht
  let es := Nibble.through H v
  let xs := (List.finRange H.edgeCount).filter (fun f => decide (v∉H.verticesOf f))
  let ys := (List.finRange H.vertexCount).filter (fun w => decide (w≠v))
  let ka := NibbleTail.proposalKiller H r.proposal r.proposalValid
  let kb := NibbleTail.tailKiller H tail ht
  let test := fun n : Nat => indicator (decide (cap<(n:Rat)))
  have proj := post_degree_projection G s nd r v cap
  rw [filtered_indices s.live (fun f => decide (v∉G.verticesOf f)),randomSubset_image] at proj
  apply Rat.le_trans proj
  change _ ≤ NibbleTail.average (ks.map (NibbleTail.killerCoordinate es)) _
  have law := two_lists_killing es xs ys ka kb test
  have eq : (randomSubset xs (fun _ => r.proposal) (fun _ => r.proposalValid)).expect (fun M =>
      (randomSubset ys tail ht).expect (fun W => test (cleanCount G s v (M.map s.live.get) W))) =
      NibbleTail.average (ks.map (NibbleTail.killerCoordinate es)) (fun bs =>
        test (NibbleTail.survivingCount es (fun _ => true) ks bs)) := by
    refine Eq.trans ?_ law
    congr 1
    funext P
    congr 1
    funext W
    exact congrArg test (clean_reindexed G s v P W r.proposal r.proposalValid tail ht)
  have equality_le {a b : Rat} (e : a=b) : a≤b := e ▸ Rat.le_refl
  exact equality_le eq

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
/-! ### Failure of the actual all-vertex degree check -/
namespace NibbleProcess

private theorem average_le (cs : List NibbleTail.Coordinate) (f g : List Bool→Rat)
    (h : ∀ bs, f bs≤g bs) : NibbleTail.average cs f≤NibbleTail.average cs g := by
  induction cs generalizing f g with
  | nil => exact h []
  | cons c cs ih =>
    have l := ih (fun bs => f (false::bs)) (fun bs => g (false::bs)) (fun bs => h (false::bs))
    have hi := ih (fun bs => f (true::bs)) (fun bs => g (true::bs)) (fun bs => h (true::bs))
    have p := Rat.mul_le_mul_of_nonneg_left hi c.bounds.1
    have q := Rat.mul_le_mul_of_nonneg_left l (show 0≤1-c.probability by have := c.bounds.2; grind only)
    simp only [NibbleTail.average]; grind only

/-- The degree-tail estimate for drawChoices and step at an arbitrary
live state, with the expectation from the corrected incidence identity.
Only deterministic numerical inputs remain in this one-root bound. -/
theorem actual_degree_tail (G : FiniteTypedHypergraph) (state : State G) (nd : state.live.Nodup) (r : Round G)
    (v : G.Vertex) (k C D : Nat) (hr : 0<k) (rank : ∀ e, (G.verticesOf e).length≤k) (codes : G.CodegreeCap C)
    (degree : ∀ w, liveDegree G state w≤D) (T : Rat) (Tpos : 0≤T) (tBound : ∀ w, 1-r.head state w≤T)
    (x slope : Rat) (j m : Nat) (xpos : 0≤x) (spos : 0<slope)
    (vpos : 0<Nibble.marginal (residual G state) r.proposal (r.head state) v)
    (room : Nibble.conditionalDegree (residual G state) r.proposal (r.head state) v + x ≤ r.nextCap v)
    (jump : 2*slope*((k*C:Nat):Rat) ≤ 1) (tgt : (j:Rat)≤slope*x)
    (var : 4*slope^2*(((k*C:Nat):Rat)*((liveDegree G state v:Rat)*((k:Rat)*(r.proposal*(D:Rat)+T))))≤(m:Rat)) :
    (2:Rat)^j*(drawChoices state r).expect (fun b =>
      indicator (decide (r.nextCap v < (liveDegree G (step state b) v : Rat)))) ≤ (2:Rat)^m := by
  let H := residual G state
  let tail := fun w => 1-r.head state w
  let ht := fun w => oriented_ok _ (r.headValid state w) false
  let es := Nibble.through H v
  let ks := NibbleTail.conditionalCoordinates H v r.proposal r.proposalValid tail ht
  let cs := ks.map (NibbleTail.killerCoordinate es)
  let F := fun bs => (NibbleTail.survivingCount es (fun _ => true) ks bs : Rat)
  have transfer := draw_degree_to_product G state nd r v (r.nextCap v)
  have center := NibbleTail.graph_mean_eq_conditionalDegree H v r.proposal r.proposalValid (r.head state) ht vpos
  change NibbleTail.average cs F=Nibble.conditionalDegree H r.proposal (r.head state) v at center
  have dom : NibbleTail.average cs (fun bs => indicator (decide (r.nextCap v<F bs))) ≤
      NibbleTail.average cs (fun bs => if x≤F bs-NibbleTail.average cs F then 1 else 0) := by
    apply average_le
    intro bs
    by_cases yes : r.nextCap v<F bs
    · have fin : x≤F bs-NibbleTail.average cs F := by
        rw [center]; change Nibble.conditionalDegree H r.proposal (r.head state) v+x≤r.nextCap v at room
        grind only
      simp [yes,fin,indicator]; exact Rat.le_refl
    · simp [yes,indicator]
      split <;> decide
  have hit := Rat.le_trans transfer dom
  have endTail := NibbleTail.post_degree_tail H v k C D hr (fun e => rank (state.live.get e))
    (residual_codegrees G state nd C codes) (fun w => (residual_degree G state w) ▸ degree w)
    r.proposal T r.proposalValid Tpos tail ht tBound x slope j m xpos spos jump tgt
    (by rw [show H.degree v = liveDegree G state v from residual_degree _ _ _]; exact var)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hit (Rat.pow_nonneg (by decide : (0:Rat)≤2))) endTail

private theorem Draw.expect_add {A : Type} (tree : Draw A) (f g : A→Rat) :
    tree.expect (fun a => f a+g a)=tree.expect f+tree.expect g := by
  induction tree with
  | pure a => rfl
  | flip p hp a b ha hb => simp only [Draw.expect,ha,hb]; grind only

private theorem Draw.expect_zero {A : Type} (tree : Draw A) : tree.expect (fun _ => 0)=0 := by
  induction tree with
  | pure a => rfl
  | flip p hp a b ha hb => simp [Draw.expect,ha,hb,Rat.mul_zero,Rat.zero_add]

private theorem Draw.expect_sum {A B : Type} (tree : Draw A) (xs : List B) (f : A→B→Rat) :
    tree.expect (fun a => (xs.map (f a)).sum)=(xs.map (fun b => tree.expect (fun a => f a b))).sum := by
  induction xs with
  | nil => exact tree.expect_zero
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Draw.expect_add,ih]

private theorem indicator_union {A : Type} (xs : List A) (f : A→Bool) :
    indicator (!(xs.all f)) ≤ (xs.map (fun i => indicator (!(f i)))).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons i xs ih =>
    have ns : 0≤(xs.map (fun m => indicator (!(f m)))).sum := Nibble.sumNonneg _ (by
      intro a ha
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp ha
      cases f m <;> decide)
    cases hi : f i <;> simp [hi,indicator] at * <;> grind only

/-- Summing the one-root tails for the actual degreeCheck, on the same
draw. Different vertices' bad events need not be independent. -/
theorem actual_stop_bound (G : FiniteTypedHypergraph) (s : State G) (r : Round G) (j m : Nat)
    (rootBound : ∀ v, (2:Rat)^j*(drawChoices s r).expect (fun b =>
      indicator (decide (r.nextCap v < (liveDegree G (step s b) v : Rat)))) ≤ (2:Rat)^m) :
    (2:Rat)^j*(drawChoices s r).expect (fun b => indicator (!(degreeCheck (step s b) r.nextCap))) ≤
      (G.vertexCount:Rat)*(2:Rat)^m := by
  let V := List.finRange G.vertexCount
  let tree := drawChoices s r
  let fail := fun (b : Choices G) v => indicator (decide (r.nextCap v < (liveDegree G (step s b) v : Rat)))
  have union (b) : indicator (!(degreeCheck (step s b) r.nextCap)) ≤ (V.map (fail b)).sum := by
    have z := indicator_union V (fun v => decide ((liveDegree G (step s b) v : Rat)≤r.nextCap v))
    change indicator (!(degreeCheck (step s b) r.nextCap)) ≤ _ at z
    apply Rat.le_trans z
    suffices e : V.map (fun i => indicator (!(decide ((liveDegree G (step s b) i:Rat)≤r.nextCap i))))=V.map (fail b) by
      rw [e]; exact Rat.le_refl
    apply List.map_congr_left
    intro v _
    unfold fail
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [Rat.not_le]
  have low := Draw.expect_le tree _ _ union
  rw [Draw.expect_sum] at low
  have pos : 0≤(2:Rat)^j := Rat.pow_nonneg (by decide)
  have total := Nibble.scaledSumBound V (fun v => tree.expect (fun b => fail b v)) ((2:Rat)^j) ((2:Rat)^m)
    (fun v _ => by rw [Rat.mul_comm]; exact rootBound v)
  rw [Rat.mul_comm (2^j)] at *
  simpa [V] using Rat.le_trans (Rat.mul_le_mul_of_nonneg_right low pos) total

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess

/-- A quarter of the inflation slack remains available for concentration
when eight times the per-edge overlap budget is at most eta. -/
theorem inflation_margin (base next q κ a η x : Rat)
    (base0 : 0≤base) (next0 : 0≤next) (q0 : 0≤q)
    (a0 : 0≤a) (η0 : 0≤η) (η1 : η≤1) (fee : 8*a≤η) (bern : 1-a≤κ)
    (x0 : 0≤x) (xsmall : 4*x≤η*next) (rec : next*q=(1+η)*base) :
    base ≤ (next-x)*q*κ := by
  have nq := Rat.mul_nonneg next0 q0
  have xq := Rat.mul_nonneg x0 q0
  have nextRange := Rat.mul_le_mul_of_nonneg_right η1 next0
  have step := Rat.mul_le_mul_of_nonneg_right xsmall q0
  have charge := Rat.mul_le_mul_of_nonneg_right fee nq
  have aux : 0≤(next-x)*q := Rat.mul_nonneg (by grind only) q0
  have h := Rat.mul_le_mul_of_nonneg_left bern aux
  have rem := Rat.mul_nonneg a0 xq
  have ebase := Rat.mul_nonneg η0 base0
  have e2 := Rat.mul_le_mul_of_nonneg_right η1 ebase
  have mulrec : η*(next*q) = η*((1+η)*base) := congrArg (fun z => η*z) rec
  grind only

/-- For the graph centered at a root, the degree margin follows from
the deterministic capacity recurrence, rank/codegree and per-proposal
error budget. -/
theorem capacity_separates_conditional_mean (G : FiniteTypedHypergraph) (v : G.Vertex)
    (p : Rat) (hp : 0≤p ∧ p<1) (heads : G.Vertex→Rat) (coins : ∀ w, 0≤heads w ∧ heads w≤1)
    (k C : Nat) (rank : ∀ e,(G.verticesOf e).length=k) (code : G.CodegreeCap C)
    (Q q D next η x : Rat) (common : ∀ e, Nibble.product ((G.verticesOf e).map (Nibble.marginal G p heads))=Q)
    (qm : Nibble.marginal G p heads v=q) (pos : 0<q) (Q0 : 0≤Q) (cap : (G.degree v:Rat)≤D)
    (next0 : 0≤next) (η0 : 0≤η) (η1 : η≤1)
    (fee : 8*(((Nibble.pairCount k*C : Nat):Rat)*p)≤η)
    (x0 : 0≤x) (xs : 4*x≤η*next) (rec : next*q=(D*Q)*(1+η)) :
    Nibble.conditionalDegree G p heads v + x≤next := by
  let m := Nibble.pairCount k*C
  let a := (m:Rat)*p
  let κ := (1-p)^m
  have range := And.intro hp.1 (Rat.le_of_lt hp.2)
  have mean := Nibble.conditional_degree_bound G p heads v k C Q range coins (qm ▸ pos) code rank common
  rw [qm] at mean
  have bern := Nibble.power_survival_lower p range m
  have pp : 0<(1-p) := by grind only
  have positive : 0<κ := Rat.pow_pos pp
  have D0 := Rat.le_trans (Rat.natCast_nonneg (a:=G.degree v)) cap
  have scal := inflation_margin (D*Q) next q κ a η x (Rat.mul_nonneg D0 Q0) next0 (Rat.le_of_lt pos)
    (Rat.mul_nonneg Rat.natCast_nonneg hp.1) η0 η1 fee bern x0 xs (by rw [rec,Rat.mul_comm])
  exact centered_margin _ _ D Q q κ next x mean cap pos positive Q0 scal

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
/-! ### Integer powers used to certify the growing-rank error budgets -/
namespace NibbleScale

/-- A rational integer power, transported through exponent arithmetic
without expanding powers whose exponents are of order 100000. -/
def scale (B : Nat) (i : Int) : Rat := (B:Rat)^i

private theorem pos (B : Nat) (hB : 2≤B) (i : Int) : 0<scale B i := by
  have bound : (2:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr hB
  exact Rat.zpow_pos (show 0<(B:Rat) by grind only)

private theorem nn (B : Nat) (hB : 2≤B) (i : Int) : 0≤scale B i := Rat.le_of_lt (pos B hB i)

private theorem mul (B : Nat) (hB : 2≤B) (i j : Int) : scale B i*scale B j=scale B (i+j) := by
  have bound : (2:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr hB
  exact (Rat.zpow_add (q:=(B:Rat)) (by grind only) i j).symm

private theorem mono (B : Nat) (hB : 2≤B) (i j : Int) (le : i≤j) : scale B i≤scale B j := by
  let k := (j-i).toNat
  have eq : j=i+(k:Nat) := by dsimp [k]; omega
  have bound : (2:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr hB
  have inc := NibbleTail.power_mono (B:Rat) (by grind only) (Nat.zero_le k)
  rw [Rat.pow_zero] at inc
  rw [eq,←mul B hB]
  have c := Rat.mul_le_mul_of_nonneg_left inc (nn B hB i)
  rw [Rat.mul_one] at c
  exact c

private theorem constant_le (B : Nat) (hB : 2≤B) (c : Nat) (a : Nat)
    (small : c≤2^a) : (c:Rat)≤scale B (a:Int) := by
  have h := Rat.natCast_le_natCast.mpr (Nat.le_trans small (Nat.pow_le_pow_left hB a))
  simpa only [scale,Rat.zpow_natCast,Rat.natCast_pow] using h

private theorem mult_bound (B : Nat) (hB : 2≤B) {x y : Rat} (i j : Int)
    (hx : x≤scale B i) (hy : y≤scale B j) (y0 : 0≤y) :
    x*y≤scale B (i+j) := by
  rw [←mul B hB]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx y0)
    (Rat.mul_le_mul_of_nonneg_left hy (nn B hB i))

private theorem lift_bound (B : Nat) (hB : 2≤B) {x : Rat} {i : Int}
    (hx : x≤scale B i) (j : Int) (h : i≤j) : x≤scale B j :=
  Rat.le_trans hx (mono B hB i j h)

private theorem add_bound (B : Nat) (hB : 2≤B) {x y : Rat} {i : Int}
    (hx : x≤scale B i) (hy : y≤scale B i) : x+y≤scale B (1+i) := by
  have hb : (2:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr hB
  have h := Rat.mul_le_mul_of_nonneg_right hb (nn B hB i)
  rw [←mul B hB]
  change _ ≤ (B:Rat)^(1:Int)*scale B i
  rw [Rat.zpow_one]
  exact Rat.le_trans (by grind only) h

private theorem pair_square (d : Nat) : Nibble.pairCount d≤d*d := by
  have it := Nibble.twice_pair_count d
  have h := Nat.mul_le_mul_left d (Nat.sub_le d 1)
  omega

/-- Both the degree-margin error and the complete target-overlap error,
uniform in every assignment of at most B^10001 targets and in its history.
The second term already includes the full number of rounds. -/
theorem overlap_budgets (B r C s T : Nat) (hB : 2≤B) (p : Rat) (hp : 0≤p ∧ p≤scale B (-97348))
    (rk : (r:Rat)≤scale B 1) (cc : (C:Rat)≤scale B 25001) (tar : (s:Rat)≤scale B 10001)
    (time : (T:Rat)≤scale B 4) :
    8*(((Nibble.pairCount r*C:Nat):Rat)*p) ≤ scale B (-5000) ∧
    2*((T:Rat)*((s+Nibble.pairCount (r*s)*C:Nat):Rat)*p) ≤ scale B (-52337) := by
  have nat0 (v:Nat) : (0:Rat)≤v := Rat.natCast_nonneg
  have pair {d : Nat} {i : Int} (hd : (d:Rat)≤scale B i) : (Nibble.pairCount d:Rat)≤scale B (i+i) := by
    have h := Rat.natCast_le_natCast.mpr (pair_square d)
    rw [Rat.natCast_mul] at h
    exact Rat.le_trans h (mult_bound B hB i i hd hd (nat0 d))
  have square := pair rk
  have root := mult_bound B hB (1+1) 25001 square cc (nat0 C)
  have unit := mult_bound B hB _ (-97348) root hp.2 hp.1
  have eight := constant_le B hB 8 3 (by decide)
  have res := mult_bound B hB 3 _ eight unit (Rat.mul_nonneg (Rat.mul_nonneg (nat0 _) (nat0 C)) hp.1)
  have roots := mult_bound B hB 1 10001 rk tar (nat0 s)
  rw [←Rat.natCast_mul] at roots
  have joint := mult_bound B hB _ 25001 (pair roots) cc (nat0 C)
  rw [←Rat.natCast_mul] at joint
  have upd := add_bound B hB (lift_bound B hB tar 45005 (by decide)) joint
  rw [←Rat.natCast_add] at upd
  have all := mult_bound B hB 4 _ time upd (nat0 _)
  have loss := mult_bound B hB _ _ all hp.2 hp.1
  have twice := mult_bound B hB 1 _ (constant_le B hB 2 1 (by decide)) loss
    (Rat.mul_nonneg (Rat.mul_nonneg (nat0 T) (nat0 _)) hp.1)
  rw [Rat.natCast_mul]
  exact ⟨lift_bound B hB res (-5000) (by decide),twice⟩

end NibbleScale

end NoFourCircle


namespace NoFourCircle
namespace NibbleScale
open NibbleSchedule

set_option exponentiation.threshold 110000

private theorem pow_scale (B : Nat) (hB : 2≤B) (i : Int) (j : Nat) :
    (scale B i)^j=scale B ((j:Int)*i) := by
  induction j with
  | zero => simp [scale]
  | succ j ih =>
    rw [Rat.pow_succ,ih,mul B hB]
    congr 1
    simp [Int.add_mul]

private theorem reciprocal (B : Nat) : (1/(B:Rat)) = scale B (-1) := by
  change _=(B:Rat)^(-(1:Int))
  rw [Rat.zpow_neg,Rat.zpow_one,Rat.div_def,Rat.one_mul]

private theorem low_mul (B : Nat) (hB : 2≤B) (i j : Int) {x y : Rat}
    (hx : scale B i≤x) (hy : scale B j≤y) : scale B (i+j)≤x*y := by
  rw [←mul B hB]
  have y0 := Rat.le_trans (nn B hB j) hy
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hy (nn B hB i)) (Rat.mul_le_mul_of_nonneg_right hx y0)

private theorem low_div (B : Nat) (hB : 2≤B) {x y z : Rat} (i j : Int)
    (eq : z*y=x) (lo : scale B i≤x) (hi : y≤scale B j) (z0 : 0≤z) :
    scale B (i-j)≤z := by
  apply Rat.le_of_mul_le_mul_right _ (pos B hB j)
  rw [mul B hB,show i-j+j=i by omega]
  exact Rat.le_trans lo (eq ▸ Rat.mul_le_mul_of_nonneg_left hi z0)

private theorem up_div (B : Nat) (hB : 2≤B) {x y z : Rat} (i j : Int)
    (eq : z*y=x) (hi : x≤scale B i) (lo : scale B j≤y) (z0 : 0≤z) :
    z≤scale B (i-j) := by
  apply Rat.le_of_mul_le_mul_right _ (pos B hB j)
  rw [mul B hB,show i-j+j=i by omega]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left lo z0) (eq ▸ hi)

private theorem fraction_nn (x y : Rat) (x0 : 0≤x) (y0 : 0<y) : 0≤x/y := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg x0 (Rat.le_of_lt (Rat.inv_pos.mpr y0))

/-- Rank-dependent lower bound P≥B⁻⁶⁵⁶ from the actual slot counts.
The growth condition 2^R≤B is the dyadic formulation of the choice R≪log n. -/
theorem product_scale {I : Type} (slots : List I) (θ : I→Rat) (B R t : Nat) (η h : Rat)
    (hB : 2≤B) (logB : 2^R≤B) (elapsed : h*geometricTime η t≤1-1/(B:Rat))
    (theta : ∀ i∈slots, 0≤θ i ∧ θ i≤1)
    (small : ((slots.filter (fun i => decide (2*θ i≤1))).map θ).sum≤(80*R:Nat))
    (large : (slots.filter (fun i => !decide (2*θ i≤1))).length≤336)
    (P0 : 0≤P slots θ h η t) : scale B (-656)≤P slots θ h η t := by
  let b : Rat := 1/(B:Rat)
  have bounds : 0≤b ∧ b≤1 := by
    rw [show b=scale B (-1) from reciprocal _]
    exact ⟨nn B hB _,mono B hB (-1) 0 (by decide)⟩
  have lower := common_product_lower slots θ h η b t (80*R) 336 elapsed theta bounds small large
  have mon : (2:Rat)^(4*(80*R))≤scale B 320 := by
    have f : 2^(4*(80*R))≤B^320 := by
      have e : 4*(80*R)=R*320 := by omega
      rw [e,Nat.pow_mul]
      exact Nat.pow_le_pow_left logB _
    have cast := Rat.natCast_le_natCast.mpr f
    simpa only [Rat.natCast_pow,Rat.natCast_ofNat] using cast
  have up := Rat.mul_le_mul_of_nonneg_left mon P0
  apply Rat.le_of_mul_le_mul_right _ (pos B hB 320)
  rw [mul B hB]
  have bpow : b^336=scale B (-336) := by
    change (1/(B:Rat))^336=_
    rw [reciprocal]
    exact pow_scale B hB (-1) 336
  rw [bpow] at lower
  exact Rat.le_trans lower up

/-- Raw parameter estimates for each round, expressed in powers of B.
The only time-dependent inputs are the previously proved bounds on z, P,
and growth. No power of the number of types occurs in the constants. -/
theorem round_parameter_scales {I : Type} (slots : List I) (θ : I→Rat) (B t : Nat) (η D : Rat) (i : I)
    (hB : 2≤B) (Dlo : scale B 98000≤D) (Dhi : D≤scale B 100002)
    (theta : scale B (-1)≤θ i ∧ θ i≤1)
    (zBound : scale B (-1)≤z (θ i) ((1/(B:Rat))^4) η t ∧ z (θ i) ((1/(B:Rat))^4) η t≤1)
    (PBound : scale B (-656) ≤ P slots θ ((1/(B:Rat))^4) η t ∧ P slots θ ((1/(B:Rat))^4) η t ≤ 1)
    (gBound : 1≤(1+η)^t ∧ (1+η)^t≤2) :
    let h := (1/(B:Rat))^4
    let p := probability slots θ h η D t
    let d := capacity slots θ h η D t i
    (scale B (-100006)≤p ∧ p≤scale B (-97348)) ∧
    (scale B 97343≤d ∧ d≤scale B 100004) := by
  let h : Rat := (1/(B:Rat))^4
  let den := D*P slots θ h η t
  let zz := z (θ i) h η t
  let p := probability slots θ h η D t
  let d := capacity slots θ h η D t i
  let prod := P slots θ h η t
  let A := (1+η)^t
  have hEq : h=scale B (-4) := by change (1/(B:Rat))^4=_; rw [reciprocal]; exact pow_scale B hB (-1) 4
  have hLo : scale B (-4)≤h := by rw [hEq]; exact Rat.le_refl
  have hHi : h≤scale B (-4) := by rw [hEq]; exact Rat.le_refl
  have denLo := low_mul B hB 98000 (-656) Dlo PBound.1
  have P0 := Rat.le_trans (nn B hB _) PBound.1
  have denHi := mult_bound B hB 100002 0 Dhi PBound.2 P0
  have strict {a : Rat} {j : Int} (l : scale B j≤a) : 0<a :=
    Rat.not_le.mp (fun bad => (Rat.not_le.mpr (pos B hB j)) (Rat.le_trans l bad))
  have denPos := strict denLo
  have zPos := strict zBound.1
  have h0 := Rat.le_trans (nn B hB _) hLo
  have p0 : 0≤p := fraction_nn h den h0 denPos
  have pDen : p*den=h := Rat.div_mul_cancel (Rat.ne_of_gt denPos)
  have pl := low_div B hB (-4) 100002 pDen hLo denHi p0
  have pu := up_div B hB (-4) 97344 pDen hHi denLo p0
  have d1 := low_mul B hB (-1) 98000 theta.1 Dlo
  have d2 := low_mul B hB _ 0 d1 gBound.1
  have d3 := low_mul B hB _ (-656) d2 PBound.1
  have pD := Rat.le_trans (nn B hB _) Dlo
  have g0 := Rat.le_trans (show (0:Rat)≤1 by decide) gBound.1
  have u1 := mult_bound B hB 0 100002 theta.2 Dhi pD
  have u2 := mult_bound B hB _ 1 u1 (Rat.le_trans gBound.2 (constant_le B hB 2 1 (by decide))) g0
  have u3 := mult_bound B hB _ 0 u2 PBound.2 P0
  have num0 := Rat.le_trans (nn B hB _) d3
  have d0 : 0≤d := fraction_nn _ zz num0 zPos
  have dDen : d*zz=θ i*D*A*prod := Rat.div_mul_cancel (Rat.ne_of_gt zPos)
  have dl := low_div B hB 97343 0 dDen d3 zBound.2 d0
  have du := up_div B hB 100003 (-1) dDen u3 zBound.1 d0
  exact ⟨⟨pl,pu⟩,dl,du⟩

end NibbleScale

end NoFourCircle


namespace NoFourCircle
namespace NibbleScale

set_option exponentiation.threshold 110000

/-- The slope, deviation and integer exponents for the actual one-root
tail. The row load includes both kinds of deletion coordinates.
The resulting exponent B^52341 dominates the variance charge B^45011. -/
theorem freedman_budgets (B r C d : Nat) (hB : 2≤B) (rk : (r:Rat)≤scale B 1)
    (cc : (C:Rat)≤scale B 25001) (dd : (d:Rat)≤scale B 100004)
    (load η next : Rat) (weight : 0≤load ∧ load≤1)
    (infl : scale B (-5000)≤η) (nextCap : scale B 97343≤next) :
    let slope := scale B (-40000)
    let x := scale B 92341
    let j := B^52341
    let m := B^45011
    0<slope ∧ 0≤x ∧ 4*x≤η*next ∧
    2*slope*((r*C:Nat):Rat)≤1 ∧ (j:Rat)≤slope*x ∧
    4*slope^2*(((r*C:Nat):Rat)*((d:Rat)*((r:Rat)*load))) ≤ (m:Rat) := by
  let slope := scale B (-40000)
  let x := scale B 92341
  have nat0 (v:Nat) : (0:Rat)≤v := Rat.natCast_nonneg
  have n0 : 0≤next := Rat.le_trans (nn B hB 97343) nextCap
  have s0 : 0<slope := pos B hB _
  have x0 : 0≤x := nn B hB _
  have a := Rat.mul_le_mul_of_nonneg_right infl n0
  have b := Rat.mul_le_mul_of_nonneg_left nextCap (nn B hB (-5000))
  have margin := mult_bound B hB 2 92341 (constant_le B hB 4 2 (by decide)) (Rat.le_refl (a:=x)) x0
  rw [mul B hB] at b
  have dx := Rat.le_trans margin (Rat.le_trans b a)
  have maxj := mult_bound B hB 1 25001 rk cc (nat0 C)
  rw [←Rat.natCast_mul] at maxj
  have jScale := mult_bound B hB 1 (-40000) (constant_le B hB 2 1 (by decide))
      (Rat.le_refl (a:=slope)) (Rat.le_of_lt s0)
  have jump := mult_bound B hB _ _ jScale maxj (nat0 _)
  have lim := lift_bound B hB jump 0 (by decide)
  have exactJ : (↑(B^52341):Rat)=slope*x := by
    change _=scale B (-40000)*scale B 92341
    rw [mul B hB,show (-40000:Int)+92341=52341 by decide]
    exact Rat.natCast_pow B 52341
  have sSq : slope^2=scale B (-80000) := by
    change (scale B (-40000))^2=_
    rw [Rat.pow_succ,Rat.pow_one,mul B hB]
    rfl
  have row := Rat.mul_le_mul_of_nonneg_left weight.2 (nat0 r)
  rw [Rat.mul_one] at row
  have vrow := mult_bound B hB 100004 1 dd (Rat.le_trans row rk) (Rat.mul_nonneg (nat0 _) weight.1)
  have inc := mult_bound B hB _ _ maxj vrow
    (Rat.mul_nonneg (nat0 d) (Rat.mul_nonneg (nat0 r) weight.1))
  have scale4 := mult_bound B hB 2 (-80000) (constant_le B hB 4 2 (by decide))
    (Rat.le_refl (a:=scale B (-80000))) (nn _ hB _)
  have var := mult_bound B hB _ _ scale4 inc
    (Rat.mul_nonneg (nat0 _) (Rat.mul_nonneg (nat0 d) (Rat.mul_nonneg (nat0 r) weight.1)))
  have byBudget := lift_bound B hB var 45011 (by decide)
  rw [←sSq] at byBudget
  have mEq : scale B 45011=((B^45011:Nat):Rat) := by rw [Rat.natCast_pow]; rfl
  rw [mEq] at byBudget
  have jle : (↑(B^52341):Rat)≤slope*x := by rw [exactJ]; exact Rat.le_refl
  exact ⟨s0,x0,dx,lim,jle,byBudget⟩

end NibbleScale

end NoFourCircle


namespace NoFourCircle
namespace NibbleScale
open NibbleSchedule

private theorem one_power (n : Nat) : (1:Rat)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ,ih,Rat.one_mul]

private theorem one_add_low (a : Rat) (h : 0≤a) : 1≤1+a := by grind only
private theorem one_add_cap (a : Rat) (h : a≤1) : 1+a≤2 := by grind only
private theorem below_one (a b : Rat) (h : a≤b) (hb : b≤1/2) : a<1 := by grind only
private theorem cubic_step (b : Rat) : 2*b^3*b=2*b^4 := by grind only

private theorem round_charge (a b : Rat) (h : b*2≤1) (h1 : b*2*b≤1*b) (h2 : b*2*b^2≤1*b^2)
    (h3 : b*a*b^2≤1*b^2) : 2*(2*b^3)≤1 ∧ 2*(a*(2*b^3))≤1 := by grind only
private theorem q_nonnegative (x u : Rat) (l : 1-u≤x) (h : 2*u≤1) : 0≤x := by grind only
private theorem q_half (a Q : Rat) (h : 2*a≤1) (q : 1-a≤Q) : 1≤2*Q := by grind only

/-- All deterministic round bounds from a single set of graph-independent
inputs. In particular, the common survival factor pays once per slot
and remains at least one half at the full growing rank. -/
theorem schedule_envelope {I : Type} (slots : List I) (θ : I→Rat) (B R t : Nat) (D : Rat)
    (hB : 2≤B) (ht : t≤numberOfRounds B) (logB : 2^R≤B) (rank : slots.length≤B)
    (dlo : scale B 98000≤D) (dhi : D≤scale B 100002)
    (theta : ∀ i, scale B (-1)≤θ i ∧ θ i≤1)
    (small : ((slots.filter (fun i => decide (2*θ i≤1))).map θ).sum≤(80*R:Nat))
    (large : (slots.filter (fun i => !decide (2*θ i≤1))).length≤336) :
    let b := 1/(B:Rat)
    let h := b^4
    let η := b^5000
    let p := probability slots θ h η D t
    let d := capacity slots θ h η D t
    let qq := q slots θ h η D t
    let u := 2*b^3
    (scale B (-100006)≤p ∧ p≤scale B (-97348)) ∧ (0≤p ∧ p<1) ∧
    (∀ i, scale B 97343≤d i ∧ d i≤scale B 100004) ∧
    (∀ i, 1-u≤qq i ∧ qq i≤1) ∧
    (1≤2*slotProduct slots qq ∧ slotProduct slots qq≤1) ∧ (0≤u ∧ 2*u≤1) := by
  let b : Rat := 1/(B:Rat)
  let h := b^4
  let η := b^5000
  let p := probability slots θ h η D t
  let d := capacity slots θ h η D t
  let qq := q slots θ h η D t
  let u := 2*b^3
  obtain ⟨bpos,half,elapsed,slow⟩ := integer_round_parameters B hB
  change 0<b at bpos
  change b≤1/2 at half
  change (numberOfRounds B:Rat)*h=1-2*b at elapsed
  change 2*((numberOfRounds B:Rat)*η)≤b at slow
  have bp : 0≤b := Rat.le_of_lt bpos
  have bb : 0≤b ∧ b≤1 := ⟨bp,by clear slow; grind only⟩
  have h0 : 0≤h := Rat.pow_nonneg bp
  have η0 : 0≤η := Rat.pow_nonneg bp
  have tm : (numberOfRounds B:Rat)*h≤1-2*b := by rw [elapsed]; exact Rat.le_refl
  have th (i : I) : 0≤θ i ∧ θ i≤1 := ⟨Rat.le_trans (nn B hB _) (theta i).1,(theta i).2⟩
  have zB (i) := z_range (θ i) b h η (numberOfRounds B) t ht bb (th i) h0 η0 tm slow
  have lowZ (i) : 0<z (θ i) h η t :=
    Rat.not_le.mp (fun bad => (Rat.not_le.mpr bpos) (Rat.le_trans (zB i).1 bad))
  have eBound := elapsed_bound b h η _ _ ht bb h0 η0 tm slow
  have Ppos : 0<P slots θ h η t := product_positive slots _ (fun i _ => lowZ i)
  have Pl := product_scale slots θ B R t η h hB logB eBound.2 (fun i _ => th i) small large (Rat.le_of_lt Ppos)
  have Pu : P slots θ h η t ≤ 1 := by
    have z := NibbleSchedule.product_monotone slots (fun i => z (θ i) h η t) (fun _ => 1)
      (fun i _ => ⟨Rat.le_of_lt (lowZ i),(zB i).2⟩)
    rwa [NibbleSchedule.constant_slots,one_power] at z
  have g0 : 1≤1+η := one_add_low _ η0
  have ga := NibbleTail.power_mono (1+η) g0 (Nat.zero_le t)
  rw [Rat.pow_zero] at ga
  have ge : (1+η)^t≤2 := Rat.le_trans eBound.1 (one_add_cap _ bb.2)
  have zz (i) : scale B (-1)≤z (θ i) h η t := by rw [←reciprocal]; exact (zB i).1
  have pack (i) := round_parameter_scales slots θ B t η D i hB dlo dhi (theta i) ⟨zz i,(zB i).2⟩ ⟨Pl,Pu⟩ ⟨ga,ge⟩
  have pDen : p*(D*P slots θ h η t)=h := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos
    (Rat.not_le.mp (fun bad => (Rat.not_le.mpr (pos B hB 98000)) (Rat.le_trans dlo bad))) Ppos))
  have den0 := low_mul B hB 98000 (-656) dlo Pl
  have D0 := Rat.le_trans (nn B hB _) dlo
  have den1 := mult_bound B hB 100002 0 dhi Pu (Rat.le_of_lt Ppos)
  have dDpos : 0<D := Rat.not_le.mp (fun bad => (Rat.not_le.mpr (pos B hB 98000)) (Rat.le_trans dlo bad))
  have pp : 0≤p := fraction_nn _ _ h0 (Rat.mul_pos dDpos Ppos)
  have heq : h=scale B (-4) := by change (1/(B:Rat))^4=_; rw [reciprocal]; exact pow_scale B hB (-1) 4
  have hFloor : scale B (-4)≤h := by rw [heq]; exact Rat.le_refl
  have hCeil : h≤scale B (-4) := by rw [heq]; exact Rat.le_refl
  have pl := low_div B hB (-4) 100002 pDen hFloor den1 pp
  have pu := up_div B hB (-4) 97344 pDen hCeil den0 pp
  have pB := lift_bound B hB pu (-1) (by decide)
  rw [←reciprocal] at pB
  change p≤b at pB
  have pp1 : p<1 := below_one p b pB half
  have fee : 2*h/b=u := by
    have he : u*b=2*h := cubic_step b
    have undo := congrArg (fun y:Rat => y/b) he
    change u*b/b=2*h/b at undo
    rw [Rat.mul_div_cancel (Rat.ne_of_gt bpos)] at undo
    exact undo.symm
  have qb (i) : 1-u≤qq i ∧ qq i≤1 := by
    have z := q_bounds slots θ h η D b t i (Rat.ne_of_gt (Rat.mul_pos dDpos Ppos))
      bpos (zB i).1 h0 η0 (th i) ge
    rwa [fee] at z
  have inverse : b*(B:Rat)=1 := Rat.div_mul_cancel (by
    have Br : (2:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr hB
    exact Rat.ne_of_gt (pos_from_two _ Br))
  have r := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr rank) bp
  rw [inverse] at r
  have twiceB := Rat.mul_le_mul_of_nonneg_right half (show (0:Rat)≤2 by decide)
  rw [Rat.div_mul_cancel (by decide : (2:Rat)≠0)] at twiceB
  have bs := Rat.mul_le_mul_of_nonneg_right twiceB bp
  have bs2 := Rat.mul_le_mul_of_nonneg_right twiceB (Rat.pow_nonneg (n:=2) bp)
  have charge := Rat.mul_le_mul_of_nonneg_right r (Rat.pow_nonneg (n:=2) bp)
  have u0 : 0≤u := Rat.mul_nonneg (by decide) (Rat.pow_nonneg bp)
  have ub := round_charge (slots.length:Rat) b twiceB bs bs2 charge
  have qr := product_bounds slots qq u u0 (fun i _ => ⟨q_nonnegative _ u (qb i).1 ub.1,(qb i).2,(qb i).1⟩)
  exact ⟨⟨pl,pu⟩,⟨pp,pp1⟩,fun i => (pack i).2,qb,⟨q_half _ _ ub.2 qr.1,qr.2⟩,u0,ub.1⟩

end NibbleScale

end NoFourCircle


namespace NoFourCircle
namespace NibbleScale

set_option exponentiation.threshold 310000

private theorem nmono (B : Nat) (hB : 2≤B) (a b : Nat) (h : a≤b) : B^a≤B^b :=
  Nat.pow_le_pow_right (by omega) h

private theorem nat_const (B : Nat) (hB : 2≤B) (c a : Nat) (h : c≤2^a) : c≤B^a :=
  Nat.le_trans h (Nat.pow_le_pow_left hB _)

private theorem integer_budget (B s : Nat) (hB : 2≤B) (hs : s≤B^10001) :
    B*300003 + (1+B*100006)*s + B*51010 + B^45011 ≤ B^52341 := by
  have c1 : 300003≤B^19 := nat_const B hB _ _ (by decide)
  have c2 : 100006≤B^17 := nat_const B hB _ _ (by decide)
  have c3 : 51010≤B^16 := nat_const B hB _ _ (by decide)
  have lin (a k : Nat) (c : a≤B^k) : B*a≤B^(k+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (B^k)]
    exact Nat.mul_le_mul_left _ c
  have z1 := Nat.le_trans (lin _ _ c1) (nmono B hB 20 45011 (by decide))
  have z3 := Nat.le_trans (lin _ _ c3) (nmono B hB 17 45011 (by decide))
  have add : 1+B*100006≤B^19 := by
    have l : B*100006≤B^18 := lin _ _ c2
    have low : 1≤B^18 := Nat.one_le_pow _ _ (by omega)
    have two := Nat.mul_le_mul_left (B^18) hB
    rw [Nat.pow_succ]
    omega
  have slot := Nat.mul_le_mul add hs
  rw [←Nat.pow_add] at slot
  have z2 := Nat.le_trans slot (nmono B hB 10020 45011 (by decide))
  have four : 4≤B^2 := nat_const B hB _ _ (by decide)
  have total := Nat.mul_le_mul_left (B^45011) four
  rw [←Nat.pow_add] at total
  have major := Nat.le_trans total (nmono B hB 45013 52341 (by decide))
  omega

private theorem integral_power_le_two (B d : Nat) : B^d≤2^(B*d) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _

/-- Even after multiplying the unconditional stop bound by the full
reciprocal of an assignment baseline and by B^51010, the resulting
dyadic exponent still fits within the actual deviation exponent. -/
theorem abort_mass_budget (B V s : Nat) (hB : 2≤B) (vertices : V≤B^300003) (targets : s≤B^10001) :
    V*(2*B^100006)^s*B^51010*2^(B^45011) ≤ 2^(B^52341) := by
  have one : 2*B^100006 ≤ 2^(1+B*100006) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (integral_power_le_two _ _)
  have many := Nat.pow_le_pow_left one s
  rw [←Nat.pow_mul] at many
  have a := Nat.mul_le_mul (Nat.le_trans vertices (integral_power_le_two _ _)) many
  have b := Nat.mul_le_mul a (integral_power_le_two B 51010)
  have c := Nat.mul_le_mul_right (2^(B^45011)) b
  rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at c
  exact Nat.le_trans c (Nat.pow_le_pow_right (by decide) (integer_budget B s hB targets))

private theorem powers_multiply (x y : Rat) (s : Nat) : (x*y)^s=x^s*y^s := by
  induction s with
  | zero => simp
  | succ s ih => rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ]; grind only

private theorem power_base_lo (x : Rat) (h : 1≤x) (s : Nat) : 1≤x^s := by
  have z := NibbleTail.power_mono x h (Nat.zero_le s)
  simpa only [Rat.pow_zero] using z

/-- The independent one-round baseline for any prescribed accepting
subset is large enough even if all s targets are due in the same round. -/
theorem assignment_mass_floor (B s u v : Nat) (hu : u≤s) (hv : v≤s) (p Q : Rat)
    (pr : 0≤p ∧ p≤1) (qr : 0≤Q ∧ Q≤1) (pLo : 1≤((B^100006:Nat):Rat)*p)
    (qLo : 1≤2*Q) :
    1≤(((2*B^100006)^s:Nat):Rat)*(p^u*Q^v) := by
  let D : Rat := ((B^100006:Nat):Rat)
  have d0 : 0≤D := Rat.natCast_nonneg
  have total : 1≤(2*D)*(p*Q) := by
    have a := Rat.mul_le_mul_of_nonneg_right pLo (Rat.mul_nonneg (by decide : (0:Rat)≤2) qr.1)
    change 1*(2*Q)≤(D*p)*(2*Q) at a
    grind only
  have h := power_base_lo _ total s
  rw [powers_multiply,powers_multiply p Q] at h
  have l := Nibble.powerDown p pr.1 pr.2 u s hu
  have z := Nibble.powerDown Q qr.1 qr.2 v s hv
  have pt := Rat.mul_le_mul_of_nonneg_right l (Rat.pow_nonneg (n:=s) qr.1)
  have qt := Rat.mul_le_mul_of_nonneg_left z (Rat.pow_nonneg (n:=u) pr.1)
  have st := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans pt qt)
    (Rat.pow_nonneg (n:=s) (Rat.mul_nonneg (by decide : (0:Rat)≤2) d0))
  have cast : (((2*B^100006)^s:Nat):Rat)=(2*D)^s := by
    rw [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_ofNat]
  rw [cast]
  exact Rat.le_trans h st

end NibbleScale

end NoFourCircle


namespace NoFourCircle
namespace NibbleScale

set_option exponentiation.threshold 310000

private theorem fraction_loss (A M F V Z L ε assigned bad : Rat)
    (a0 : 0<A) (z0 : 0<Z) (l0 : 0<L)
    (upper : A*bad≤V*M) (allocation : V*Z*L*M≤A)
    (base : 1≤Z*assigned) (inverse : ε*L=1) (hF : F=Z*L) :
    bad≤ε*assigned := by
  have f0 : 0≤F := hF ▸ Rat.le_of_lt (Rat.mul_pos z0 l0)
  have wt := Rat.mul_le_mul_of_nonneg_right upper f0
  have reorder : (A*bad)*F=A*((bad*L)*Z) := by rw [hF]; grind only
  have reorder2 : (V*M)*F=V*Z*L*M := by rw [hF]; grind only
  rw [reorder,reorder2] at wt
  have cash : (bad*L)*Z≤1 := by
    apply Rat.le_of_mul_le_mul_left _ a0
    rw [Rat.mul_one]
    exact Rat.le_trans wt allocation
  have card : bad*L≤assigned := by
    apply Rat.le_of_mul_le_mul_right _ z0
    rw [Rat.mul_comm assigned]
    exact Rat.le_trans cash base
  apply Rat.le_of_mul_le_mul_right _ l0
  have eq : (ε*assigned)*L=assigned := by
    calc _=(ε*L)*assigned := by grind only
         _ = _ := by rw [inverse,Rat.one_mul]
  rwa [eq]

/-- Conditional loss when the prescribed assignment is imposed on the
same round as the degree check. It suffices that the assignment's
unconditional probability is at least its independent baseline. -/
theorem stop_relative_loss (B V s : Nat) (hB : 2≤B) (verts : V≤B^300003) (targets : s≤B^10001)
    (assigned bad : Rat)
    (upper : (2:Rat)^(B^52341)*bad ≤ (V:Rat)*(2:Rat)^(B^45011))
    (floor : 1≤(((2*B^100006)^s : Nat):Rat)*assigned) :
    bad≤scale B (-51010)*assigned := by
  let Z : Nat := (2*B^100006)^s
  let L : Nat := B^51010
  have LB : (0:Rat)<(B:Rat) := by
    have h : (2:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr hB
    exact NibbleSchedule.pos_from_two _ h
  have zNat : 0<Z := Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  have zPos : (0:Rat)<(Z:Rat) := Rat.natCast_lt_natCast.mpr zNat
  have lPos : (0:Rat)<(L:Rat) := Rat.natCast_lt_natCast.mpr (Nat.pow_pos (a:=B) (by omega))
  have alloc := Rat.natCast_le_natCast.mpr (abort_mass_budget B V s hB verts targets)
  change ((V*Z*L*2^(B^45011):Nat):Rat)≤((2^(B^52341):Nat):Rat) at alloc
  simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at alloc
  have inv : scale B (-51010)*(L:Rat)=1 := by
    change scale B (-51010)*((B^51010:Nat):Rat)=1
    rw [Rat.natCast_pow]
    change scale B (-51010)*scale B 51010=1
    rw [mul B hB]
    exact Rat.zpow_zero _
  exact fraction_loss _ _ ((Z:Rat)*(L:Rat)) _ _ _ _ _ _ (Rat.pow_pos (by decide)) zPos lPos upper alloc floor inv rfl

end NibbleScale

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess

def maxLiveDegree (G : FiniteTypedHypergraph) (s : State G) :=
  ((List.finRange G.vertexCount).map (liveDegree G s)).foldr max 0

private theorem max_mem (xs : List Nat) {d : Nat} (hd : d∈xs) : d≤xs.foldr max 0 := by
  induction xs with
  | nil => simp at hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with rfl|mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

theorem le_max_degree (G : FiniteTypedHypergraph) (s : State G) (v : G.Vertex) :
    liveDegree G s v≤maxLiveDegree G s :=
  max_mem _ (List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩)

private theorem max_budget (xs : List Nat) (p u : Rat) (u0 : 0≤u)
    (budget : ∀ v∈xs, p*(v:Rat)≤u) : p*((xs.foldr max 0:Nat):Rat)≤u := by
  induction xs with
  | nil => simpa only [List.foldr_nil,Rat.natCast_ofNat,Rat.mul_zero] using u0
  | cons x xs ih =>
    change p*(↑(max x (xs.foldr max 0)):Rat)≤u
    cases Nat.le_total x (xs.foldr max 0) with
    | inl lo => rw [Nat.max_eq_right lo]; exact ih (fun n hn => budget n (List.mem_cons_of_mem _ hn))
    | inr hi => rw [Nat.max_eq_left hi]; exact budget _ (by simp)

private theorem tail_from_marginal (p c q u : Rat) (d : Nat) (hp : 0≤p ∧ p<1)
    (head0 : 0≤c) (qm : c*(1-p)^d=q) (lo : 1-u≤q) : 1-c≤u := by
  have h := Nibble.powerDown (1-p) (by grind only) (by grind only) 0 d (Nat.zero_le _)
  rw [Rat.pow_zero] at h
  have hh := Rat.mul_le_mul_of_nonneg_left h head0
  rw [qm,Rat.mul_one] at hh
  grind only

/-- In the growing-rank parameter range a single common bound u controls
all remaining tails and p times the largest actual live degree. The load
in the graph variance estimate is therefore at most one. -/
theorem scheduled_row_load (G : FiniteTypedHypergraph) (s : State G) (k : G.VertexType→Nat)
    (θ : G.VertexType→Rat) (h η D u : Rat) (t : Nat)
    (hp : 0≤NibbleSchedule.probability (NibbleSchedule.canonicalSlots G k) θ h η D t ∧
      NibbleSchedule.probability (NibbleSchedule.canonicalSlots G k) θ h η D t<1)
    (u0 : 0≤u) (usmall : 2*u≤1)
    (qlo : ∀ i, 1-u≤NibbleSchedule.q (NibbleSchedule.canonicalSlots G k) θ h η D t i)
    (cap : ∀ v, (liveDegree G s v:Rat)≤NibbleSchedule.capacity (NibbleSchedule.canonicalSlots G k) θ h η D t (G.vertexType v)) :
    let slots := NibbleSchedule.canonicalSlots G k
    let p := NibbleSchedule.probability slots θ h η D t
    let r := NibbleSchedule.scheduledRound G k θ h η D t ⟨hp.1,Rat.le_of_lt hp.2⟩
    p*(maxLiveDegree G s:Rat)+u≤1 ∧ 0≤p*(maxLiveDegree G s:Rat)+u ∧
      (∀ w, 1-r.head s w≤u) ∧ (∀ w, 0<Nibble.marginal (residual G s) p (r.head s) w) := by
  let slots := NibbleSchedule.canonicalSlots G k
  let p := NibbleSchedule.probability slots θ h η D t
  let d := NibbleSchedule.capacity slots θ h η D t
  let qq := NibbleSchedule.q slots θ h η D t
  let r := NibbleSchedule.scheduledRound G k θ h η D t ⟨hp.1,Rat.le_of_lt hp.2⟩
  have qpos (i) : 0<qq i := by have l := qlo i; change 1-u≤qq i at l; grind only
  have vbudget (v) : p*(liveDegree G s v : Rat)≤u := by
    have z := Rat.mul_le_mul_of_nonneg_left (cap v) hp.1
    change p*(liveDegree G s v : Rat)≤p*d (G.vertexType v) at z
    have q := qlo (G.vertexType v)
    change 1-u≤1-p*d (G.vertexType v) at q
    grind only
  have maxB := max_budget ((List.finRange G.vertexCount).map (liveDegree G s)) p u u0 (by
    intro z hz
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
    exact vbudget v)
  change p*(maxLiveDegree G s:Rat)≤u at maxB
  have exactH (v) : r.head s v*(1-p)^(liveDegree G s v)=qq (G.vertexType v) :=
    NibbleSchedule.exact_compensation p (d (G.vertexType v)) _ hp (Rat.le_of_lt (qpos _)) (cap v)
  have nonn := Rat.mul_nonneg hp.1 (Rat.natCast_nonneg (a:=maxLiveDegree G s))
  change 0≤p*(maxLiveDegree G s:Rat) at nonn
  refine ⟨by grind only,by grind only,fun w => tail_from_marginal p _ _ u _ hp (r.headValid s w).1 (exactH w) (qlo _),?_⟩
  intro w
  change 0<r.head s w*(1-p)^((residual G s).degree w)
  rw [residual_degree,exactH]
  exact qpos _

end NibbleProcess

end NoFourCircle


namespace NoFourCircle
namespace NibbleScale
open NibbleSchedule NibbleProcess

/-- A common positive slot count can be read off any edge's type
multiplicities without comparing slot products at chosen test values. -/
theorem length_of_fixed (G : FiniteTypedHypergraph) (k : G.VertexType→Nat) (fixed : G.FixedSlots k) (e : G.Edge) :
    (G.verticesOf e).length=(canonicalSlots G k).length := by
  have h : ((G.verticesOf e).map G.vertexType).Perm (canonicalSlots G k) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [canonicalSlots,count_canonical,(NibbleTail.fin_range_nodup G.typeCount).count]
    simp only [List.mem_finRange,if_true,Nat.one_mul]
    rw [List.count_eq_countP,List.countP_map,←fixed e i]
    apply List.countP_congr
    intros
    simp
  simpa using h.length_eq

private theorem slot_nonzero {I : Type} (slots : List I) (θ : I→Rat) (B t : Nat) (D : Rat)
    (hB : 2≤B) (ht : t≤numberOfRounds B) (dlo : scale B 98000≤D) (theta : ∀ i, scale B (-1)≤θ i ∧ θ i≤1) :
    let b := 1/(B:Rat)
    (D*P slots θ (b^4) (b^5000) t≠0) ∧ (∀ i, z (θ i) (b^4) (b^5000) t≠0) := by
  let b : Rat := 1/(B:Rat)
  obtain ⟨bp,_,tm,small⟩ := integer_round_parameters B hB
  have b0 := Rat.le_of_lt bp
  have b1 : b≤1 := by rw [show b=scale B (-1) from reciprocal _]; exact mono B hB (-1) 0 (by decide)
  have tau : (numberOfRounds B : Rat)*b^4≤1-2*b := by rw [show (numberOfRounds B:Rat)*b^4=1-2*b from tm]; exact Rat.le_refl
  have zpos (i) : 0<z (θ i) (b^4) (b^5000) t := by
    have lb := (z_range (θ i) b _ _ _ t ht ⟨b0,b1⟩ ⟨Rat.le_trans (nn B hB _) (theta i).1,(theta i).2⟩
      (Rat.pow_nonneg b0) (Rat.pow_nonneg b0) tau small).1
    exact Rat.not_le.mp (fun bad => (Rat.not_le.mpr bp) (Rat.le_trans lb bad))
  have dpos := Rat.not_le.mp (fun bad => (Rat.not_le.mpr (pos B hB _)) (Rat.le_trans dlo bad))
  exact ⟨Rat.ne_of_gt (Rat.mul_pos dpos (product_positive slots _ (fun i _ => zpos i))),
    fun i => Rat.ne_of_gt (zpos i)⟩

/-- The hypotheses on the graph and degree scale for the constructive
power-of-two window. Slots are derived from k. In particular no
probability, degree margin, tail bound or compensation law is an input. -/
structure Input (G : FiniteTypedHypergraph) (k : G.VertexType→Nat)
    (θ : G.VertexType→Rat) (D : Rat) (B R C : Nat) : Prop where
  base : 2≤B
  logScale : 2^R≤B
  rankPos : 0<(canonicalSlots G k).length
  rankCap : (canonicalSlots G k).length≤B
  fixed : G.FixedSlots k
  codegree : G.CodegreeCap C
  codeScale : (C:Rat)≤scale B 25001
  lowerD : scale B 98000≤D
  upperD : D≤scale B 100002
  typeRange : ∀ i, scale B (-1)≤θ i ∧ θ i≤1
  weakMass : (((canonicalSlots G k).filter (fun i => decide (2*θ i≤1))).map θ).sum≤(80*R:Nat)
  strongCount : ((canonicalSlots G k).filter (fun i => !decide (2*θ i≤1))).length≤336

/-- The unique round kernel at time t in a dyadic parameter window. -/
def windowRound {G : FiniteTypedHypergraph} {k : G.VertexType→Nat} {θ : G.VertexType→Rat} {D : Rat}
    {B R C : Nat} (input : Input G k θ D B R C) (t : Nat) (ht : t<numberOfRounds B) : Round G :=
  let b := 1/(B:Rat)
  let bound := schedule_envelope (canonicalSlots G k) θ B R t D input.base (Nat.le_of_lt ht)
    input.logScale input.rankCap input.lowerD input.upperD input.typeRange input.weakMass input.strongCount
  scheduledRound G k θ (b^4) (b^5000) D t ⟨bound.2.1.1,Rat.le_of_lt bound.2.1.2⟩

private theorem qpositive' (u q : Rat) (small : 2*u≤1) (qlo : 1-u≤q) : 0<q := by grind only
private theorem Qnonnegative' (Q : Rat) (lo : 1≤2*Q) : 0≤Q := by grind only

/-- The globally tested degree failure bound for the actual adaptive
round, entirely from the graph hypotheses and the current degree test.
Neither a concentration hypothesis nor a conditional-marginal hypothesis
appears in the statement. -/
theorem actual_stop_quantified {G : FiniteTypedHypergraph} {k : G.VertexType→Nat} {θ : G.VertexType→Rat} {D : Rat}
    {B R C : Nat} (inp : Input G k θ D B R C) (t : Nat) (ht : t<numberOfRounds B)
    (state : State G) (nd : state.live.Nodup)
    (cap : ∀ v, (liveDegree G state v:Rat)≤capacity (canonicalSlots G k) θ ((1/(B:Rat))^4) ((1/(B:Rat))^5000) D t (G.vertexType v)) :
    let r := windowRound inp t ht
    (2:Rat)^(B^52341)*(drawChoices state r).expect (fun b => indicator (!(degreeCheck (step state b) r.nextCap))) ≤
      (G.vertexCount:Rat)*(2:Rat)^(B^45011) := by
  let b := 1/(B:Rat)
  let h := b^4
  let η := b^5000
  let slots := canonicalSlots G k
  let Q := slotProduct slots (q slots θ h η D t)
  let qq := q slots θ h η D t
  let p := probability slots θ h η D t
  let u := 2*b^3
  let r := windowRound inp t ht
  let H := residual G state
  have env (m) (hm : m≤numberOfRounds B) := schedule_envelope slots θ B R m D inp.base hm inp.logScale
    inp.rankCap inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
  obtain ⟨pBounds,hp,typeB,hq,qB,uB⟩ := env t (Nat.le_of_lt ht)
  change 0≤p ∧ p<1 at hp
  have typeNext := (env (t+1) ht).2.2.1
  have nz := slot_nonzero slots θ B t D inp.base (Nat.le_of_lt ht) inp.lowerD inp.typeRange
  have nz' := slot_nonzero slots θ B (t+1) D inp.base ht inp.lowerD inp.typeRange
  have load := scheduled_row_load G state k θ h η D u t hp uB.1 uB.2 (fun i => (hq i).1) cap
  let maxD := maxLiveDegree G state
  change p*(maxD:Rat)+u≤1 ∧ 0≤p*(maxD:Rat)+u ∧ (∀ w, 1-r.head state w≤u) ∧
    (∀ w, 0<Nibble.marginal H p (r.head state) w) at load
  have qr : ∀ i, 0<qq i := fun i => qpositive' u _ uB.2 (hq i).1
  have rankRat : (slots.length : Rat)≤scale B 1 := by
    unfold scale; rw [Rat.zpow_one]; exact Rat.natCast_le_natCast.mpr inp.rankCap
  have marginFee := (overlap_budgets B slots.length C 0 0 inp.base p ⟨hp.1,pBounds.2⟩
    rankRat inp.codeScale (nn B inp.base _) (nn B inp.base _)).1
  have ηeq : η=scale B (-5000) := by change (1/(B:Rat))^5000=_; rw [reciprocal]; exact pow_scale B inp.base (-1) 5000
  have ηlo : scale B (-5000)≤η := by rw [ηeq]; exact Rat.le_refl
  have ηrange : 0≤η ∧ η≤1 := by rw [ηeq]; exact ⟨nn B inp.base _,mono B inp.base (-5000) 0 (by decide)⟩
  have common (e : H.Edge) : Nibble.product ((H.verticesOf e).map (Nibble.marginal H p (r.head state)))=Q := by
    have orig := round_common_marginals G k inp.fixed θ h η D t hp state cap (fun i => Rat.le_of_lt (qr i)) (state.live.get e)
    change Nibble.product ((G.verticesOf (state.live.get e)).map (fun w => r.head state w*(1-p)^(liveDegree G state w)))=Q at orig
    rw [←orig]
    change Nibble.product ((G.verticesOf (state.live.get e)).map (Nibble.marginal H p (r.head state)))=_
    congr 1
    apply List.map_congr_left
    intro w _
    change r.head state w*(1-p)^(H.degree w)=_
    rw [show H.degree w=liveDegree G state w from residual_degree G state w]
  apply actual_stop_bound
  intro v
  let i := G.vertexType v
  let next := capacity slots θ h η D (t+1) i
  have nlo := (typeNext i).1
  have fee := freedman_budgets B slots.length C (liveDegree G state v) inp.base rankRat
    inp.codeScale (Rat.le_trans (cap v) (typeB i).2) (p*(maxD:Rat)+u) η next ⟨load.2.1,load.1⟩ ηlo nlo
  obtain ⟨sl,xpos,xmax,jump,tgt,var⟩ := fee
  have capRec := capacity_recurrence slots θ h η D t i nz.1 (fun i _ => nz.2 i) (nz.2 i) (nz'.2 i)
  have qm : Nibble.marginal H p (r.head state) v=qq i := by
    change r.head state v*(1-p)^(H.degree v)=_
    rw [show H.degree v=liveDegree G state v from residual_degree G state v]
    exact exact_compensation p _ _ hp (Rat.le_of_lt (qr i)) (cap v)
  have dv : (H.degree v:Rat)≤capacity slots θ h η D t i := by rw [show H.degree v=liveDegree G state v from residual_degree G state v]; exact cap v
  have gap := capacity_separates_conditional_mean H v p hp (r.head state) (r.headValid state) slots.length C
    (fun e => length_of_fixed G k inp.fixed (state.live.get e)) (residual_codegrees G state nd C inp.codegree)
    Q (qq i) _ next η (scale B 92341) common qm (qr i) (Qnonnegative' _ qB.1) dv
    (Rat.le_trans (nn B inp.base _) nlo) ηrange.1 ηrange.2 (ηeq ▸ marginFee) xpos xmax (by
      change next*qq i=capacity slots θ h η D t i*Q*(1+η)
      rw [show next*qq i=capacity slots θ h η D t i*(1+η)*Q from capRec, Rat.mul_assoc, Rat.mul_comm (1+η) Q, ←Rat.mul_assoc])
  exact actual_degree_tail G state nd r v slots.length C maxD inp.rankPos (fun e => Nat.le_of_eq (length_of_fixed G k inp.fixed e))
    inp.codegree (le_max_degree G state) u uB.1 load.2.2.1 _ _ _ _ xpos sl (load.2.2.2 v) gap jump tgt var

end NibbleScale

end NoFourCircle


namespace NoFourCircle
namespace FourDirectionLaw

inductive SpecialDirection where
  | row | column | rising | falling
  deriving DecidableEq

def SpecialDirection.lineKey (d : SpecialDirection) (p : GridPoint) : Int :=
  match d with
  | .row => p.y
  | .column => p.x
  | .rising => p.x-p.y
  | .falling => p.x+p.y

def specialLine (B : List GridPoint) (d : SpecialDirection)
    (K : SpecialDirection → GridPoint → GridPoint → Rat) (p : GridPoint) : Stencil GridPoint :=
  ((B.filter (fun u => decide (u ≠ p ∧ d.lineKey u = d.lineKey p))).map (fun u => (u, K d p u-1)))

def rootLines (B : List GridPoint) (K : SpecialDirection → GridPoint → GridPoint → Rat)
    (p : GridPoint) : List (Stencil GridPoint) :=
  [.row,.column,.rising,.falling].map (fun d => specialLine B d K p)

def conditionalKernel {Ω : Type} (xs : List Ω) (w : Ω → Rat) (chosen : Ω → List GridPoint)
    (I J : List GridPoint) : Rat := jointMass xs w chosen (J++I) / jointMass xs w chosen I

private theorem eval_scale {α : Type} (ls : List (Stencil α)) (f : List α → Rat) (c : Rat)
    (J : List α) : evaluate (fun a => c*f a) J ls = c*evaluate f J ls := by
  have h := eval_superpose f (fun _ => 0) c J ls
  simpa only [Rat.add_zero,evaluate_zero] using h

private theorem eval_append {α : Type} (ls : List (Stencil α)) (f : List α → Rat) (I J : List α) :
    evaluate (fun A => f (A++I)) J ls = evaluate f (J++I) ls := by
  induction ls generalizing J with
  | nil => rfl
  | cons line ls ih =>
    simp only [evaluate,ih,List.cons_append]

/-- Exact expectation conditional on all marks in I. Every root contributes
all four directions in the manuscript. Roots can share a site or a supporting
line, and the supplied law may correlate the four directions arbitrarily.
A bound for this expression still requires the two-layer pattern estimates. -/
theorem four_direction_conditional {Ω : Type} (xs : List Ω) (w : Ω → Rat)
    (chosen : Ω → List GridPoint) (B I roots : List GridPoint)
    (K : SpecialDirection → GridPoint → GridPoint → Rat)
    (_hI : 0 < jointMass xs w chosen I) :
    let lines := roots.flatMap (rootLines B K)
    (sumBy xs (fun o => w o*(present (chosen o) I*productWeight (chosen o) lines))) /
      jointMass xs w chosen I =
      evaluate (conditionalKernel xs w chosen I) [] lines := by
  dsimp only
  rw [weighted_joint_expansion]
  unfold conditionalKernel
  simp only [Rat.div_def]
  have h := eval_scale (roots.flatMap (rootLines B K))
    (fun J => jointMass xs w chosen (J++I)) (jointMass xs w chosen I)⁻¹ []
  rw [eval_append] at h
  simpa only [List.nil_append,Rat.mul_comm] using h.symm

end FourDirectionLaw

end NoFourCircle


namespace NoFourCircle
namespace RootTestVariance

/-- Exact finite expectation on a conditional probability space after the
prescribed old sites have been frozen. Each outcome is an old-site list. -/
def sumF {α : Type} (xs : List α) (f : α → Rat) : Rat := (xs.map f).sum

private theorem sumEq {α : Type} (xs : List α) (f g : α→Rat) (h : ∀x∈xs,f x=g x) :
    sumF xs f=sumF xs g := congrArg List.sum (List.map_congr_left h)

private theorem sumAdd {α : Type} (xs : List α) (f g : α→Rat) :
    sumF xs (fun x => f x+g x)=sumF xs f+sumF xs g := by
  induction xs with
  | nil => change 0 = (0:Rat)+0; grind only
  | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons] at *; grind only

private theorem sumScale {α : Type} (xs : List α) (c : Rat) (f : α→Rat) :
    sumF xs (fun x => c*f x)=c*sumF xs f := by
  induction xs with
  | nil => simp [sumF]
  | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons] at *; grind only

private theorem sumLe {α : Type} (xs : List α) (f g : α→Rat) (h : ∀x∈xs,f x≤g x) :
    sumF xs f ≤ sumF xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [sumF,List.map_cons,List.sum_cons] at *; grind only

private theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α→β→Rat) :
    sumF xs (fun x => sumF ys (f x))=sumF ys (fun y => sumF xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have zero (ls : List β) : sumF ls (fun _=>(0:Rat))=0 := by
      induction ls with
      | nil => rfl
      | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons,Rat.zero_add] at *; exact ih
    exact (zero ys).symm
  | cons x xs ih =>
    change sumF ys (f x)+sumF xs (fun x => sumF ys (f x)) =
      sumF ys (fun y => f x y+sumF xs (fun x => f x y))
    rw [sumAdd,ih]

structure FiniteLaw (α : Type) where
  outcomes : List (List α)
  mass : List α → Rat
  nonnegative : ∀ o∈outcomes, 0≤mass o
  normalized : sumF outcomes mass=1

def mean {α : Type} (law : FiniteLaw α) (f : List α→Rat) : Rat :=
  sumF law.outcomes (fun o => law.mass o*f o)

private theorem meanScale {α : Type} (law : FiniteLaw α) (c : Rat) (f : List α→Rat) :
    mean law (fun o => c*f o)=c*mean law f := by
  unfold mean
  rw [←sumScale]
  apply sumEq
  intro x _
  grind only

private theorem weightedExchange {α β : Type} (law : FiniteLaw α) (xs : List β)
    (f : List α→β→Rat) : mean law (fun o => sumF xs (f o)) = sumF xs (fun x => mean law (fun o => f o x)) := by
  unfold mean
  rw [←exchange]
  apply sumEq
  intro x _
  exact (sumScale _ _ _).symm

structure Monomial (α : Type) where
  support : List α
  coeff : Rat

def occurs {α : Type} [DecidableEq α] (B o : List α) : Rat :=
  if B.all (fun x => decide (x∈o)) then 1 else 0

/-- The two lists represent distinct sites separately. Even for arbitrary
input lists, reinserting a site of B from C is unnecessary for inclusion. -/
def joinSupports {α : Type} [DecidableEq α] (B C : List α) : List α :=
  B ++ C.filter (fun x => decide (x∉B))

private theorem join_occurs {α : Type} [DecidableEq α] (B C o : List α) :
    occurs (joinSupports B C) o = occurs B o * occurs C o := by
  have sel (xs : List α) : xs.all (fun x => decide (x∈o))=true ↔ ∀x∈xs,x∈o := by simp
  have h : (∀ x∈joinSupports B C,x∈o) ↔ (∀x∈B,x∈o) ∧ ∀x∈C,x∈o := by
    constructor
    · intro H; constructor
      · exact fun x hx=>H x (List.mem_append_left _ hx)
      · intro x hx
        by_cases b : x∈B
        · exact H x (List.mem_append_left _ b)
        · exact H x (List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true b⟩))
    · rintro ⟨hb,hc⟩ x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact hb x hx
      · exact hc x (List.mem_filter.mp hx).1
  unfold occurs
  simp only [sel,h]
  split <;> split <;> split <;> grind only

def inclusion {α : Type} [DecidableEq α] (law : FiniteLaw α) (B : List α) : Rat :=
  mean law (occurs B)

private theorem inclusion_nonneg {α : Type} [DecidableEq α] (law : FiniteLaw α) (B : List α) :
    0≤inclusion law B := by
  have h := sumLe law.outcomes (fun o => (0:Rat)*law.mass o) (fun o => law.mass o*occurs B o) (by
    intro o ho
    have w := law.nonnegative o ho
    change 0*law.mass o ≤ law.mass o * occurs B o
    unfold occurs
    split <;> grind only)
  rw [sumScale,Rat.zero_mul] at h
  exact h

def absRat (x : Rat) : Rat := if 0≤x then x else -x

/-- Unnormalised reference inclusion mass. -/
def reference {α : Type} (mu : Rat) (B : List α) : Rat := mu^B.length

private theorem rat_pow_add (s : Rat) (u v : Nat) : s^(u+v)=s^u*s^v := by
  induction v with
  | zero => simp
  | succ v ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

private theorem pow_le_one {s : Rat} (h : 0≤s ∧ s≤1) (n : Nat) : s^n≤1 := by
  induction n with
  | zero => simp; exact Rat.le_refl
  | succ m ih =>
    rw [Rat.pow_succ]
    have i := Rat.mul_le_mul_of_nonneg_right ih h.1
    grind only

def disjoint {α : Type} [DecidableEq α] (B C : List α) : Bool :=
  C.all (fun x => decide (x∉B))

private theorem reference_join_le {α : Type} [DecidableEq α] {mu : Rat} (hm : 0≤mu ∧ mu≤1) (B C : List α) :
    reference mu B * reference mu C ≤ reference mu (joinSupports B C) := by
  have hL : (joinSupports B C).length ≤ B.length+C.length := by
    simp only [joinSupports,List.length_append]
    have f := (List.filter_sublist (p := fun x => decide (x∉B)) (l := C)).length_le
    omega
  let delta := B.length+C.length-(joinSupports B C).length
  have he : B.length+C.length=(joinSupports B C).length+delta := by dsimp [delta]; omega
  unfold reference
  rw [←rat_pow_add,he,rat_pow_add]
  have h := Rat.mul_le_mul_of_nonneg_left (pow_le_one hm delta) (Rat.pow_nonneg (n := (joinSupports B C).length) hm.1)
  simpa using h

private theorem reference_join_disjoint {α : Type} [DecidableEq α] (mu : Rat) (B C : List α) (h : disjoint B C=true) :
    reference mu (joinSupports B C) = reference mu B*reference mu C := by
  have f : C.filter (fun x=>decide (x∉B))=C := List.filter_eq_self.mpr (List.all_eq_true.mp h)
  simp only [joinSupports,reference,f,List.length_append,rat_pow_add]

def Envelope (eps base actual : Rat) : Prop := (1-eps)*base ≤ actual ∧ actual ≤ (1+eps)*base

/-- Exact centered covariance for two square-free monomials in the old-site indicators. -/
theorem centered_pair {α : Type} [DecidableEq α] (law : FiniteLaw α) (B C : List α) (p q : Rat) :
    mean law (fun o => (occurs B o-p)*(occurs C o-q)) =
      inclusion law (joinSupports B C) - q*inclusion law B - p*inclusion law C+p*q := by
  have eqn : mean law (fun o => (occurs B o-p)*(occurs C o-q)) =
      sumF law.outcomes (fun o => law.mass o*occurs (joinSupports B C) o +
        (-q)*(law.mass o*occurs B o)+(-p)*(law.mass o*occurs C o)+(p*q)*law.mass o) := by
    apply sumEq
    intro o _
    rw [join_occurs]
    grind only
  rw [eqn,sumAdd,sumAdd,sumAdd,sumScale,sumScale,sumScale,law.normalized]
  unfold inclusion mean
  grind only

/-- Exactly the three classes in the conditional variance proof: two
disjoint compatible supports, disjoint conflicting supports, and a repeated
site. The last class pays one factor of mu per distinct site in the union. -/
def envelopeCost {α : Type} [DecidableEq α] (compat : List α→Bool) (mu eps : Rat) (B C : List α) : Rat :=
  if disjoint B C then
    (if compat (joinSupports B C) then 3*eps else 1+2*eps)*reference mu B*reference mu C
  else (4+3*eps)*reference mu (joinSupports B C)

theorem covariance_envelope {α : Type} [DecidableEq α] (law : FiniteLaw α)
    (compat : List α→Bool) (B C : List α) {mu eps : Rat} (hm : 0≤mu ∧ mu≤1) (he : 0≤eps)
    (hB : Envelope eps (reference mu B) (inclusion law B))
    (hC : Envelope eps (reference mu C) (inclusion law C))
    (hJ : if compat (joinSupports B C) then
        Envelope eps (reference mu (joinSupports B C)) (inclusion law (joinSupports B C))
      else inclusion law (joinSupports B C)=0) :
    let cov := mean law (fun o => (occurs B o-reference mu B)*(occurs C o-reference mu C))
    let budget := envelopeCost compat mu eps B C
    (-budget ≤ cov ∧ cov ≤ budget) := by
  dsimp only
  rw [centered_pair]
  let p := reference mu B
  let q := reference mu C
  let r := reference mu (joinSupports B C)
  have hp : 0≤p := Rat.pow_nonneg hm.1
  have hq : 0≤q := Rat.pow_nonneg hm.1
  have hr : 0≤r := Rat.pow_nonneg hm.1
  have pql := Rat.mul_le_mul_of_nonneg_left hB.1 hq
  have pqu := Rat.mul_le_mul_of_nonneg_left hB.2 hq
  have qpl := Rat.mul_le_mul_of_nonneg_left hC.1 hp
  have qpu := Rat.mul_le_mul_of_nonneg_left hC.2 hp
  have pos := inclusion_nonneg law (joinSupports B C)
  have hsmall := reference_join_le hm B C
  change p*q≤r at hsmall
  by_cases hdis : disjoint B C=true
  · have h := reference_join_disjoint mu B C hdis
    unfold envelopeCost
    rw [if_pos hdis]
    cases hco : compat (joinSupports B C) with
    | true =>
      simp only [hco,if_true] at hJ ⊢
      rw [h] at hJ
      obtain ⟨j1,j2⟩ := hJ
      dsimp [p,q] at *; grind only
    | false =>
      simp only [hco,Bool.false_eq_true,if_false] at hJ ⊢
      have pqpos := Rat.mul_nonneg hp hq
      have ep := Rat.mul_nonneg he pqpos
      dsimp [p,q] at *; grind only
  · unfold envelopeCost
    rw [if_neg hdis]
    have ju : inclusion law (joinSupports B C)≤(1+eps)*r := by
      cases hc : compat (joinSupports B C) with
      | true => simp only [hc,if_true] at hJ; exact hJ.2
      | false =>
        simp only [hc,Bool.false_eq_true,if_false] at hJ
        rw [hJ]
        exact Rat.mul_nonneg (by grind only) hr
    have ep := Rat.mul_le_mul_of_nonneg_left hsmall he
    have eqn := Rat.mul_nonneg hp hq
    have eq2 := Rat.mul_nonneg he hr
    dsimp [p,q,r] at *; grind only

def discrepancy {α : Type} [DecidableEq α] (terms : List (Monomial α)) (mu : Rat) (o : List α) : Rat :=
  sumF terms (fun term => term.coeff*(occurs term.support o-reference mu term.support))

private theorem product_sum {α β : Type} (xs : List α) (ys : List β) (f : α→Rat) (g : β→Rat) :
    sumF xs f * sumF ys g = sumF xs (fun x => sumF ys (fun y => f x*g y)) := by
  rw [sumEq xs (fun x => sumF ys (fun y => f x*g y)) (fun x=> f x*sumF ys g) (fun x _ => sumScale _ _ _)]
  calc
    _ = (sumF ys g)*sumF xs f := Rat.mul_comm _ _
    _ = sumF xs (fun x => sumF ys g * f x) := (sumScale _ _ _).symm
    _ = _ := sumEq _ _ _ (fun x _ => Rat.mul_comm _ _)

private theorem scale_bracket (c x M : Rat) (h : -M≤x ∧ x≤M) : c*x ≤ absRat c*M := by
  unfold absRat
  split
  · next hc => exact Rat.mul_le_mul_of_nonneg_left h.2 hc
  · next hc =>
    have t := Rat.mul_le_mul_of_nonneg_left h.1 (show 0≤-c by grind only)
    grind only

/-- The finite conditional second-moment bound, before substituting the
rooted geometric coefficient counts. Coefficients are signed. -/
theorem rooted_test_second_moment {α : Type} [DecidableEq α] (law : FiniteLaw α)
    (terms : List (Monomial α)) (compat : List α→Bool) {mu eps : Rat}
    (hm : 0≤mu ∧ mu≤1) (he : 0≤eps)
    (marginal : ∀ t∈terms, Envelope eps (reference mu t.support) (inclusion law t.support))
    (joint : ∀ t∈terms, ∀ u∈terms, if compat (joinSupports t.support u.support) then
        Envelope eps (reference mu (joinSupports t.support u.support)) (inclusion law (joinSupports t.support u.support))
      else inclusion law (joinSupports t.support u.support)=0) :
    mean law (fun o => (discrepancy terms mu o)^2) ≤
      sumF terms (fun t => sumF terms (fun u =>
        absRat (t.coeff*u.coeff)*envelopeCost compat mu eps t.support u.support)) := by
  let Z := fun (o : List α) (t : Monomial α) => occurs t.support o-reference mu t.support
  have reg (o : List α) : (discrepancy terms mu o)^2 =
      sumF terms (fun t => sumF terms (fun u => (t.coeff*u.coeff)*(Z o t*Z o u))) := by
    unfold discrepancy
    have exp := product_sum terms terms (fun t => t.coeff*Z o t) (fun t => t.coeff*Z o t)
    calc
      _ = sumF terms (fun t => t.coeff*Z o t)*sumF terms (fun t => t.coeff*Z o t) := by dsimp [Z]; grind
      _ = _ := exp
      _ = _ := by
        apply sumEq; intro t _; apply sumEq; intro u _; grind only
  have eqn : mean law (fun o => (discrepancy terms mu o)^2) =
    sumF terms (fun t => sumF terms (fun u =>
      (t.coeff*u.coeff)*mean law (fun o => Z o t*Z o u))) := by
    have e := congrArg (mean law) (funext reg)
    rw [e,weightedExchange]
    apply sumEq; intro t _
    rw [weightedExchange]
    apply sumEq; intro u _
    exact meanScale _ _ _
  rw [eqn]
  apply sumLe; intro t ht
  apply sumLe; intro u hu
  apply scale_bracket
  exact covariance_envelope law compat _ _ hm he (marginal t ht) (marginal u hu) (joint t ht u hu)


private theorem abs_pos (x : Rat) : 0≤absRat x := by unfold absRat; split <;> grind only

private theorem abs_mul (a b : Rat) : absRat (a*b)=absRat a*absRat b := by
  by_cases ha : 0≤a <;> by_cases hb : 0≤b
  · have m := Rat.mul_nonneg ha hb
    simp only [absRat,ha,hb,m,if_true]
  · have m := Rat.mul_nonneg ha (show 0≤-b by grind only)
    unfold absRat; split <;> grind only
  · have m := Rat.mul_nonneg (show 0≤-a by grind only) hb
    unfold absRat; split <;> grind only
  · have m := Rat.mul_nonneg (show 0≤-a by grind only) (show 0≤-b by grind only)
    unfold absRat; split <;> grind only

private theorem sumConst {α : Type} (xs : List α) (c : Rat) : sumF xs (fun _=>c)=(xs.length:Rat)*c := by
  induction xs with
  | nil => simp [sumF,Rat.zero_mul]
  | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at *; grind only

private theorem sumNonnegative {α : Type} (xs : List α) (f : α→Rat) (h : ∀ x∈xs,0≤f x) :
    0≤sumF xs f := by
  have k := sumLe xs (fun _ => 0) f h
  rw [sumConst,Rat.mul_zero] at k; exact k

private theorem sum_append {α : Type} (xs ys : List α) (f : α→Rat) :
    sumF (xs++ys) f = sumF xs f + sumF ys f := by
  induction xs with
  | nil => simp [sumF,Rat.zero_add]
  | cons a xs ih => simp only [sumF,List.cons_append,List.map_cons,List.sum_cons] at *; grind only

private theorem sum_member_le {α : Type} (xs : List α) (f : α→Rat)
    (hf : ∀x∈xs,0≤f x) {b : α} (hb : b∈xs) : f b≤sumF xs f := by
  induction xs with
  | nil => simp at hb
  | cons a xs ih =>
    have a0 := hf a (by simp)
    have z := sumNonnegative xs f (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    change _ ≤ f a+sumF xs f
    rcases List.mem_cons.mp hb with e|ht
    · rw [e]; grind only
    · have k := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) ht
      grind only

private theorem sumWitness {α β : Type} (terms : List α) (keys : List β)
    (f : α→Rat) (g : α→β→Rat) (nn : ∀t∈terms,∀j∈keys,0≤g t j)
    (cover : ∀t∈terms, f t≤0 ∨ ∃j∈keys, f t≤g t j) :
    sumF terms f ≤ sumF keys (fun j=>sumF terms (fun t=>g t j)) := by
  rw [← exchange]
  apply sumLe; intro t ht
  rcases cover t ht with h|⟨j,hj,le⟩
  · exact Rat.le_trans h (sumNonnegative _ _ (nn t ht))
  · exact Rat.le_trans le (sum_member_le _ _ (nn t ht) hj)

def contains {α : Type} [DecidableEq α] (J B : List α) : Bool :=
  J.all (fun x => decide (x∈B))

/-- Absolute coefficient mass in a homogeneous component, optionally with
a fixed subset J already prescribed. -/
def rawMass {α : Type} [DecidableEq α] (terms : List (Monomial α)) (v : Nat) (J : List α) : Rat :=
  sumF terms (fun t => if t.support.length=v ∧ contains J t.support then absRat t.coeff else 0)

/-- Powers count only the sites left free after assigning J. -/
def rootedMass {α : Type} [DecidableEq α] (terms : List (Monomial α)) (mu : Rat) (J : List α) : Rat :=
  sumF terms (fun t => if contains J t.support then absRat t.coeff*mu^(t.support.length-J.length) else 0)

private theorem prod_pow (a b : Rat) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ]; grind only

/-- The n^(v-|J|) conditional coefficient bound in (3.3) gives a
degree-independent bound A on each nonempty homogeneous rooted slice. -/
theorem normalized_rooted_mass {α : Type} [DecidableEq α] (terms : List (Monomial α))
    {mu n A : Rat} {d : Nat} (J : List α) (hm : 0≤mu) (hn : 0≤n) (hscaled : n*mu≤1)
    (hA : 0≤A) (deg : ∀t∈terms,t.support.length≤d)
    (raw : ∀v≤d, rawMass terms v J≤A*n^(v-J.length)) :
    rootedMass terms mu J ≤ ((d+1:Nat):Rat)*A := by
  let w := fun (t : Monomial α) => if contains J t.support then absRat t.coeff*mu^(t.support.length-J.length) else 0
  let cell := fun (t : Monomial α) (v : Nat) =>
    (mu^(v-J.length))*(if t.support.length=v ∧ contains J t.support then absRat t.coeff else 0)
  have cpos (t : Monomial α) (v : Nat) : 0≤cell t v := by
    dsimp only [cell]; split
    · exact Rat.mul_nonneg (Rat.pow_nonneg hm) (abs_pos _)
    · rw [Rat.mul_zero]; exact Rat.le_refl
  have cover : sumF terms w ≤ sumF (List.range (d+1)) (fun v=>sumF terms (fun t=>cell t v)) := by
    apply sumWitness
    · exact fun t _ v _=>cpos t v
    · intro t ht
      right
      refine ⟨t.support.length,List.mem_range.mpr (by have := deg t ht; omega),?_⟩
      unfold w cell
      cases contains J t.support <;> simp <;> grind only
  have ap (v : Nat) (hv : v∈List.range (d+1)) : sumF terms (fun t=>cell t v) ≤ A := by
    have rr := raw v (by have := List.mem_range.mp hv; omega)
    change _ ≤ A
    unfold cell
    rw [sumScale]
    change mu^_*rawMass terms v J ≤ A
    let k := v-J.length
    have raw2 := Rat.mul_le_mul_of_nonneg_left rr (Rat.pow_nonneg (n:=k) hm)
    have p := pow_le_one ⟨Rat.mul_nonneg hn hm,hscaled⟩ k
    rw [prod_pow] at p
    have b := Rat.mul_le_mul_of_nonneg_left p hA
    change mu^k*rawMass terms v J ≤ A
    grind only
  have fine := sumLe (List.range (d+1)) _ (fun _=>A) ap
  rw [sumConst,List.length_range] at fine
  exact Rat.le_trans cover fine

private def subtotal {α : Type} [DecidableEq α] (terms : List (Monomial α)) (compat : List α→Bool)
    (mu : Rat) (B : List α) (over : Bool) : Rat :=
  sumF terms (fun t =>
    if over then
      if disjoint B t.support then 0 else absRat t.coeff * mu^((t.support.filter (fun x=>decide (x∉B))).length)
    else if disjoint B t.support && !compat (joinSupports B t.support) then absRat t.coeff*reference mu t.support else 0)

private theorem mass_nil {α : Type} [DecidableEq α] (terms : List (Monomial α)) (mu : Rat) :
    rootedMass terms mu []=sumF terms (fun t=>absRat t.coeff*reference mu t.support) := by
  simp only [rootedMass,contains,List.all_nil,if_true,List.length_nil,Nat.sub_zero,reference]

/-- Weighted sum of class-specific pair budgets. Input B supplies the
global rooted mass, C the conflicting mass per first monomial, and D
the overlapping mass after the intersection has been assigned. -/
theorem second_moment_by_classes {α : Type} [DecidableEq α] (law : FiniteLaw α)
    (terms : List (Monomial α)) (compat : List α→Bool) {mu eps B C D : Rat}
    (hm : 0≤mu ∧ mu≤1) (he : 0≤eps) (b0 : 0≤B) (c0 : 0≤C) (d0 : 0≤D)
    (marginal : ∀t∈terms,Envelope eps (reference mu t.support) (inclusion law t.support))
    (joint : ∀ t∈terms, ∀ u∈terms, if compat (joinSupports t.support u.support) then
        Envelope eps (reference mu (joinSupports t.support u.support)) (inclusion law (joinSupports t.support u.support))
      else inclusion law (joinSupports t.support u.support)=0)
    (total : rootedMass terms mu []≤B)
    (bad : ∀t∈terms,subtotal terms compat mu t.support false≤C)
    (overlap : ∀t∈terms,subtotal terms compat mu t.support true≤D) :
    mean law (fun o=>(discrepancy terms mu o)^2) ≤ (3*eps*B+(1+2*eps)*C+(4+3*eps)*D)*B := by
  let v := fun (t : Monomial α) => absRat t.coeff*reference mu t.support
  have vpos (t : Monomial α) : 0≤v t := Rat.mul_nonneg (abs_pos _) (Rat.pow_nonneg hm.1)
  have total' : sumF terms v≤B := by rw [mass_nil] at total; exact total
  have coeff (t : Monomial α) (ht : t∈terms) :
      sumF terms (fun u=>absRat (t.coeff*u.coeff)*envelopeCost compat mu eps t.support u.support) ≤
        (3*eps*B+(1+2*eps)*C+(4+3*eps)*D)*v t := by
    let conflict := fun (u : Monomial α) =>
      if disjoint t.support u.support && !compat (joinSupports t.support u.support) then v u else 0
    let repeated := fun (u : Monomial α) => if disjoint t.support u.support then 0 else
      absRat u.coeff * mu^((u.support.filter (fun x=>decide (x∉t.support))).length)
    have bound := sumLe terms (fun u => absRat (t.coeff*u.coeff)*envelopeCost compat mu eps t.support u.support)
      (fun u => (v t)*(3*eps*v u + (1+2*eps)*conflict u+(4+3*eps)*repeated u)) (by
        intro u _
        dsimp only
        rw [abs_mul]
        have h1 := vpos t
        have h2 := vpos u
        have h3 := Rat.mul_nonneg (Rat.mul_nonneg h1 h2) he
        have join : reference mu (joinSupports t.support u.support) =
            reference mu t.support*mu^((u.support.filter (fun x=>decide (x∉t.support))).length) := by
          simp only [reference,joinSupports,List.length_append,rat_pow_add]
        unfold envelopeCost conflict repeated
        cases e : disjoint t.support u.support <;> cases co : compat (joinSupports t.support u.support) <;>
          simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,Bool.and_true,
            Bool.and_false,if_true,if_false,join] <;> dsimp only [v] at * <;> grind only)
    rw [sumScale,sumAdd,sumAdd,sumScale,sumScale,sumScale] at bound
    have hc : sumF terms conflict≤C := bad t ht
    have hd : sumF terms repeated≤D := overlap t ht
    have t₁ := Rat.mul_le_mul_of_nonneg_left total' (show 0≤3*eps by grind only)
    have t₂ := Rat.mul_le_mul_of_nonneg_left hc (show 0≤1+2*eps by grind only)
    have t₃ := Rat.mul_le_mul_of_nonneg_left hd (show 0≤4+3*eps by grind only)
    have t₄ := Rat.mul_le_mul_of_nonneg_left (show 3*eps*sumF terms v+(1+2*eps)*sumF terms conflict+
      (4+3*eps)*sumF terms repeated≤3*eps*B+(1+2*eps)*C+(4+3*eps)*D by grind only) (vpos t)
    grind only
  have h₁ := rooted_test_second_moment law terms compat hm he marginal joint
  have h₂ := sumLe terms _ _ coeff
  rw [sumScale] at h₂
  have c₁ := Rat.mul_nonneg (show 0≤3*eps by grind only) b0
  have c₂ := Rat.mul_nonneg (show 0≤1+2*eps by grind only) c0
  have c₃ := Rat.mul_nonneg (show 0≤4+3*eps by grind only) d0
  have endB := Rat.mul_le_mul_of_nonneg_left total'
      (show 0≤3*eps*B+(1+2*eps)*C+(4+3*eps)*D by grind only)
  exact Rat.le_trans h₁ (Rat.le_trans h₂ endB)


private def subfamilies {α : Type} : List α→List (List α)
  | [] => [[]]
  | a::as => let bs := subfamilies as; bs ++ bs.map (List.cons a)

private theorem filter_in_subfamilies {α : Type} (B : List α) (p : α→Bool) :
    B.filter p∈subfamilies B := by
  induction B with
  | nil => simp [subfamilies]
  | cons a as ih =>
    cases hp : p a <;> simp [subfamilies,hp,ih]

private theorem subfamilies_sublist {α : Type} (B : List α) {J : List α} (h : J∈subfamilies B) : J.Sublist B := by
  induction B generalizing J with
  | nil => simp [subfamilies] at h; rw [h]; exact .slnil
  | cons a B ih =>
    rcases List.mem_append.mp h with old|new
    · exact .cons a (ih old)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp new
      exact .cons₂ a (ih hj)

private theorem subfamilies_size {α : Type} (B : List α) : (subfamilies B).length=2^B.length := by
  induction B with
  | nil => rfl
  | cons a B ih => simp [subfamilies,ih,Nat.pow_succ]; omega

private theorem card_le {α : Type} [DecidableEq α] (X Y : List α) (nd : X.Nodup)
    (sub : ∀x∈X,x∈Y) : X.length≤Y.length := by
  induction X generalizing Y with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp nd
    have ha := sub a (by simp)
    have hlen := List.length_erase_of_mem ha
    have hpos := List.length_pos_of_mem ha
    have bound := ih (Y.erase a) distinct (by
      intro x hx
      apply List.mem_erase_of_ne (a := x) (b := a) (by intro e; apply absent; simpa [e] using hx) |>.mpr
      exact sub x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons]; omega

private theorem intersection_length {α : Type} [DecidableEq α] (B C : List α) (hB : B.Nodup) (hC : C.Nodup) :
    (B.filter (fun x => decide (x∈C))).length = (C.filter (fun x => decide (x∈B))).length := by
  apply Nat.le_antisymm
  · apply card_le _ _ (hB.sublist List.filter_sublist)
    intro x h; simpa [and_comm] using h
  · apply card_le _ _ (hC.sublist List.filter_sublist)
    intro x h; simpa [and_comm] using h

private theorem complementary_length {α : Type} [DecidableEq α] (B C : List α) :
    (C.filter (fun x => decide (x∉B))).length+(C.filter (fun x=>decide (x∈B))).length=C.length := by
  induction C with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a∈B <;> simp [h,List.length_cons] at ih ⊢ <;> omega

private def rootedSummand {α : Type} [DecidableEq α] (mu : Rat) (t : Monomial α) (J : List α) : Rat :=
  if contains J t.support then absRat t.coeff*mu^(t.support.length-J.length) else 0

private theorem summand_nonneg {α : Type} [DecidableEq α] {mu : Rat} (hm : 0≤mu) (t : Monomial α) (J : List α) :
    0≤rootedSummand mu t J := by
  unfold rootedSummand; split
  · exact Rat.mul_nonneg (abs_pos _) (Rat.pow_nonneg hm)
  · exact Rat.le_refl

private theorem conflict_mass {α : Type} [DecidableEq α] (terms : List (Monomial α))
    (compat : List α→Bool) {mu A : Rat} (hm : 0≤mu) (B keys : List α)
    (loss : ∀t∈terms,disjoint B t.support=true → compat (joinSupports B t.support)=false →
      ∃x∈keys,x∈t.support)
    (bnd : ∀x∈keys,rootedMass terms mu [x]≤A) :
    subtotal terms compat mu B false≤(keys.length:Rat)*(mu*A) := by
  let f := fun t : Monomial α => if disjoint B t.support && !compat (joinSupports B t.support)
       then absRat t.coeff*reference mu t.support else 0
  let g := fun (t : Monomial α) (x : α) => mu*rootedSummand mu t [x]
  have cover : sumF terms f≤sumF keys (fun x=>sumF terms (fun t=>g t x)) := by
    apply sumWitness
    · exact fun t _ x _ => Rat.mul_nonneg hm (summand_nonneg hm _ _)
    · intro t ht
      cases e : disjoint B t.support <;> cases c : compat (joinSupports B t.support)
      all_goals first | (left; simp [f,e,c]; exact Rat.le_refl) | skip
      obtain ⟨x,hx,hxt⟩ := loss t ht e c
      right; refine ⟨x,hx,?_⟩
      have hc : contains [x] t.support=true := by simp [contains,hxt]
      have hl := List.length_pos_of_mem hxt
      have eLen : t.support.length=(t.support.length-1)+1 := by omega
      have id := Rat.pow_succ mu (t.support.length-1)
      rw [←eLen] at id
      simp only [f,g,rootedSummand,e,c,Bool.not_false,Bool.and_true,if_true,hc,List.length_cons,List.length_nil,
          Nat.zero_add,reference]
      rw [id]
      grind only
  have kb : ∀x∈keys, sumF terms (fun t => g t x)≤mu*A := by
    intro x hx
    unfold g; rw [sumScale]
    exact Rat.mul_le_mul_of_nonneg_left (bnd x hx) hm
  have endB := sumLe keys _ _ kb
  rw [sumConst] at endB
  exact Rat.le_trans cover endB

private theorem repeated_mass {α : Type} [DecidableEq α] (terms : List (Monomial α))
    (compat : List α→Bool) {mu A : Rat} (hm : 0≤mu) (hA : 0≤A) (B : List α)
    (hB : B.Nodup) (nd : ∀t∈terms,t.support.Nodup)
    (bnd : ∀J, J.Sublist B → J≠[] → rootedMass terms mu J≤A) :
    subtotal terms compat mu B true ≤ ((2^B.length:Nat):Rat)*A := by
  let keys := (subfamilies B).filter (fun J=>decide (J≠[]))
  let f := fun t : Monomial α => if disjoint B t.support then 0 else
    absRat t.coeff*mu^((t.support.filter (fun x=>decide (x∉B))).length)
  have cover : sumF terms f≤sumF keys (fun J=>sumF terms (fun t=>rootedSummand mu t J)) := by
    apply sumWitness
    · exact fun t _ J _ => summand_nonneg hm t J
    · intro t ht
      cases e : disjoint B t.support with
      | true => left; simp [f,e]; exact Rat.le_refl
      | false =>
        let J := B.filter (fun x=>decide (x∈t.support))
        have hn : J≠[] := by
          intro jnil
          have yes : disjoint B t.support = true := by
            apply List.all_eq_true.mpr
            intro x hxt
            apply decide_eq_true
            intro hB
            have hJ : x∈J := List.mem_filter.mpr ⟨hB,decide_eq_true hxt⟩
            rw [jnil] at hJ; exact List.not_mem_nil hJ
          rw [e] at yes; contradiction
        have hj : J∈keys := List.mem_filter.mpr ⟨filter_in_subfamilies _ _,decide_eq_true hn⟩
        have hc : contains J t.support=true := by
          apply List.all_eq_true.mpr; intro x hx; exact (List.mem_filter.mp hx).2
        have il := intersection_length B t.support hB (nd t ht)
        have cl := complementary_length B t.support
        have ie : t.support.length-J.length=(t.support.filter (fun x=>decide (x∉B))).length := by
          dsimp only [J]; omega
        right; refine ⟨J,hj,?_⟩
        simp only [f,e,Bool.false_eq_true,if_false,rootedSummand,hc,if_true,ie]; exact Rat.le_refl
  have kb : ∀J∈keys, sumF terms (fun t=>rootedSummand mu t J)≤A := by
    intro J hJ
    have facts := List.mem_filter.mp hJ
    exact bnd J (subfamilies_sublist B facts.1) (of_decide_eq_true facts.2)
  have endB := sumLe keys _ _ kb
  rw [sumConst] at endB
  have size := (List.filter_sublist (p := fun J : List α => decide (J≠[])) (l := subfamilies B)).length_le
  rw [subfamilies_size] at size
  have mul := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size) hA
  exact Rat.le_trans cover (Rat.le_trans endB mul)

/-- Explicit degree-five version of the conditional variance argument in
Section 3. The raw coefficient hypotheses are (3.3) after conditioning.
The conflict-neighborhood lists have at most 5mn entries, as for m heavy
lines per site. The comparison with the root test's unconditioned center
and the geometric derivation of these coefficient bounds are separate. -/
theorem degree_five_variance {α : Type} [DecidableEq α] (law : FiniteLaw α) (terms : List (Monomial α))
    (compat : List α→Bool) (keys : List α→List α) {mu eps A n m : Rat}
    (hm : 0≤mu ∧ mu≤1) (he : 0≤eps) (hA : 0≤A) (hn : 0≤n) (hmcount : 0≤m) (small : n*mu≤1)
    (nd : ∀t∈terms,t.support.Nodup) (deg : ∀t∈terms,t.support.length≤5)
    (rawAll : ∀v≤5, rawMass terms v []≤(A*n)*n^v)
    (rawRoot : ∀J : List α, J.Nodup → J≠[] → ∀v≤5,rawMass terms v J≤A*n^(v-J.length))
    (conflictKeys : ∀t∈terms,( (keys t.support).length:Rat)≤5*m*n)
    (loss : ∀ t∈terms,∀u∈terms,disjoint t.support u.support=true →
      compat (joinSupports t.support u.support)=false → ∃x∈keys t.support,x∈u.support)
    (marginal : ∀t∈terms,Envelope eps (reference mu t.support) (inclusion law t.support))
    (joint : ∀t∈terms,∀u∈terms,if compat (joinSupports t.support u.support) then
      Envelope eps (reference mu (joinSupports t.support u.support)) (inclusion law (joinSupports t.support u.support))
      else inclusion law (joinSupports t.support u.support)=0) :
    mean law (fun o=>(discrepancy terms mu o)^2) ≤
      108*eps*A^2*n^2+180*(1+2*eps)*m*A^2*n+1152*(4+3*eps)*A^2*n := by
  have hAn := Rat.mul_nonneg hA hn
  have zero := normalized_rooted_mass terms [] hm.1 hn small hAn deg (by simpa only [List.length_nil,Nat.sub_zero] using rawAll)
  have total : rootedMass terms mu [] ≤ 6*A*n := by
    change _ ≤ (6:Rat)*(A*n) at zero; grind only
  have r (J : List α) (hJ : J.Nodup) (jnon : J≠[]) : rootedMass terms mu J ≤ 6*A := by
    exact normalized_rooted_mass terms J hm.1 hn small hA deg (rawRoot J hJ jnon)
  have six : 0≤6*A := by grind only
  have s : 0≤mu*(6*A) := Rat.mul_nonneg hm.1 six
  have mA := Rat.mul_nonneg hmcount hA
  have smallScaled := Rat.mul_le_mul_of_nonneg_right small (Rat.mul_nonneg (by grind only : (0:Rat)≤30) mA)
  have bad (t : Monomial α) (ht : t∈terms) : subtotal terms compat mu t.support false≤30*m*A := by
    have b := conflict_mass terms compat hm.1 t.support (keys t.support) (loss t ht)
      (fun x _=>r [x] (by simp) (by simp))
    have bound := Rat.mul_le_mul_of_nonneg_right (conflictKeys t ht) s
    grind only
  have over (t : Monomial α) (ht : t∈terms) : subtotal terms compat mu t.support true≤192*A := by
    have b := repeated_mass terms compat hm.1 six t.support (nd t ht) nd
      (fun J sub jne=>r J ((nd t ht).sublist sub) jne)
    have card := Nat.pow_le_pow_of_le (by decide : 1<2) (deg t ht)
    have br : ((2^t.support.length:Nat):Rat) ≤ 32 := Rat.natCast_le_natCast.mpr card
    have f := Rat.mul_le_mul_of_nonneg_right br six
    grind only
  have pos1 : 0≤6*A*n := Rat.mul_nonneg six hn
  have pos2 : 0≤30*m*A := by have k := Rat.mul_nonneg (by grind only : (0:Rat)≤30) mA; grind only
  have pos3 : 0≤192*A := by grind only
  have bound := second_moment_by_classes law terms compat hm he pos1 pos2 pos3 marginal joint total bad over
  grind only


private theorem sum_map {α β : Type} (xs : List α) (f : α→β) (g : β→Rat) :
    sumF (xs.map f) g = sumF xs (fun x=> g (f x)) := by
  simp only [sumF,List.map_map,Function.comp_def]

private theorem flatMap_fixed_length {α β : Type} (xs : List α) (f : α→List β) (m : Nat) (h : ∀x∈xs,(f x).length=m) :
    (xs.flatMap f).length=xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have k := h a (by simp)
    have it := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,k,it]
    omega

/-- Length-d slots independently hold an old site or leave the slot empty;
this covers every ordered subset of up to d named sites. -/
private def smallWords {α : Type} (J : List α) : Nat→List (List α)
  | 0 => [[]]
  | d+1 => let prior := smallWords J d; prior ++ J.flatMap (fun x=>prior.map (List.cons x))

private theorem smallWords_size {α : Type} (J : List α) (d : Nat) :
    (smallWords J d).length=(1+J.length)^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change ((smallWords J d) ++ _).length=_
    rw [List.length_append,flatMap_fixed_length J (fun x=>(smallWords J d).map (List.cons x)) (smallWords J d).length (fun x _=>List.length_map _),ih,Nat.pow_succ]
    grind only

private theorem smallWords_cover {α : Type} (J : List α) (d : Nat) (S : List α) (h : S.length≤d)
    (sub : ∀x∈S,x∈J) : S∈smallWords J d := by
  induction d generalizing S with
  | zero =>
    have e : S=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [e]; simp [smallWords]
  | succ d ih =>
    cases S with
    | nil => exact List.mem_append_left _ (ih [] (by simp) (by simp))
    | cons a S =>
      have k := ih S (by simp at h; omega) (fun x hx=>sub x (List.mem_cons_of_mem _ hx))
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨a,sub a (by simp),List.mem_map.mpr ⟨S,k,rfl⟩⟩

def held {α : Type} [DecidableEq α] (J S : List α) : List α := S.filter (fun x=>decide (x∈J))
def free {α : Type} [DecidableEq α] (J S : List α) : List α := S.filter (fun x=>decide (x∉J))

def freeze {α : Type} [DecidableEq α] (J : List α) (keep : List α→Bool) (t : Monomial α) : Monomial α :=
  ⟨free J t.support,if keep t.support then t.coeff else 0⟩

def rawBudget {α : Type} (n A : Rat) (v : Nat) (T : List α) : Rat :=
  (if T.isEmpty then A*n else A)*n^(v-T.length)

private theorem raw_budget_nonneg {α : Type} {n A : Rat} (hn : 0≤n) (ha : 0≤A) (v : Nat) (T : List α) :
    0≤rawBudget n A v T := by
  unfold rawBudget; split
  · exact Rat.mul_nonneg (Rat.mul_nonneg ha hn) (Rat.pow_nonneg hn)
  · exact Rat.mul_nonneg ha (Rat.pow_nonneg hn)

private theorem budget_add {α : Type} (T K : List α) {n A : Rat} (hn : 1≤n) (ha : 0≤A) (v : Nat) :
    rawBudget n A (v+K.length) (T++K) ≤ rawBudget n A v T := by
  have hA := Rat.mul_le_mul_of_nonneg_left hn ha
  have en : v+K.length-(T++K).length = v-T.length := by simp; omega
  unfold rawBudget
  rw [en]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.pow_nonneg (by grind only))
  cases T <;> cases K <;> simp <;> grind only

/-- Substitution of the prescribed sites J, deletion of incompatible
monomials and collection of equal free supports preserve both (3.3) bounds.
The inflation is at most (1+|J|)^d for degree at most d. Tags of coinciding
monomials are kept in the sum, so any subsequent cancellation only improves
the absolute budgets. -/
theorem freeze_raw_bound {α : Type} [DecidableEq α] (terms : List (Monomial α)) (J : List α)
    (keep : List α→Bool) (d : Nat) {n A : Rat} (hn : 1≤n) (ha : 0≤A)
    (nd : ∀t∈terms,t.support.Nodup) (deg : ∀t∈terms,t.support.length≤d)
    (raw : ∀T : List α,T.Nodup→∀v,rawMass terms v T≤rawBudget n A v T)
    (v : Nat) (T : List α) (hT : T.Nodup) :
    rawMass (terms.map (freeze J keep)) v T ≤ (((1+J.length)^d:Nat):Rat)*rawBudget n A v T := by
  let words := smallWords J d
  let f := fun t : Monomial α => if (freeze J keep t).support.length=v ∧ contains T (freeze J keep t).support then
    absRat (freeze J keep t).coeff else 0
  let g := fun (t : Monomial α) (K : List α) => if (T++K).Nodup then
    (if t.support.length=v+K.length ∧ contains (T++K) t.support then absRat t.coeff else 0) else 0
  have ns (t : Monomial α) (K : List α) : 0≤g t K := by
    dsimp only [g]; split <;> first | exact Rat.le_refl | (split <;> first | exact Rat.le_refl | exact abs_pos _)
  have cover : sumF terms f≤sumF words (fun K=>sumF terms (fun t=>g t K)) := by
    apply sumWitness
    · exact fun t _ K _=>ns t K
    · intro t ht
      by_cases h : (freeze J keep t).support.length=v ∧ contains T (freeze J keep t).support=true
      · let K := held J t.support
        have klen := (List.filter_sublist (p:=fun x=>decide (x∈J)) (l:=t.support)).length_le
        have kw : K∈words := smallWords_cover J d K (Nat.le_trans klen (deg t ht))
          (fun y hy=>of_decide_eq_true (List.mem_filter.mp hy).2)
        have hh : ∀x∈T,x∈free J t.support := List.all_eq_true.mp h.2 |> fun bb x hx => of_decide_eq_true (bb x hx)
        have hnd : (T++K).Nodup := by
          apply List.nodup_append.mpr
          refine ⟨hT,(nd t ht).sublist List.filter_sublist,?_⟩
          intro x hxt z hzk e
          have a := of_decide_eq_true (List.mem_filter.mp (hh _ hxt)).2
          have b := of_decide_eq_true (List.mem_filter.mp hzk).2
          exact a (e ▸ b)
        have inc : contains (T++K) t.support=true := by
          apply List.all_eq_true.mpr; intro x hx; apply decide_eq_true
          rcases List.mem_append.mp hx with p|p
          · exact (List.mem_filter.mp (hh x p)).1
          · exact (List.mem_filter.mp p).1
        have oldLen : t.support.length=v+K.length := by
          have z := complementary_length J t.support
          change (free J t.support).length+K.length=t.support.length at z
          have sz := h.1
          change (free J t.support).length=v at sz
          omega
        right
        refine ⟨K,kw,?_⟩
        simp only [f,h,if_true,g,hnd,inc,oldLen,and_self]
        change absRat (if keep t.support then t.coeff else 0)≤absRat t.coeff
        cases keep t.support
        · change 0≤_; exact abs_pos _
        · exact Rat.le_refl
      · left; rw [show f t=0 by simp only [f,if_neg h]]; exact Rat.le_refl
  have per (K : List α) (_ : K∈words) : sumF terms (fun t=>g t K) ≤ rawBudget n A v T := by
    by_cases ok : (T++K).Nodup
    · have rr := raw (T++K) ok (v+K.length)
      have sum : sumF terms (fun t=>g t K) = rawMass terms (v+K.length) (T++K) := by
        simp only [g,if_pos ok,rawMass]
      rw [sum]; exact Rat.le_trans rr (budget_add T K hn ha v)
    · have z : sumF terms (fun t=>g t K)=0 := by simp only [g,if_neg ok,sumConst,Rat.mul_zero]
      rw [z]; exact raw_budget_nonneg (by grind only) ha v T
  have b := sumLe words _ _ per
  rw [sumConst,show words.length = _ from smallWords_size J d] at b
  unfold rawMass
  rw [sum_map]
  exact Rat.le_trans cover b


def proxy {α : Type} (terms : List (Monomial α)) (mu : Rat) : Rat :=
  sumF terms (fun t=>t.coeff*reference mu t.support)

def evaluate {α : Type} [DecidableEq α] (terms : List (Monomial α)) (o : List α) : Rat :=
  sumF terms (fun t=>t.coeff*occurs t.support o)

theorem discrepancy_eq {α : Type} [DecidableEq α] (terms : List (Monomial α)) (mu : Rat) (o : List α) :
    discrepancy terms mu o=evaluate terms o-proxy terms mu := by
  have e := sumEq terms (fun t=>t.coeff*(occurs t.support o-reference mu t.support))
    (fun t=>t.coeff*occurs t.support o+(-1)*(t.coeff*reference mu t.support)) (fun _ _=>by grind only)
  rw [sumAdd,sumScale] at e
  unfold discrepancy evaluate proxy
  grind only

/-- On a history containing J, restricting to the surviving supports and
setting their fixed-site indicators to one preserves the polynomial. -/
theorem freeze_evaluation {α : Type} [DecidableEq α] (terms : List (Monomial α)) (J o : List α)
    (keep : List α→Bool) (prescribed : ∀x∈J,x∈o)
    (ruled_out : ∀t∈terms,keep t.support=false→occurs t.support o=0) :
    evaluate (terms.map (freeze J keep)) o = evaluate terms o := by
  unfold evaluate; rw [sum_map]
  apply sumEq; intro t ht
  have h : occurs (free J t.support) o=occurs t.support o := by
    have iff : (∀x∈free J t.support,x∈o) ↔ ∀x∈t.support,x∈o := by
      constructor
      · intro all x hx
        by_cases j : x∈J
        · exact prescribed x j
        · exact all x (List.mem_filter.mpr ⟨hx,decide_eq_true j⟩)
      · intro all x hx
        exact all x (List.mem_filter.mp hx).1
    unfold occurs
    simp only [List.all_eq_true,decide_eq_true_eq,iff]
  simp only [freeze,h]
  cases k : keep t.support with
  | false => rw [ruled_out t ht k]; grind only
  | true => rfl

private theorem abs_le_of_bracket {x z : Rat} (h : -z≤x ∧ x≤z) : absRat x≤z := by
  unfold absRat; split <;> grind only

private theorem abs_brackets (x : Rat) : -absRat x≤x ∧ x≤absRat x := by
  unfold absRat; split <;> grind only

private theorem sum_abs_bound {α : Type} (xs : List α) (f : α→Rat) : absRat (sumF xs f)≤sumF xs (fun x=>absRat (f x)) := by
  have a := sumLe xs f _ (fun x _=>(abs_brackets (f x)).2)
  have b := sumLe xs (fun x=>(-1)*absRat (f x)) f (fun x _=>by have := (abs_brackets (f x)).1; grind only)
  rw [sumScale] at b; exact abs_le_of_bracket ⟨by grind only,a⟩

private theorem abs_neg (x : Rat) (h : 0≤x) : absRat (0-x)=x := by
  unfold absRat; split <;> grind only

private theorem gatedDifference (p q : Rat) (b : Bool) (hp : 0≤p) (_hq : 0≤q) (hle : p≤q) :
    absRat ((if b then q else 0)-p)≤q := by
  apply abs_le_of_bracket
  cases b <;> grind only

/-- b−nx in the conditional test. The original global proxy and the proxy
after prescribing J differ only through terms containing a prescribed
site, or terms destroyed by a conflict with J. A disjoint excluded term
must meet the specified geometric conflict-neighborhood list. -/
theorem frozen_center_shift {α : Type} [DecidableEq α] (terms : List (Monomial α)) (J danger : List α)
    (keep : List α→Bool) (d : Nat) {mu A : Rat} (hm : 0≤mu ∧ mu≤1) (hA : 0≤A)
    (nd : ∀t∈terms,t.support.Nodup) (deg : ∀t∈terms,t.support.length≤d)
    (budget : ∀K : List α,K≠[]→K.Nodup→rootedMass terms mu K≤A)
    (dangerous : ∀t∈terms,held J t.support=[]→keep t.support=false→∃x∈danger,x∈t.support) :
    absRat (proxy (terms.map (freeze J keep)) mu-proxy terms mu) ≤
      ((((1+J.length)^d : Nat):Rat)+(danger.length:Rat)*mu)*A := by
  let words := (smallWords J d).filter (fun (K : List α) => decide (K≠[] ∧ K.Nodup))
  let g := fun (t : Monomial α) (K : List α) => rootedSummand mu t K
  let e := fun (t : Monomial α) (x : α) => mu*rootedSummand mu t [x]
  let delta := fun t : Monomial α => (freeze J keep t).coeff*reference mu (freeze J keep t).support-t.coeff*reference mu t.support
  have shift : proxy (terms.map (freeze J keep)) mu-proxy terms mu=sumF terms delta := by
    unfold proxy; rw [sum_map]
    have eqn := sumEq terms delta (fun t=>(freeze J keep t).coeff*reference mu (freeze J keep t).support+
       (-1)*(t.coeff*reference mu t.support)) (fun _ _=>by dsimp [delta]; grind only)
    rw [sumAdd,sumScale] at eqn; grind only
  have nodes (t : Monomial α) (ht : t∈terms) :
      absRat (delta t)≤sumF words (g t)+sumF danger (e t) := by
    let K := held J t.support
    let S := free J t.support
    have klen := (List.filter_sublist (p:=fun x=>decide (x∈J)) (l:=t.support)).length_le
    have sz : S.length+K.length=t.support.length := complementary_length J t.support
    have ed : t.support.length-K.length=S.length := by omega
    let p := mu^t.support.length
    let q := mu^S.length
    have pnon : 0≤p := Rat.pow_nonneg hm.1
    have qnon : 0≤q := Rat.pow_nonneg hm.1
    have pqe : p=q*mu^K.length := by dsimp [p,q]; rw [←sz,rat_pow_add]
    have leq : p≤q := by
      rw [pqe]
      have h := Rat.mul_le_mul_of_nonneg_left (pow_le_one hm K.length) qnon
      simpa using h
    have n1 : 0≤sumF words (g t) := sumNonnegative words _ (fun _ _=>summand_nonneg hm.1 _ _)
    have n2 : 0≤sumF danger (e t) := sumNonnegative danger _ (fun _ _=>Rat.mul_nonneg hm.1 (summand_nonneg hm.1 _ _))
    have delt : delta t=t.coeff*((if keep t.support then q else 0)-p) := by
      unfold delta freeze; dsimp only
      change (if keep t.support then t.coeff else 0)*q-t.coeff*p=_
      cases keep t.support <;> grind only
    rw [delt,abs_mul]
    by_cases kh : K=[]
    · have eq : q=p := by rw [pqe,kh]; simp
      cases ck : keep t.support with
      | true => rw [eq]; simp only [if_true]; have ax : absRat (p-p)=0 := by unfold absRat; split <;> grind only
                rw [ax]; grind only
      | false =>
        obtain ⟨x,hx,hxt⟩ := dangerous t ht kh ck
        have ins : contains [x] t.support=true := by simp [contains,hxt]
        have h := sum_member_le danger (e t) (fun y _=>Rat.mul_nonneg hm.1 (summand_nonneg hm.1 _ _)) hx
        change mu*rootedSummand mu t [x] ≤ _ at h
        unfold rootedSummand at h
        rw [if_pos ins] at h
        have pos := List.length_pos_of_mem hxt
        have pw := Rat.pow_succ mu (t.support.length-1)
        have hlen : t.support.length-1+1=t.support.length := by omega
        rw [hlen] at pw; change p=_ at pw
        change mu*(absRat t.coeff*mu^(t.support.length-1))≤_ at h
        have absP : absRat (0-p)=p := abs_neg p pnon
        simp only [Bool.false_eq_true,if_false,absP]; rw [pw]; grind only
    · have kw0 : K∈smallWords J d := smallWords_cover J d K (Nat.le_trans klen (deg t ht))
          (fun y hy=>of_decide_eq_true (List.mem_filter.mp hy).2)
      have kw : K∈words := List.mem_filter.mpr ⟨kw0,decide_eq_true ⟨kh,(nd t ht).sublist List.filter_sublist⟩⟩
      have inc : contains K t.support=true := by
        apply List.all_eq_true.mpr; intro x hx; exact decide_eq_true (List.mem_filter.mp hx).1
      have h := sum_member_le words (g t) (fun j _=>summand_nonneg hm.1 _ _) kw
      change (if contains K t.support then absRat t.coeff*mu^(t.support.length-K.length) else 0)≤_ at h
      rw [if_pos inc,ed] at h
      have x := gatedDifference p q (keep t.support) pnon qnon leq
      have y := Rat.mul_le_mul_of_nonneg_left x (abs_pos t.coeff)
      change absRat t.coeff*q ≤ _ at h; grind only
  have outer := sumLe terms _ _ nodes
  rw [sumAdd,exchange,exchange terms danger] at outer
  have old := sumLe words (fun K=>sumF terms (fun t=>g t K)) (fun _=>A) (by
    intro K hK
    have hk : K≠[] ∧ K.Nodup := of_decide_eq_true (List.mem_filter.mp hK).2
    exact budget K hk.1 hk.2)
  have new := sumLe danger (fun x=>sumF terms (fun t=>e t x)) (fun _=>mu*A) (by
    intro x _
    dsimp only [e]; rw [sumScale]
    exact Rat.mul_le_mul_of_nonneg_left (budget [x] (by simp) (by simp)) hm.1)
  rw [sumConst] at old new
  have len := (List.filter_sublist (p:=fun K : List α=>decide (K≠[] ∧ K.Nodup)) (l:=smallWords J d)).length_le
  rw [smallWords_size] at len; change words.length≤_ at len
  have cb := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr len) hA
  rw [shift]
  have tr := sum_abs_bound terms delta
  grind only


private theorem sum_filter {α : Type} (xs : List α) (p : α→Bool) (f : α→Rat) :
    sumF (xs.filter p) f = sumF xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;>
      simp only [List.filter_cons,h,Bool.false_eq_true,if_false,if_true,sumF,List.map_cons,List.sum_cons,Rat.zero_add] at * <;>
        rw [ih]

private def seen {α : Type} [DecidableEq α] (J o : List α) : Bool :=
  J.all (fun x=>decide (x∈o))

private theorem prior_sum {α : Type} [DecidableEq α] (law : FiniteLaw α) (J : List α) :
    sumF (law.outcomes.filter (seen J)) law.mass = inclusion law J := by
  rw [sum_filter]; apply sumEq
  intro x _
  unfold occurs seen
  cases J.all (fun q=>decide (q∈x)) <;> grind only

/-- Exact conditioning on the event that all prescribed sites occur. The
normalization is justified by the positive prior, and outcomes missing a
prescribed site are removed. -/
def conditionalLaw {α : Type} [DecidableEq α] (law : FiniteLaw α) (J : List α)
    (positive : 0<inclusion law J) : FiniteLaw α where
  outcomes := law.outcomes.filter (seen J)
  mass := fun o=> (1/inclusion law J)*law.mass o
  nonnegative := by
    intro o ho
    have k := law.nonnegative o (List.mem_filter.mp ho).1
    have ip := Rat.le_of_lt (Rat.inv_pos.mpr positive)
    rw [Rat.div_def,Rat.one_mul]; exact Rat.mul_nonneg ip k
  normalized := by
    rw [sumScale,prior_sum,Rat.div_mul_cancel (by grind only)]

theorem conditional_contains {α : Type} [DecidableEq α] (law : FiniteLaw α) (J : List α)
    (positive : 0<inclusion law J) {o : List α} (h : o∈(conditionalLaw law J positive).outcomes) :
    ∀x∈J,x∈o := fun x hx=>of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp h).2 x hx)

theorem conditional_inclusion {α : Type} [DecidableEq α] (law : FiniteLaw α) (J C : List α)
    (positive : 0<inclusion law J) :
    inclusion (conditionalLaw law J positive) C = inclusion law (joinSupports J C)/inclusion law J := by
  let P := inclusion law J
  change sumF (law.outcomes.filter (seen J)) (fun o=> ((1/P)*law.mass o)*occurs C o)=_
  rw [sum_filter]
  have e := sumEq law.outcomes
    (fun o=> if seen J o then ((1/P)*law.mass o)*occurs C o else 0)
    (fun o=> (1/P)*(law.mass o*occurs (joinSupports J C) o)) (by
      intro o _; dsimp only; rw [join_occurs]
      change (if seen J o then _ else _)=(1/P)*(law.mass o*((if seen J o then 1 else 0)*occurs C o))
      cases seen J o <;> grind only)
  rw [e,sumScale]; change (1/P)*inclusion law (joinSupports J C)=_/P
  simp only [Rat.div_def,Rat.one_mul,Rat.mul_comm]

private theorem conditional_ratio {p q prior joint err : Rat} (hp : 0<prior) (p0 : 0≤p) (q0 : 0≤q)
    (j0 : 0≤joint) (he : 0≤err ∧ 2*err≤1) (pp : Envelope err p prior) (jj : Envelope err (p*q) joint) :
    Envelope (4*err) q (joint/prior) := by
  have norm : (joint/prior)*prior=joint := Rat.div_mul_cancel (by grind only)
  have pos := Rat.mul_nonneg p0 q0
  have e1 := Rat.mul_nonneg he.1 (show 0≤1-2*err by grind only)
  have e2 := Rat.mul_nonneg he.1 he.1
  obtain ⟨pL,pU⟩ := pp
  obtain ⟨jL,jU⟩ := jj
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [norm]
    by_cases nonneg : 0≤(1-4*err)*q
    · have h := Rat.mul_le_mul_of_nonneg_left pU nonneg
      have e := Rat.mul_le_mul_of_nonneg_right (show (1-4*err)*(1+err)≤1-err by grind only) pos
      grind only
    · have h := Rat.mul_le_mul_of_nonneg_right (show (1-4*err)*q≤0 by grind only) (Rat.le_of_lt hp)
      grind only
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [norm]
    have h := Rat.mul_le_mul_of_nonneg_left pL (Rat.mul_nonneg (show 0≤1+4*err by grind only) q0)
    have e := Rat.mul_le_mul_of_nonneg_right (show 1+err≤(1+4*err)*(1-err) by grind only) pos
    grind only

/-- Equation (3.1) with an explicit error coefficient, directly for the
conditional law; a disjoint family can use any number of vertex types. -/
theorem conditional_envelope {α : Type} [DecidableEq α] (law : FiniteLaw α) (J C : List α)
    {mu eps : Rat} (hm : 0≤mu) (he : 0≤eps ∧ 2*eps≤1) (positive : 0<inclusion law J)
    (hd : disjoint J C=true) (old : Envelope eps (reference mu J) (inclusion law J))
    (joint : Envelope eps (reference mu (joinSupports J C)) (inclusion law (joinSupports J C))) :
    Envelope (4*eps) (reference mu C) (inclusion (conditionalLaw law J positive) C) := by
  rw [conditional_inclusion,reference_join_disjoint mu J C hd] at *
  exact conditional_ratio positive (Rat.pow_nonneg hm) (Rat.pow_nonneg hm) (inclusion_nonneg _ _) he old joint

private theorem mean_le {α : Type} (law : FiniteLaw α) (f g : List α→Rat) (h : ∀o∈law.outcomes,f o≤g o) :
    mean law f≤mean law g := sumLe law.outcomes _ _ (fun o ho=>Rat.mul_le_mul_of_nonneg_left (h o ho) (law.nonnegative o ho))

private theorem mean_const {α : Type} (law : FiniteLaw α) (c : Rat) : mean law (fun _=>c)=c := by
  unfold mean
  have e := sumEq law.outcomes (fun o=>law.mass o*c) (fun o=>c*law.mass o) (fun o _=>Rat.mul_comm _ _)
  rw [e,sumScale,law.normalized,Rat.mul_one]

private theorem mean_add {α : Type} (law : FiniteLaw α) (f g : List α→Rat) :
    mean law (fun o=>f o+g o)=mean law f+mean law g := by
  simp only [mean,Rat.mul_add,sumAdd]

private theorem square_sum_le (x y : Rat) : (x+y)^2≤2*x^2+2*y^2 := by
  have p : 0≤(x-y)*(x-y) := by
    by_cases s : 0≤x-y
    · exact Rat.mul_nonneg s s
    · have h := Rat.mul_nonneg (show 0≤y-x by grind only) (show 0≤y-x by grind only); grind only
  grind only

private theorem bounded_shift_sq {z b : Rat} (h : absRat z≤b) : z^2≤b^2 := by
  have ⟨lo,hi⟩ := abs_brackets z
  have p := Rat.mul_nonneg (show 0≤b-z by grind only) (show 0≤b+z by grind only)
  grind only

/-- Transfer the conditional second moment about b back to the original
deterministic center nx, using the already-proved uniform center shift. -/
theorem recenter_conditional_second_moment {α : Type} [DecidableEq α]
    (law : FiniteLaw α) (J : List α) (pos : 0<inclusion law J)
    (terms : List (Monomial α)) (keep : List α→Bool) (mu V D : Rat)
    (out : ∀o∈(conditionalLaw law J pos).outcomes,∀t∈terms,keep t.support=false→occurs t.support o=0)
    (var : mean (conditionalLaw law J pos) (fun o=>(discrepancy (terms.map (freeze J keep)) mu o)^2)≤V)
    (shift : absRat (proxy (terms.map (freeze J keep)) mu - proxy terms mu) ≤ D) :
    mean (conditionalLaw law J pos) (fun o=>(evaluate terms o-proxy terms mu)^2) ≤ 2*V+2*D^2 := by
  let S := terms.map (freeze J keep)
  let L := conditionalLaw law J pos
  have d := bounded_shift_sq shift
  have h := mean_le L (fun o=>(evaluate terms o-proxy terms mu)^2)
    (fun o=>2*(discrepancy S mu o)^2+2*D^2) (by
      intro o ho
      have eval := freeze_evaluation terms J o keep (conditional_contains law J pos ho) (out o ho)
      have e : evaluate terms o-proxy terms mu=discrepancy S mu o+(proxy S mu-proxy terms mu) := by
        rw [discrepancy_eq]; change evaluate S o=evaluate terms o at eval; grind only
      change (evaluate terms o-proxy terms mu)^2 ≤ _
      rw [e]
      have k := square_sum_le (discrepancy S mu o) (proxy S mu-proxy terms mu)
      change (proxy S mu-proxy terms mu)^2≤D^2 at d
      grind only)
  rw [mean_add,meanScale,mean_const] at h
  change mean L (fun o=>(discrepancy S mu o)^2)≤V at var
  grind only



/-- Prescribed-target joint-law information needed from the first matching,
up to an explicit finite cutoff. -/
def SourceLaw {α : Type} [DecidableEq α] (L : FiniteLaw α) (ok : List α→Bool) (mu eps : Rat) (cut : Nat) : Prop :=
  ∀ S : List α, S.Nodup→S.length≤cut→
    if ok S then Envelope eps (reference mu S) (inclusion L S) else inclusion L S=0

private theorem join_nodup {α : Type} [DecidableEq α] {B C : List α} (b : B.Nodup) (c : C.Nodup) :
    (joinSupports B C).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨b,c.sublist List.filter_sublist,?_⟩
  intro x hx y hy eq
  have dis := of_decide_eq_true (List.mem_filter.mp hy).2
  exact dis (eq ▸ hx)

private theorem join_size {α : Type} [DecidableEq α] (B C : List α) :
    (joinSupports B C).length ≤ B.length+C.length := by
  have f := (List.filter_sublist (p:=fun x=>decide (x∉B)) (l:=C)).length_le
  simp only [joinSupports,List.length_append]; omega

private theorem join_disjoint_old {α : Type} [DecidableEq α] {J C D : List α} (a : disjoint J C=true)
    (b : disjoint J D=true) : disjoint J (joinSupports C D)=true := by
  apply List.all_eq_true.mpr; intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact List.all_eq_true.mp a x h
  · exact List.all_eq_true.mp b x (List.mem_filter.mp h).1

private theorem source_conditional_pattern {α : Type} [DecidableEq α] (L : FiniteLaw α) (ok : List α→Bool)
    {mu eps : Rat} {cut : Nat} (source : SourceLaw L ok mu eps cut) (J X : List α)
    (mu0 : 0≤mu) (he : 0≤eps ∧ 2*eps≤1) (pos : 0<inclusion L J)
    (prior : Envelope eps (reference mu J) (inclusion L J)) (Jnd : J.Nodup) (Xnd : X.Nodup)
    (small : J.length+X.length≤cut) (hd : disjoint J X=true) :
    if ok (joinSupports J X) then Envelope (4*eps) (reference mu X) (inclusion (conditionalLaw L J pos) X)
    else inclusion (conditionalLaw L J pos) X=0 := by
  have e := source (joinSupports J X) (join_nodup Jnd Xnd) (Nat.le_trans (join_size J X) small)
  cases hc : ok (joinSupports J X) with
  | false =>
    simp only [hc,Bool.false_eq_true,if_false] at e ⊢
    rw [conditional_inclusion,e]
    simp [Rat.div_def,Rat.zero_mul]
  | true =>
    simp only [hc,if_true] at e ⊢
    exact conditional_envelope L J X mu0 he pos hd prior e

/-- Degree-five test on the actual conditional probability space. All
marginal and joint hypotheses in degree_five_variance now follow from the
single initial matching law for targets of size at most |J|+10. T is the
list of non-discarded free monomials after restriction to E_J. -/
theorem degree_five_from_matching {α : Type} [DecidableEq α] (law : FiniteLaw α) (ok : List α→Bool)
    (J : List α) (terms : List (Monomial α)) (keys : List α→List α) {mu eps A n m : Rat}
    (hm : 0≤mu ∧ mu≤1) (he : 0≤eps ∧ 2*eps≤1)
    (hA : 0≤A) (hn : 0≤n) (hmcount : 0≤m) (small : n*mu≤1)
    (pos : 0<inclusion law J) (jnd : J.Nodup) (jok : ok J=true)
    (source : SourceLaw law ok mu eps (J.length+10))
    (nd : ∀t∈terms,t.support.Nodup) (deg : ∀t∈terms,t.support.length≤5)
    (freeSites : ∀t∈terms,disjoint J t.support=true)
    (survive : ∀t∈terms,ok (joinSupports J t.support)=true)
    (rawAll : ∀v≤5,rawMass terms v []≤(A*n)*n^v)
    (rawRoot : ∀T : List α,T.Nodup→T≠[]→∀v≤5,rawMass terms v T≤A*n^(v-T.length))
    (Nkey : ∀t∈terms,((keys t.support).length:Rat)≤5*m*n)
    (loss : ∀t∈terms,∀u∈terms,disjoint t.support u.support=true →
        ok (joinSupports J (joinSupports t.support u.support))=false → ∃x∈keys t.support,x∈u.support) :
    mean (conditionalLaw law J pos) (fun o=>(discrepancy terms mu o)^2) ≤
       432*eps*A^2*n^2+180*(1+8*eps)*m*A^2*n+1152*(4+12*eps)*A^2*n := by
  have prior := source J jnd (by omega)
  rw [if_pos jok] at prior
  let compat := fun U : List α => ok (joinSupports J U)
  have mrg (t : Monomial α) (ht : t∈terms) :
      Envelope (4*eps) (reference mu t.support) (inclusion (conditionalLaw law J pos) t.support) := by
    have h := source_conditional_pattern law ok source J t.support hm.1 he pos prior jnd (nd t ht)
      (by have := deg t ht; omega) (freeSites t ht)
    rw [if_pos (survive t ht)] at h; exact h
  have joint (t : Monomial α) (ht : t∈terms) (u : Monomial α) (hu : u∈terms) :
      if compat (joinSupports t.support u.support) then
        Envelope (4*eps) (reference mu (joinSupports t.support u.support))
          (inclusion (conditionalLaw law J pos) (joinSupports t.support u.support))
      else inclusion (conditionalLaw law J pos) (joinSupports t.support u.support)=0 := by
    exact source_conditional_pattern law ok source J _ hm.1 he pos prior jnd (join_nodup (nd t ht) (nd u hu))
      (by have := deg t ht; have := deg u hu; have := join_size t.support u.support; omega)
      (join_disjoint_old (freeSites t ht) (freeSites u hu))
  have h := degree_five_variance (conditionalLaw law J pos) terms compat keys hm
    (show 0≤4*eps by grind only) hA hn hmcount small nd deg rawAll rawRoot Nkey loss mrg joint
  grind only


end RootTestVariance
end NoFourCircle


namespace NoFourCircle
namespace RootTestGeometry

def parallel (d p q : GridPoint) : Prop :=
  d.x*(q.y-p.y)=d.y*(q.x-p.x)

instance (d p q : GridPoint) : Decidable (parallel d p q) := by unfold parallel; infer_instance

def lineSites (n : Nat) (d p : GridPoint) : List GridPoint :=
  (squarePoints n).filter fun q => decide (parallel d p q)

private theorem geom_card {α : Type} [DecidableEq α] (X Y : List α) (nd : X.Nodup)
    (sub : ∀x∈X,x∈Y) : X.length≤Y.length := by
  induction X generalizing Y with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp nd
    have ha := sub a (by simp)
    have hlen := List.length_erase_of_mem ha
    have hpos := List.length_pos_of_mem ha
    have bound := ih (Y.erase a) distinct (by
      intro x hx
      apply List.mem_erase_of_ne (a := x) (b := a) (by intro e; apply absent; simpa [e] using hx) |>.mpr
      exact sub x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons]; omega

private theorem coord_bounds {n : Nat} (p d : GridPoint) {q : GridPoint} (hq : q∈lineSites n d p) :
    0≤q.x ∧ q.x<(n:Int) ∧ 0≤q.y ∧ q.y<(n:Int) :=
  mem_rectanglePoints_iff.mp (List.mem_filter.mp hq).1

private theorem line_choice {n : Nat} {d p q r : GridPoint} (nonzero : d.x≠0 ∨ d.y≠0)
    (hq : q∈lineSites n d p) (hr : r∈lineSites n d p)
    (same : (if d.x=0 then q.y.toNat else q.x.toNat)=(if d.x=0 then r.y.toNat else r.x.toNat)) : q=r := by
  have a : parallel d p q := of_decide_eq_true (List.mem_filter.mp hq).2
  have b : parallel d p r := of_decide_eq_true (List.mem_filter.mp hr).2
  obtain ⟨qx,_,qy,_⟩ := coord_bounds _ _ hq
  obtain ⟨rx,_,ry,_⟩ := coord_bounds _ _ hr
  unfold parallel at a b
  cases q with
  | mk X Y =>
    cases r with
    | mk Z T =>
      dsimp only at *
      by_cases dx : d.x=0
      · have dy : d.y≠0 := by rcases nonzero with h|h; contradiction; exact h
        simp only [dx,if_true] at same
        have ey : Y=T := by omega
        have k : d.y*(X-Z)=0 := by rw [dx] at a b; grind only
        have ex := (Int.mul_eq_zero.mp k).resolve_left dy
        congr 1 <;> omega
      · simp only [dx,if_false] at same
        have ex : X=Z := by omega
        have k : d.x*(Y-T)=0 := by rw [ex] at a; grind only
        have ey := (Int.mul_eq_zero.mp k).resolve_left dx
        congr 1 <;> omega

/-- An arbitrary heavy supporting line allows at most n choices for a
free mark. This proof also works for any nonzero nonprimitive direction. -/
theorem line_choice_count {n : Nat} (p d : GridPoint) (nonzero : d.x≠0 ∨ d.y≠0) :
    (lineSites n d p).length≤n := by
  let field := fun (q : GridPoint) => if d.x=0 then q.y.toNat else q.x.toNat
  let L := lineSites n d p
  have hn : L.Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
  have hi : (L.map field).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := hn)
    intro q r hq hr ne same
    exact ne (line_choice nonzero hq hr same)
  have hc := geom_card (L.map field) (List.range n) hi (by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    have b := coord_bounds _ _ hq
    apply List.mem_range.mpr
    unfold field; split <;> omega)
  simpa [L] using hc

def neighborhood (n : Nat) (directions J : List GridPoint) : List GridPoint :=
  J.flatMap (fun p => directions.flatMap (fun d=>lineSites n d p))

private theorem flatMap_cap {α β : Type} (xs : List α) (f : α→List β) (m : Nat) (h : ∀x∈xs,(f x).length≤m) :
    (xs.flatMap f).length≤xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have k := h a (by simp)
    have it := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem neighborhood_size (n : Nat) (dirs J : List GridPoint)
    (nz : ∀d∈dirs,d.x≠0 ∨ d.y≠0) :
    (neighborhood n dirs J).length≤J.length*(dirs.length*n) := by
  apply flatMap_cap
  intro p _
  apply flatMap_cap
  intro d hd
  exact line_choice_count p d (nz d hd)

def MatchingOnLines (dirs points : List GridPoint) : Prop :=
  points.Pairwise (fun p q=>∀d∈dirs,¬parallel d p q)

/-- Two internally compatible disjoint patterns that conflict on joining
must meet the explicit neighborhood counted above. -/
theorem conflict_has_neighbor (n : Nat) (dirs B C : List GridPoint)
    (a : MatchingOnLines dirs B) (b : MatchingOnLines dirs C)
    (bad : ¬MatchingOnLines dirs (B++C)) (inGrid : ∀q∈C,q∈squarePoints n) :
    ∃q∈C,q∈neighborhood n dirs B := by
  classical
  apply Classical.byContradiction
  intro h
  apply bad
  apply List.pairwise_append.mpr
  refine ⟨a,b,?_⟩
  intro p hp q hq d hd line
  apply h
  exact ⟨q,hq,List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr
    ⟨d,hd,List.mem_filter.mpr ⟨inGrid q hq,decide_eq_true line⟩⟩⟩⟩

/-- Two nonparallel lines determine at most one root in a line test. -/
theorem line_intersection_unique {d e p q x y : GridPoint} (det : d.x*e.y-d.y*e.x≠0)
    (dx : parallel d p x) (dy : parallel d p y) (ex : parallel e q x) (ey : parallel e q y) : x=y := by
  unfold parallel at *
  have a : d.x*(x.y-y.y)=d.y*(x.x-y.x) := by grind only
  have b : e.x*(x.y-y.y)=e.y*(x.x-y.x) := by grind only
  have a1 := congrArg (fun z : Int => z*e.x) a
  have b1 := congrArg (fun z : Int => z*d.x) b
  have a2 := congrArg (fun z : Int => z*e.y) a
  have b2 := congrArg (fun z : Int => z*d.y) b
  have k1 : (d.x*e.y-d.y*e.x)*(x.x-y.x)=0 := by grind only
  have k2 : (d.x*e.y-d.y*e.x)*(x.y-y.y)=0 := by grind only
  have j := (Int.mul_eq_zero.mp k1).resolve_left det
  have k := (Int.mul_eq_zero.mp k2).resolve_left det
  cases x; cases y; dsimp at j k; congr 1 <;> omega

/-- A compulsory old partner u across 2d·x=c fixes the root p. -/
def Reflected (d : GridPoint) (c : Int) (u p : GridPoint) : Prop :=
  parallel d u p ∧ d.x*(p.x+u.x)+d.y*(p.y+u.y)=c

private theorem sq_nneg (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · have t := Int.mul_nonneg (show 0≤-x by omega) (show 0≤-x by omega)
    simpa only [Int.neg_mul_neg] using t

theorem reflection_unique {d u p q : GridPoint} {c : Int} (nz : d.x≠0 ∨ d.y≠0)
    (hp : Reflected d c u p) (hq : Reflected d c u q) : p=q := by
  let e : GridPoint := ⟨-d.y,d.x⟩
  have sqx := sq_nneg d.x
  have sqy := sq_nneg d.y
  have det : d.x*e.y-d.y*e.x ≠ 0 := by
    dsimp [e]; intro h
    rw [Int.mul_neg] at h
    have k : d.x*d.x=0 := by omega
    have j : d.y*d.y=0 := by omega
    rcases nz with dx|dy
    · exact dx ((Int.mul_eq_zero.mp k).elim id id)
    · exact dy ((Int.mul_eq_zero.mp j).elim id id)
  have f : parallel e p q := by
    obtain ⟨_,h1⟩ := hp
    obtain ⟨_,h2⟩ := hq
    dsimp [parallel,e]; grind only
  exact line_intersection_unique (p:=u) (q:=p) det hp.1 hq.1 (by simp [parallel]) f

end RootTestGeometry
end NoFourCircle


namespace NoFourCircle
namespace CyclicProjection

/-- Sum over the uniform integer band from -l through l. -/
def bandSum (f : Int → Int) : Nat → Int
  | 0 => f 0
  | l+1 => bandSum f l + f (-((l: Int)+1)) + f ((l: Int)+1)

def absInt (z : Int) : Int := (z.natAbs : Int)

theorem band_congr (l : Nat) {f g : Int → Int}
    (h : ∀ z, -(l:Int) ≤ z → z ≤ (l:Int) → f z = g z) : bandSum f l = bandSum g l := by
  induction l with
  | zero => simpa [bandSum] using h 0 (by omega) (by omega)
  | succ l ih =>
    have h0 := ih (fun z hz hz' => h z (by omega) (by omega))
    have h1 := h (-((l:Int)+1)) (by omega) (by omega)
    have h2 := h ((l:Int)+1) (by omega) (by omega)
    simp only [bandSum,h0,h1,h2]

theorem band_const (l : Nat) (c : Int) : bandSum (fun _ => c) l = (2*(l:Int)+1)*c := by
  induction l with
  | zero => simp [bandSum]
  | succ l ih => simp only [bandSum,ih,Int.natCast_succ]; grind only

theorem band_add (f g : Int → Int) (l : Nat) :
    bandSum (fun z => f z + g z) l = bandSum f l + bandSum g l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [bandSum,ih]; omega

theorem band_mul_left (l : Nat) (f : Int → Int) (c : Int) :
    bandSum (fun z => c*f z) l = c*bandSum f l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [bandSum,ih]; grind only

private theorem abs_opposite_offsets {a z : Int} (hl : -a ≤ z) (hr : z ≤ a) :
    absInt (z + -a) + absInt (z+a) = 2*a := by
  unfold absInt
  rw [Int.ofNat_natAbs_of_nonpos (by omega),Int.ofNat_natAbs_of_nonneg (by omega)]
  omega

/-- Numerator of E|D| for the uniform law, before division by 2l+1. -/
theorem band_first_abs (l : Nat) : bandSum absInt l = (l:Int)*((l:Int)+1) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [bandSum,ih,Int.natCast_succ]
    unfold absInt
    rw [Int.ofNat_natAbs_of_nonpos (by omega),Int.ofNat_natAbs_of_nonneg (by omega)]
    grind only

/-- Three times the numerator of E|D+D'|, for the actual pair of uniform
independent integer marks. The denominator of the mean is (2l+1)^2. -/
theorem band_pair_first_abs (l : Nat) :
    3*bandSum (fun x => bandSum (fun y => absInt (x+y)) l) l =
      4*(l:Int)*((l:Int)+1)*(2*(l:Int)+1) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    let a : Int := (l:Int)+1
    let f : Int → Int := fun x => bandSum (fun y => absInt (x+y)) l
    have inner : bandSum (fun x => bandSum (fun y => absInt (x+y)) (l+1)) l =
        bandSum f l + (2*(l:Int)+1)*(2*a) := by
      rw [← band_const l (2*a), ← band_add]
      apply band_congr
      intro z hl hr
      change f z+absInt (z + -a)+absInt (z+a) = f z+2*a
      have v := abs_opposite_offsets (a := a) (z := z) (by dsimp [a]; omega) (by dsimp [a]; omega)
      omega
    have outer : bandSum (fun y => absInt (-a+y)) (l+1) +
        bandSum (fun y => absInt (a+y)) (l+1) = (2*((l+1:Nat):Int)+1)*(2*a) := by
      rw [← band_const, ← band_add]
      apply band_congr
      intro z hl hr
      rw [Int.add_comm (-a) z,Int.add_comm a z]
      exact abs_opposite_offsets (by dsimp [a]; omega) (by dsimp [a]; omega)
    change 3*(bandSum (fun x => bandSum (fun y => absInt (x+y)) (l+1)) l +
      bandSum (fun y => absInt (-a+y)) (l+1) + bandSum (fun y => absInt (a+y)) (l+1)) = _
    rw [inner,Int.add_assoc,outer]
    change 3*bandSum f l = _ at ih
    simp only [Int.natCast_succ] at *
    dsimp [a]
    grind only

/-- The ratio E|D+D'| / E|D| is 4/3 whenever the one-mark mean is nonzero.
This exact denominator-cleared formula includes l=0. -/
theorem mean_ratio (l : Nat) :
    3*bandSum (fun x => bandSum (fun y => absInt (x+y)) l) l =
      4*(2*(l:Int)+1)*bandSum absInt l := by
  rw [band_pair_first_abs,band_first_abs]
  grind only

private theorem countWindow (N a b : Nat) :
    (List.range N).countP (fun i => decide (a ≤ i ∧ i < b)) =
       min N b - min N a := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases hm : a ≤ n ∧ n < b <;> simp [hm] <;> omega

/-- Number of starting indices on the cyclic line whose unwrapped
translate by z exits the set of integer ranks [0,N). -/
def wrapCount (N : Nat) (z : Int) : Nat :=
  (List.range N).countP (fun (i : Nat) => decide ((i:Int)+z<0 ∨ (N:Int)≤(i:Int)+z))

theorem wrap_count (N : Nat) (z : Int) (hn : z.natAbs ≤ N) : wrapCount N z = z.natAbs := by
  cases z with
  | ofNat b =>
    have h : (List.range N).countP (fun (i : Nat) => decide ((i:Int)+Int.ofNat b<0 ∨
        (N:Int)≤(i:Int)+Int.ofNat b)) =
        (List.range N).countP (fun i => decide (N-b ≤ i ∧ i < N)) := by
      apply List.countP_congr
      intro i hi
      have hi' := List.mem_range.mp hi
      simp only [decide_eq_true_eq]
      change b ≤ N at hn
      change ((i:Int)+(b:Int)<0 ∨ (N:Int)≤(i:Int)+(b:Int)) ↔ N-b ≤ i ∧ i < N
      omega
    rw [wrapCount,h,countWindow]
    change b ≤ N at hn
    change _ = b
    omega
  | negSucc b =>
    have h : (List.range N).countP (fun (i : Nat) => decide ((i:Int)+Int.negSucc b<0 ∨
        (N:Int)≤(i:Int)+Int.negSucc b)) =
        (List.range N).countP (fun i => decide (0 ≤ i ∧ i < b+1)) := by
      apply List.countP_congr
      intro i hi
      have hi' := List.mem_range.mp hi
      simp only [decide_eq_true_eq]
      omega
    rw [wrapCount,h,countWindow]
    change b+1 ≤ N at hn
    change _ = b+1
    omega

theorem band_wrap_total {N l : Nat} (h : l ≤ N) :
    bandSum (fun z => (wrapCount N z : Int)) l = (l:Int)*((l:Int)+1) := by
  rw [←band_first_abs]
  apply band_congr
  intro z hl hr
  rw [wrap_count]
  · rfl
  · omega

theorem band_pair_wrap_total {N l : Nat} (h : 2*l ≤ N) :
    3*bandSum (fun x => bandSum (fun y => (wrapCount N (x+y) : Int)) l) l =
       4*(l:Int)*((l:Int)+1)*(2*(l:Int)+1) := by
  rw [←band_pair_first_abs]
  congr 1
  apply band_congr
  intro x hxl hxr
  apply band_congr
  intro y hyl hyr
  rw [wrap_count]
  · rfl
  · omega


theorem band_mono (l : Nat) {f g : Int → Int}
    (h : ∀ z, -(l:Int) ≤ z → z ≤ (l:Int) → f z ≤ g z) : bandSum f l ≤ bandSum g l := by
  induction l with
  | zero => simpa [bandSum] using h 0 (by omega) (by omega)
  | succ l ih =>
    have h0 := ih (fun z hz hz' => h z (by omega) (by omega))
    have h1 := h (-((l:Int)+1)) (by omega) (by omega)
    have h2 := h ((l:Int)+1) (by omega) (by omega)
    simp only [bandSum]
    omega

/-- +1 at even integers and -1 at odd integers. -/
def paritySign (z : Int) : Int := if z%2=0 then 1 else -1

def parityIndicator (z t : Int) : Int := if z%2=t%2 then 1 else 0

private theorem sign_add (x y : Int) : paritySign (x+y) = paritySign x*paritySign y := by
  simp only [paritySign]
  split <;> split <;> split <;> omega

private theorem sign_sq (x : Int) : paritySign x*paritySign x = 1 := by
  unfold paritySign
  split <;> rfl

theorem one_mark_bias (l : Nat) : bandSum paritySign l = paritySign (l:Int) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [bandSum,ih,Int.natCast_succ,paritySign]
    split <;> split <;> split <;> omega

theorem two_mark_bias (l : Nat) :
    bandSum (fun x => bandSum (fun y => paritySign (x+y)) l) l = 1 := by
  have inner (x : Int) : bandSum (fun y => paritySign (x+y)) l =
      paritySign x*paritySign (l:Int) := by
    rw [←one_mark_bias l,←band_mul_left]
    apply band_congr
    intro y _ _
    exact sign_add x y
  calc
    _ = bandSum (fun x => paritySign (l:Int)*paritySign x) l := by
      apply band_congr
      intro x _ _
      rw [inner,Int.mul_comm]
    _ = _ := by rw [band_mul_left,one_mark_bias,sign_sq]

private theorem double_parity (z t : Int) :
    2*parityIndicator z t = 1+paritySign t*paritySign z := by
  unfold parityIndicator paritySign
  split <;> split <;> split <;> omega

theorem one_mark_parity_bound (l : Nat) (t : Int) :
    2*bandSum (fun z => parityIndicator z t) l ≤ (2*(l:Int)+1)+1 := by
  have eq : 2*bandSum (fun z => parityIndicator z t) l =
      (2*(l:Int)+1) + paritySign t*paritySign (l:Int) := by
    rw [← band_mul_left,←one_mark_bias,← band_mul_left]
    have e := band_const l 1
    rw [Int.mul_one] at e
    rw [←e,←band_add]
    apply band_congr
    intro z _ _
    exact double_parity z t
  rw [eq]
  unfold paritySign
  split <;> split <;> omega

theorem two_mark_parity_exact (l : Nat) (t : Int) :
    2*bandSum (fun x => bandSum (fun y => parityIndicator (x+y) t) l) l =
      (2*(l:Int)+1)^2 + paritySign t := by
  let s := 2*(l:Int)+1
  have inner (x : Int) : 2*bandSum (fun y => parityIndicator (x+y) t) l =
      s + paritySign t*bandSum (fun y => paritySign (x+y)) l := by
    rw [←band_mul_left,←band_mul_left]
    have e : bandSum (fun _ => 1) l = s := by simp [band_const,s]
    rw [←e,←band_add]
    apply band_congr
    intro y _ _
    exact double_parity (x+y) t
  rw [←band_mul_left]
  calc
    _ = bandSum (fun x => s+paritySign t*bandSum (fun y => paritySign (x+y)) l) l := by
      apply band_congr; intro x _ _; exact inner x
    _ = _ := by rw [band_add,band_const,band_mul_left,two_mark_bias]; dsimp [s]; grind only

/-- Count unwrapped ranks i,j with i−j=z and i+j=t; i supplies the list index. -/
def noWrapAt (N : Nat) (t z : Int) : Nat :=
  (List.range N).countP fun (i : Nat) =>
    decide (0 ≤ (i:Int)-z ∧ (i:Int)-z < (N:Int) ∧ (i:Int)+((i:Int)-z)=t)

theorem noWrapAt_le_parity (N : Nat) (t z : Int) :
    (noWrapAt N t z : Int) ≤ parityIndicator z t := by
  let c := ((t+z)/2).toNat
  by_cases hp : z%2=t%2
  · have hupper : noWrapAt N t z ≤ (List.range N).countP (fun i => decide (c ≤ i ∧ i < c+1)) := by
      apply List.countP_mono_left
      intro i _ hi
      simp only [decide_eq_true_eq] at *
      dsimp [c]
      omega
    rw [countWindow] at hupper
    simp [parityIndicator,hp]
    omega
  · have he : noWrapAt N t z = 0 := by
      apply List.countP_eq_zero.mpr
      intro i _ hi
      simp only [decide_eq_true_eq] at hi
      omega
    simp [parityIndicator,hp,he]

theorem one_mark_noWrap (N l : Nat) (t : Int) :
    2*bandSum (fun z => (noWrapAt N t z : Int)) l ≤ (2*(l:Int)+1)+1 := by
  have h := band_mono l (fun z _ _ => noWrapAt_le_parity N t z)
  have h₂ := one_mark_parity_bound l t
  omega

theorem two_mark_noWrap (N l : Nat) (t : Int) :
    2*bandSum (fun x => bandSum (fun y => (noWrapAt N t (x+y) : Int)) l) l ≤
       (2*(l:Int)+1)^2+1 := by
  have h := band_mono l (fun x _ _ => band_mono l (fun y _ _ => noWrapAt_le_parity N t (x+y)))
  have h₂ := two_mark_parity_exact l t
  unfold paritySign at h₂
  split at h₂ <;> omega

private def prefixSum (f : Int → Int) : Nat → Int
  | 0 => 0
  | n+1 => prefixSum f n + f (n:Int)

/-- Sum of a function of the diagonal lengths 1,2,...,n−1,n,n−1,...,1.
The two zero boundary terms vanish for the powers used below. -/
def diagonalMoment (n d : Nat) : Int :=
  2*prefixSum (fun i => i^d) n + (n:Int)^d

theorem diag_square_sum (n : Nat) :
    3*diagonalMoment n 2 = 2*(n:Int)^3+(n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [diagonalMoment,prefixSum,Int.natCast_succ] at ih ⊢
    grind only

theorem diag_cube_sum (n : Nat) :
    2*diagonalMoment n 3 = (n:Int)^4+(n:Int)^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [diagonalMoment,prefixSum,Int.natCast_succ] at ih ⊢
    grind only

/-- Sum of the four directional coefficients in §4.1, times 12n⁴.
The exact coefficient is 43/12 + 3/(4n²) for n>0. -/
theorem four_direction_coefficient (n : Nat) :
    2*(12*(n:Int)*(n:Int)^3+(n:Int)^4) +
      2*(12*(n:Int)*diagonalMoment n 2+diagonalMoment n 3) =
        43*(n:Int)^4+9*(n:Int)^2 := by
  have h₂ := diag_square_sum n
  have hs : 8*(n:Int)*(3*diagonalMoment n 2) = 8*(n:Int)*(2*(n:Int)^3+(n:Int)) :=
    congrArg (fun z : Int => 8*(n:Int)*z) h₂
  have h₃ := diag_cube_sum n
  grind only


/-- The other representative of the displacement, on a one-turn cycle. -/
def wrapShift (N : Nat) (z : Int) : Int := if z<0 then z+(N:Int) else z-(N:Int)

def cyclicAt (N : Nat) (t z : Int) : Nat :=
  noWrapAt N t z + noWrapAt N t (wrapShift N z)

/-- For two indices in the base interval the two representatives defining
cyclicAt exhaust all congruent signed differences. -/
theorem cyclic_differences {N : Nat} {i j z : Int} (hN : 0<N)
    (hi : 0≤i ∧ i<(N:Int)) (hj : 0≤j ∧ j<(N:Int)) (hz : -(N:Int)<z ∧ z<(N:Int)) :
    ((N:Int) ∣ i-j-z) ↔ i-j=z ∨ i-j=wrapShift N z := by
  constructor
  · rintro ⟨k,h⟩
    have hn : (0:Int)<(N:Int) := by omega
    have hk1 : k<2 := by
      apply Classical.byContradiction
      intro hk
      have hmul := Int.mul_le_mul_of_nonneg_left (show (2:Int) ≤ k by omega) (show (0:Int) ≤ (N:Int) by omega)
      omega
    have hk2 : -2<k := by
      apply Classical.byContradiction
      intro hk
      have hmul := Int.mul_le_mul_of_nonneg_left (show k ≤ (-2:Int) by omega) (show (0:Int) ≤ (N:Int) by omega)
      omega
    unfold wrapShift
    have hk : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    split <;> rcases hk with hq | hq | hq <;> rw [hq] at h <;> simp at h <;> omega
  · rintro (h | h)
    · exact ⟨0,by simp [h]⟩
    · unfold wrapShift at h
      split at h
      · exact ⟨1,by simp; omega⟩
      · exact ⟨-1,by simp; omega⟩

/-- Single-mark cyclic parity bound on an arbitrary fixed label. -/
theorem cyclic_slice_bound (N l : Nat) (t : Int) :
     bandSum (fun z => (cyclicAt N t z : Int)) l ≤ 2*(l:Int)+2 := by
  by_cases even : (N:Int)%2 = 0
  · have maj := band_mono l (f := fun z => (cyclicAt N t z : Int))
        (g := fun z => 2*parityIndicator z t) (by
      intro z _ _
      have a := noWrapAt_le_parity N t z
      have b := noWrapAt_le_parity N t (wrapShift N z)
      have h : parityIndicator (wrapShift N z) t = parityIndicator z t := by
        unfold wrapShift parityIndicator
        split <;> split <;> split <;> omega
      rw [h] at b
      simp only [cyclicAt,Int.natCast_add]
      omega)
    rw [band_mul_left] at maj
    have b := one_mark_parity_bound l t
    omega
  · have maj := band_mono l (f := fun z => (cyclicAt N t z : Int))
        (g := fun _ => 1) (by
      intro z _ _
      have a := noWrapAt_le_parity N t z
      have b := noWrapAt_le_parity N t (wrapShift N z)
      have h : parityIndicator (wrapShift N z) t + parityIndicator z t = 1 := by
        unfold wrapShift parityIndicator
        split <;> split <;> split <;> omega
      simp only [cyclicAt,Int.natCast_add]
      omega)
    rw [band_const] at maj
    omega

private def intSum {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map f).sum

private theorem intSum_add {α : Type} (xs : List α) (f g : α → Int) :
    intSum xs (fun x => f x + g x) = intSum xs f + intSum xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [intSum,List.map_cons,List.sum_cons] at *; omega

private theorem intSum_eq {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x = g x) : intSum xs f = intSum xs g := by
  unfold intSum
  apply congrArg List.sum
  exact List.map_congr_left h

private theorem sumBand_comm {α : Type} (xs : List α) (l : Nat) (f : α → Int → Int) :
    intSum xs (fun a => bandSum (f a) l) = bandSum (fun z => intSum xs (fun a => f a z)) l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [bandSum,intSum_add,ih]

private theorem sum_indicator (k : Nat) (q : Int) (hq : 0 ≤ q ∧ q < (k:Int)) :
    intSum (List.range k) (fun s => if (s:Int)=q then (1:Int) else 0) = 1 := by
  have h (xs : List Nat) :
      intSum xs (fun s => if (s:Int)=q then (1:Int) else 0) =
      (xs.countP (fun s => decide (q.toNat ≤ s ∧ s < q.toNat+1)) : Int) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [intSum,List.map_cons,List.sum_cons,List.countP_cons,Int.natCast_add] at *
      by_cases hm : (a:Int) = q
      · have he : q.toNat ≤ a ∧ a < q.toNat+1 := by omega
        simp [hm,he,ih]; omega
      · have he : ¬(q.toNat ≤ a ∧ a < q.toNat+1) := by omega
        simp only [hm,if_false,he,decide_false,Bool.false_eq_true,Int.natCast_zero,Int.zero_add,Int.add_zero,ih]
  rw [h,countWindow]
  omega

private theorem sum_zero (k : Nat) : intSum (List.range k) (fun _ => (0:Int)) = 0 := by
  have h (xs : List Nat) : intSum xs (fun _ => (0:Int)) = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [intSum] at ih ⊢; exact ih
  exact h _

/-- Summing unwrapped pairs over all geometric labels counts each feasible
translated rank once, even with the diagonal offset in the label. -/
theorem sum_noWrapAt {N n : Nat} (_hN : 0<N) (hsize : N≤n) (w : Int) :
    intSum (List.range (2*n-1)) (fun s => (noWrapAt N ((s:Int)-((n-N:Nat):Int)) w : Int)) =
       (N:Int) - (wrapCount N (-w) : Int) := by
  let pred := fun (i : Nat) => decide (0 ≤ (i:Int)-w ∧ (i:Int)-w < (N:Int))
  let key := fun i : Nat => (i:Int)+((i:Int)-w)+((n-N:Nat):Int)
  let K := 2*n-1
  have h (xs : List Nat) (bound : ∀ i ∈ xs, i < N) :
      intSum (List.range K) (fun s =>
        ((xs.countP fun i => pred i && decide ((s:Int) = key i)) : Int)) =
        (xs.countP pred : Int) := by
    induction xs with
    | nil => exact sum_zero _
    | cons i xs ih =>
      have hi := bound i (by simp)
      have hh := ih (fun x hx => bound x (List.mem_cons_of_mem _ hx))
      have cast (b : Bool) : ((if b then 1 else 0 : Nat) : Int) = (if b then (1:Int) else 0) := by
        cases b <;> rfl
      simp only [List.countP_cons,Int.natCast_add,cast,intSum_add,hh]
      cases hpred : pred i with
      | false => simp only [Bool.false_and,Bool.false_eq_true,if_false,sum_zero]
      | true =>
        have hb : 0 ≤ (i:Int)-w ∧ (i:Int)-w < (N:Int) := of_decide_eq_true hpred
        have hk : 0 ≤ key i ∧ key i < (K:Int) := by dsimp [key,K]; omega
        simp only [Bool.true_and,decide_eq_true_eq,if_true,sum_indicator K (key i) hk]
  have hh := h (List.range N) (fun i hi => List.mem_range.mp hi)
  have hx : intSum (List.range K) (fun (s : Nat) => (noWrapAt N ((s:Int)-((n-N:Nat):Int)) w : Int)) =
    intSum (List.range K) (fun s =>
        (((List.range N).countP fun i => pred i && decide ((s:Int) = key i)) : Int)) := by
    apply intSum_eq
    intro s _
    apply congrArg (fun v : Nat => (v:Int))
    apply List.countP_congr
    intro i _
    simp only [pred,key,Bool.and_eq_true,decide_eq_true_eq]
    omega
  have comp := List.length_eq_countP_add_countP pred (l := List.range N)
  have e : (List.range N).countP (fun a => decide (¬pred a = true)) = wrapCount N (-w) := by
    apply List.countP_congr
    simp [pred]
    intro; omega
  rw [e,List.length_range] at comp
  change intSum (List.range K) _ = _
  rw [hx,hh]
  omega

theorem sum_wrap_slices {N n : Nat} (hN : 0<N) (hs : N≤n) (z : Int)
    (hz : z.natAbs ≤ N) :
    intSum (List.range (2*n-1)) (fun s => (noWrapAt N ((s:Int)-((n-N:Nat):Int)) (wrapShift N z) : Int)) =
      absInt z := by
  rw [sum_noWrapAt hN hs,wrap_count]
  · unfold wrapShift absInt; split <;> omega
  · unfold wrapShift; split <;> omega



def width (l : Nat) : Rat := 2*(l:Rat)+1

private theorem width_pos (l : Nat) : 0<width l := by
  have p : 0 ≤ (l:Rat) := Rat.natCast_nonneg
  unfold width
  grind only

private theorem width_one (l : Nat) : 1≤width l := by
  have p : 0 ≤ (l:Rat) := Rat.natCast_nonneg
  unfold width
  grind only

private def sumQ {α : Type} (xs : List α) (f : α → Rat) : Rat := (xs.map f).sum

private theorem sumQ_eq {α : Type} (xs : List α) (f g : α→Rat) (h : ∀ x∈xs,f x=g x) :
    sumQ xs f = sumQ xs g := by
  exact congrArg List.sum (List.map_congr_left h)

private theorem sumQ_add {α : Type} (xs : List α) (f g : α→Rat) :
    sumQ xs (fun x => f x+g x)=sumQ xs f+sumQ xs g := by
  induction xs with
  | nil => change 0 = (0:Rat)+0; grind only
  | cons x xs ih => simp only [sumQ,List.map_cons,List.sum_cons] at *; grind only

private theorem sumQ_mul {α : Type} (xs : List α) (c : Rat) (f : α→Rat) :
    sumQ xs (fun x => c*f x)=c*sumQ xs f := by
  induction xs with
  | nil => simp [sumQ]
  | cons x xs ih => simp only [sumQ,List.map_cons,List.sum_cons] at *; grind only

private theorem sumQ_int {α : Type} (xs : List α) (f : α→Int) :
    sumQ xs (fun a => (f a : Rat)) = (intSum xs f : Rat) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumQ,intSum,List.map_cons,List.sum_cons,Rat.intCast_add] at *; rw [ih]

private theorem sumQ_le {α : Type} (xs : List α) (f g : α→Rat) (h : ∀ x∈xs,f x≤g x) :
    sumQ xs f ≤ sumQ xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [sumQ,List.map_cons,List.sum_cons] at *; grind only

private theorem sumQ_fubini {α β : Type} (xs : List α) (ys : List β) (f : α→β→Rat) :
    sumQ xs (fun x => sumQ ys (f x)) = sumQ ys (fun y => sumQ xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have zero (ls : List β) : sumQ ls (fun _ => (0:Rat)) = 0 := by
      induction ls with
      | nil => rfl
      | cons v ls ih => simp only [sumQ,List.map_cons,List.sum_cons,Rat.zero_add] at *; exact ih
    exact (zero ys).symm
  | cons x xs ih =>
    change sumQ ys (f x) + sumQ xs (fun x => sumQ ys (f x)) =
      sumQ ys (fun y => f x y+sumQ xs (fun x => f x y))
    rw [sumQ_add,ih]

/-- N times the probability mass of a slice in the one- and two-mark laws. -/
def singleMass (N l : Nat) (count : Int → Nat) : Rat :=
  ((N:Rat)/width l)*(bandSum (fun z => (count z : Int)) l : Rat)

def pairMass (N l : Nat) (count : Int → Nat) : Rat :=
  ((N:Rat)/(width l)^2)*(bandSum (fun x => bandSum (fun y => (count (x+y) : Int)) l) l : Rat)

private theorem natBand_nonneg (l : Nat) (f : Int → Nat) : 0 ≤ bandSum (fun z => (f z : Int)) l := by
  have a := band_mono l (f := fun _ => 0) (g := fun z => (f z : Int)) (fun z _ _ => Int.natCast_nonneg _)
  rw [band_const] at a; omega

private theorem natPair_nonneg (l : Nat) (f : Int → Nat) :
    0 ≤ bandSum (fun x => bandSum (fun y => (f (x+y) : Int)) l) l := by
  have a := band_mono l (f := fun _ => 0) (g := fun x => bandSum (fun y => (f (x+y) : Int)) l)
     (fun x _ _ => natBand_nonneg l (fun z => f (x+z)))
  rw [band_const] at a; omega

private theorem normalize_nonneg (N : Nat) (b : Rat) (h : 0<b) (c : Int) (hc : 0≤c) :
    0 ≤ ((N:Rat)/b)*(c:Rat) := by
  have hc' : 0 ≤ (c:Rat) := (Rat.intCast_le_intCast.mpr hc)
  rw [Rat.div_def]
  exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr h))) hc'

private theorem widthSquare (l : Nat) : 0<(width l)^2 := Rat.pow_pos (width_pos l)

theorem singleMass_nonneg (N l : Nat) (f : Int→Nat) : 0≤singleMass N l f :=
  normalize_nonneg _ _ (width_pos _) _ (natBand_nonneg _ _)

theorem pairMass_nonneg (N l : Nat) (f : Int→Nat) : 0≤pairMass N l f :=
  normalize_nonneg _ _ (widthSquare _) _ (natPair_nonneg _ _)

private theorem normalized_slice (N : Nat) (b H a : Rat) (hb : 0<b) (hL : (N:Rat)≤H*b)
    (hc : 2*a≤b+1) : 2*(((N:Rat)/b)*a) ≤ (N:Rat)+H := by
  have scl := Rat.mul_le_mul_of_nonneg_left hc (Rat.natCast_nonneg (a := N))
  have inv : ((N:Rat)/b)*b=N := Rat.div_mul_cancel (by grind only)
  apply Rat.le_of_mul_le_mul_right _ hb
  calc
    _ = (N:Rat)*(2*a) := by rw [←inv]; grind only
    _ ≤ _ := scl
    _ ≤ _ := by grind only

/-- The pointwise no-wrap bounds for K_N and J_N have additive H/2. -/
theorem normalized_noWrap (N l : Nat) (t : Int) (H : Rat) (hH : 0≤H)
    (hL : (N:Rat) ≤ H*width l) :
    2*singleMass N l (noWrapAt N t) ≤ (N:Rat)+H ∧
    2*pairMass N l (noWrapAt N t) ≤ (N:Rat)+H := by
  have b := Rat.intCast_le_intCast.mpr (one_mark_noWrap N l t)
  have c := Rat.intCast_le_intCast.mpr (two_mark_noWrap N l t)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast,Rat.intCast_pow] at b c
  have sz : width l ≤ (width l)^2 := by
    have eq : (width l)^2=width l * width l := by grind
    rw [eq]
    have hm := Rat.mul_le_mul_of_nonneg_right (width_one l) (Rat.le_of_lt (width_pos l))
    simpa using hm
  have hL' := Rat.le_trans hL (Rat.mul_le_mul_of_nonneg_left sz hH)
  exact ⟨normalized_slice N (width l) H _ (width_pos _) hL b,
         normalized_slice N ((width l)^2) H _ (widthSquare _) hL' c⟩

/-- N times the cyclic one-mark cyclic slice is at most N+H. Omitting fixed
pairs (as in tau) can only lower this upper bound. -/
theorem normalized_cyclic (N l : Nat) (t : Int) (H : Rat)
    (hL : (N:Rat) ≤ H*width l) : singleMass N l (cyclicAt N t) ≤ (N:Rat)+H := by
  have b := Rat.intCast_le_intCast.mpr (cyclic_slice_bound N l t)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast] at b
  have b' : (bandSum (fun z => (cyclicAt N t z : Int)) l : Rat) ≤ width l+1 := by
    unfold width; grind only
  have hm := Rat.mul_le_mul_of_nonneg_left b' (Rat.natCast_nonneg (a := N))
  have hplus := width_pos l
  have inv : ((N:Rat)/width l)*width l=N := Rat.div_mul_cancel (by grind only)
  unfold singleMass
  apply Rat.le_of_mul_le_mul_right _ hplus
  calc
    _ = (N:Rat)*(bandSum (fun z => (cyclicAt N t z : Int)) l : Rat) := by
      rw [← inv]; grind only
    _ ≤ _ := hm
    _ ≤ _ := by grind only

def meanAbs (l : Nat) : Rat := (l:Rat)*((l:Rat)+1)/width l

/-- Sum of the actual wrapped K_N slices (rational mass). -/
theorem single_wrap_sum {N n l : Nat} (hN : 0<N) (hs : N≤n) (hl : l≤N) :
    sumQ (List.range (2*n-1)) (fun s => singleMass N l (fun z =>
      noWrapAt N ((s:Int)-((n-N:Nat):Int)) (wrapShift N z))) = (N:Rat)*meanAbs l := by
  unfold singleMass
  rw [sumQ_mul,sumQ_int,sumBand_comm]
  have he := band_congr l (f := fun z => intSum (List.range (2*n-1)) (fun s =>
      (noWrapAt N ((s:Int)-((n-N:Nat):Int)) (wrapShift N z) : Int))) (g := absInt)
      (fun z h1 h2 => sum_wrap_slices hN hs z (by omega))
  rw [he,band_first_abs]
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_ofNat]
  unfold meanAbs
  simp only [Rat.div_def]
  grind only

/-- The sum of wrapped J_N slices is exactly four thirds the sum for K_N. -/
theorem pair_wrap_sum {N n l : Nat} (hN : 0<N) (hs : N≤n) (hl : 2*l≤N) :
    3*sumQ (List.range (2*n-1)) (fun s => pairMass N l (fun z =>
      noWrapAt N ((s:Int)-((n-N:Nat):Int)) (wrapShift N z))) = 4*(N:Rat)*meanAbs l := by
  unfold pairMass
  rw [sumQ_mul,sumQ_int,sumBand_comm]
  have e : bandSum (fun z => intSum (List.range (2*n-1)) (fun a =>
      bandSum (fun y => (noWrapAt N ((a:Int)-((n-N:Nat):Int)) (wrapShift N (z+y)) : Int)) l)) l =
      bandSum (fun x => bandSum (fun y => absInt (x+y)) l) l := by
    apply band_congr
    intro x hx hx'
    rw [sumBand_comm]
    apply band_congr
    intro y hy hy'
    exact sum_wrap_slices hN hs (x+y) (by omega)
  rw [e]
  have he := congrArg (fun i : Int => (i:Rat)) (band_pair_first_abs l)
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_natCast,Rat.intCast_ofNat] at he
  have hw := width_pos l
  have inv : ((N:Rat)/(width l)^2)*(width l)^2 = N := Rat.div_mul_cancel (by have := widthSquare l; grind only)
  have inv' : meanAbs l *width l = (l:Rat)*((l:Rat)+1) := Rat.div_mul_cancel (by grind only)
  have cancel {a b c : Rat} (hc : 0<c) (eqn : a*c=b*c) : a=b :=
    Rat.le_antisymm (Rat.le_of_mul_le_mul_right (eqn ▸ Rat.le_refl) hc)
      (Rat.le_of_mul_le_mul_right (eqn ▸ Rat.le_refl) hc)
  apply cancel (widthSquare l)
  calc
    _ = (N:Rat)*(3*(bandSum (fun x => bandSum (fun y => absInt (x+y)) l) l : Rat)) := by
      rw [←inv]; grind only
    _ = _ := congrArg (fun q : Rat => (N:Rat)*q) he
    _ = _ := by unfold width at *; grind only



private theorem single_add (N l : Nat) (f g : Int→Nat) :
    singleMass N l (fun z => f z+g z) = singleMass N l f+singleMass N l g := by
  simp only [singleMass,Int.natCast_add,band_add,Rat.intCast_add,Rat.mul_add]

private theorem pair_add (N l : Nat) (f g : Int→Nat) :
    pairMass N l (fun z => f z+g z) = pairMass N l f+pairMass N l g := by
  simp only [pairMass,Int.natCast_add,band_add,Rat.intCast_add,Rat.mul_add]

private theorem single_le (N l : Nat) (f g : Int→Nat) (h : ∀ z, f z≤g z) :
    singleMass N l f ≤ singleMass N l g := by
  have hh := band_mono l (f := fun z => (f z : Int)) (g := fun z => (g z : Int))
    (fun z _ _ => Int.ofNat_le.mpr (h z))
  have hm : (0:Rat) ≤ (N:Rat)/width l := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (width_pos l)))
  exact Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr hh) hm

/-- As in the definition of tau, omit the fixed pairs i=j from the
one-mark kernel. A fixed pair has actual displacement zero. -/
def cyclicDistinctAt (N : Nat) (t z : Int) : Nat :=
  (if z=0 then 0 else noWrapAt N t z) +
  (if wrapShift N z=0 then 0 else noWrapAt N t (wrapShift N z))

private theorem distinct_le_full (N l : Nat) (t : Int) :
    singleMass N l (cyclicDistinctAt N t) ≤ singleMass N l (cyclicAt N t) := by
  apply single_le
  intro z
  simp only [cyclicDistinctAt,cyclicAt]; split <;> split <;> omega

def lineProjected (N l : Nat) (t : Int) (a b v : Rat) : Rat :=
  (a+b-a*b*v)*singleMass N l (cyclicAt N t) + a*b*v*pairMass N l (cyclicAt N t)

def lineOccupied (N l : Nat) (t : Int) (a b : Rat) : Rat :=
  a*b*singleMass N l (cyclicDistinctAt N t)

def lineWrap (N l : Nat) (t : Int) (v : Rat) : Rat :=
  (4-v)*singleMass N l (fun z => noWrapAt N t (wrapShift N z))+
      v*pairMass N l (fun z => noWrapAt N t (wrapShift N z))

/-- Uniform K≥0,J≥0 and the kernel's lower coefficient give U≥a. -/
theorem occupied_le_projected {N l : Nat} (t : Int) {a b v : Rat} (ha : 0≤a ∧ a≤1)
    (hb : 0≤b ∧ b≤1) (hv : 0≤v ∧ v≤1) :
    lineOccupied N l t a b ≤ lineProjected N l t a b v := by
  have hab := Rat.mul_nonneg ha.1 hb.1
  have hb1 := Rat.mul_le_mul_of_nonneg_left hb.2 ha.1
  have ha1 := Rat.mul_le_mul_of_nonneg_right ha.2 hb.1
  have hv1 := Rat.mul_le_mul_of_nonneg_left hv.2 hab
  have coeff : a*b ≤ a+b-a*b*v := by grind only
  have k := singleMass_nonneg N l (cyclicAt N t)
  have j := pairMass_nonneg N l (cyclicAt N t)
  have h1 := Rat.mul_le_mul_of_nonneg_left (distinct_le_full N l t) hab
  have h2 := Rat.mul_le_mul_of_nonneg_right coeff k
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg hab hv.1) j
  unfold lineOccupied lineProjected; grind only

theorem line_projection_bound {N l : Nat} (t : Int) {H a b v : Rat} (hH : 0≤H)
    (hL : (N:Rat)≤H*width l) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hv : 0≤v ∧ v≤1) :
    lineProjected N l t a b v+2*lineOccupied N l t a b ≤
      2*(N:Rat)+2*H+lineWrap N l t v := by
  let f := noWrapAt N t
  let g := fun z => noWrapAt N t (wrapShift N z)
  let K := singleMass N l (cyclicAt N t)
  let J := pairMass N l (cyclicAt N t)
  have kpos : 0≤K := singleMass_nonneg _ _ _
  have jpos : 0≤J := pairMass_nonneg _ _ _
  have hab := Rat.mul_nonneg ha.1 hb.1
  have h1 := Rat.mul_le_mul_of_nonneg_left hb.2 ha.1
  have hab1 : a*b≤1 := by grind only
  have cv : 0≤2-v := by grind only
  have h2 := Rat.mul_le_mul_of_nonneg_right hab1 cv
  have ck : a+b-a*b*v+2*(a*b) ≤ 4-v := by grind only
  have cj : a*b*v ≤ v := by have := Rat.mul_le_mul_of_nonneg_right hab1 hv.1; grind only
  have d := Rat.mul_le_mul_of_nonneg_left (distinct_le_full N l t) hab
  have pk := Rat.mul_le_mul_of_nonneg_right ck kpos
  have pj := Rat.mul_le_mul_of_nonneg_right cj jpos
  have nk := (normalized_noWrap N l t H hH hL).1
  have nj := (normalized_noWrap N l t H hH hL).2
  have wk := Rat.mul_le_mul_of_nonneg_left nk (show 0≤4-v by grind only)
  have wj := Rat.mul_le_mul_of_nonneg_left nj hv.1
  have d1 : K = singleMass N l f + singleMass N l g := single_add N l f g
  have d2 : J = pairMass N l f + pairMass N l g := pair_add N l f g
  change a*b*singleMass N l (cyclicDistinctAt N t) ≤ a*b*K at d
  change (a+b-a*b*v)*K + a*b*v*J + 2*(a*b*singleMass N l (cyclicDistinctAt N t)) ≤ _
  calc
    _ ≤ (4-v)*K+v*J := by grind only
    _ ≤ _ := by
      change (4-v)*K+v*J ≤ 2*(N:Rat)+2*H+((4-v)*singleMass N l g+v*pairMass N l g)
      change (4-v)*(2*singleMass N l f) ≤ _ at wk
      change v*(2*pairMass N l f) ≤ _ at wj
      rw [d1,d2]
      grind only

/-- Uniform elementary mean bound containing the additive quarter from §4.1. -/
theorem meanAbs_bound (N l : Nat) (H : Rat) (hH : 0≤H) (hl : (l:Rat)*H≤(N:Rat)) :
    4*H*meanAbs l ≤ 2*(N:Rat)+H := by
  have hw := width_pos l
  have norm : meanAbs l *width l=(l:Rat)*((l:Rat)+1) := Rat.div_mul_cancel (by grind only)
  have pol : 4*((l:Rat)*((l:Rat)+1)) ≤ (2*(l:Rat)+1)*width l := by unfold width; grind only
  have weight := Rat.mul_le_mul_of_nonneg_left pol hH
  have step := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt hw)
  apply Rat.le_of_mul_le_mul_right _ hw
  calc
    _ = H*(4*((l:Rat)*((l:Rat)+1))) := by rw [←norm]; grind only
    _ ≤ _ := weight
    _ ≤ _ := by grind only

theorem line_wrap_sum {N n l : Nat} (hN : 0<N) (hn : N≤n) (hl : 2*l≤N) (v : Rat) :
    3*sumQ (List.range (2*n-1)) (fun s => lineWrap N l ((s:Int)-((n-N:Nat):Int)) v) =
      (12+v)*(N:Rat)*meanAbs l := by
  simp only [lineWrap,sumQ_add,sumQ_mul]
  rw [single_wrap_sum hN hn (by omega)]
  have he := pair_wrap_sum hN hn hl
  grind only

/-- Linewise form of the contribution to the projection constant. The
normalization is cleared to keep the endpoint and bandwidth corrections exact. -/
theorem weighted_wrap_bound {N n l : Nat} (hN : 0<N) (hn : N≤n) (hl : 2*l≤N)
    (H v : Rat) (hH : 0≤H) (hc : (l:Rat)*H≤(N:Rat)) (hv : v*(n:Rat)=N) (hv' : 0≤v ∧ v≤1) :
    6*(n:Rat)*H*sumQ (List.range (2*n-1)) (fun s => lineWrap N l ((s:Int)-((n-N:Nat):Int)) v) ≤
       12*(n:Rat)*(N:Rat)^2+(N:Rat)^3+7*H*(n:Rat)*(N:Rat) := by
  have vpos : 0≤12+v := by grind only
  have np : 0≤(n:Rat) := Rat.natCast_nonneg
  have sizep : 0≤(N:Rat) := Rat.natCast_nonneg
  have eqn := line_wrap_sum hN hn hl v
  have q := meanAbs_bound N l H hH hc
  have t := Rat.mul_le_mul_of_nonneg_left q (Rat.mul_nonneg (Rat.mul_nonneg np vpos) sizep)
  have nhp := Rat.mul_nonneg (Rat.mul_nonneg hH np) sizep
  have cn := Rat.mul_le_mul_of_nonneg_right hv'.2 nhp
  have ident := congrArg (fun x : Rat => 4*(n:Rat)*H*x) eqn
  have id2 := congrArg (fun x : Rat => 2*x*(N:Rat)^2) hv
  have bound : 2*(6*(n:Rat)*H*sumQ (List.range (2*n-1)) (fun s => lineWrap N l ((s:Int)-((n-N:Nat):Int)) v)) ≤
      2*(12*(n:Rat)*(N:Rat)^2+(N:Rat)^3+7*H*(n:Rat)*(N:Rat)) := by grind only
  grind only


/-- Half bandwidth of the interval kernel for rational H. -/
def halfBand (N : Nat) (H : Rat) : Nat := ((N:Rat)/H).floor.toNat

theorem halfBand_spec (N : Nat) (H : Rat) (hH : 2≤H) :
    2*halfBand N H ≤ N ∧ (halfBand N H : Rat)*H≤(N:Rat) ∧ (N:Rat)≤H*width (halfBand N H) := by
  have hp : 0<H := by grind only
  let x := (N:Rat)/H
  have hx : 0≤x := by
    dsimp [x]; rw [Rat.div_def]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  have hi : 0≤x.floor := Rat.le_floor_iff.mpr hx
  have hcast : (halfBand N H : Int)=x.floor := by unfold halfBand; dsimp [x] at *; omega
  have hrat : (halfBand N H : Rat)=(x.floor : Rat) := congrArg (fun k : Int => (k:Rat)) hcast
  have h0 := Rat.floor_le x
  have h1 := Rat.lt_floor_add_one x
  have hl : (halfBand N H : Rat)≤x := by rw [hrat]; exact h0
  have hu : x≤(halfBand N H : Rat)+1 := by rw [hrat]; grind only
  have hmul := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt hp)
  have he : x*H=N := Rat.div_mul_cancel (by grind only)
  rw [he] at hmul
  have hn : 0≤(halfBand N H : Rat) := Rat.natCast_nonneg
  have le := Rat.mul_le_mul_of_nonneg_left hH hn
  have k : (2*(halfBand N H):Nat) ≤ N := by
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]; grind only
  have top := Rat.mul_le_mul_of_nonneg_right hu (Rat.le_of_lt hp)
  have hnH := Rat.mul_nonneg hn (Rat.le_of_lt hp)
  refine ⟨k,hmul,?_⟩
  unfold width; grind only

private theorem sumQ_const {α : Type} (xs : List α) (c : Rat) :
    sumQ xs (fun _ => c) = (xs.length : Rat)*c := by
  induction xs with
  | nil => simp [sumQ,Rat.zero_mul]
  | cons x xs ih => simp only [sumQ,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at *; grind only

private theorem sumQ_nonneg {α : Type} (xs : List α) (f : α→Rat) (h : ∀x∈xs,0≤f x) : 0≤sumQ xs f := by
  have b := sumQ_le xs (fun _=>0) f h
  rw [sumQ_const,Rat.mul_zero] at b; exact b

private theorem scale_zero (N l : Nat) (t : Int) (v : Rat) (h : N=0) :
    lineWrap N l t v =0 := by
  subst N; unfold lineWrap singleMass pairMass
  simp [Rat.div_def,Rat.zero_mul,Rat.mul_zero,Rat.zero_add]

private theorem weight_wrap_nonneg (N l : Nat) (t : Int) (v : Rat) (hv : 0≤v ∧ v≤1) :
    0≤lineWrap N l t v := by
  have a := Rat.mul_nonneg (show 0≤4-v by grind only) (singleMass_nonneg N l (fun z=> noWrapAt N t (wrapShift N z)))
  have b := Rat.mul_nonneg hv.1 (pairMass_nonneg N l (fun z=> noWrapAt N t (wrapShift N z)))
  unfold lineWrap; grind only

private theorem density_on_line {N n : Nat} (hn : 0<n) (hle : N≤n) :
    let v := (N:Rat)/(n:Rat)
    v*(n:Rat)=N ∧ 0≤v ∧ v≤1 := by
  have np : 0<(n:Rat) := Rat.natCast_lt_natCast.mpr hn
  have e : ((N:Rat)/(n:Rat))*(n:Rat)=N := Rat.div_mul_cancel (by grind only)
  refine ⟨e,?_,?_⟩
  · dsimp; rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr np))
  · apply Rat.le_of_mul_le_mul_right _ np
    have b := Rat.natCast_le_natCast.mpr hle
    rw [e,Rat.one_mul]; exact b

def lineCost (n N : Nat) : Rat := 12*(n:Rat)*(N:Rat)^2+(N:Rat)^3

def dirRaw (ns : List Nat) (n s : Nat) (a b H : Rat) : Rat :=
  sumQ ns (fun N => let l := halfBand N H
    let t := (s:Int)-((n-N:Nat):Int)
    lineProjected N l t a b ((N:Rat)/(n:Rat))+2*lineOccupied N l t a b)

/-- Positive excess before division by 2n³. -/
def dirExcess (ns : List Nat) (n : Nat) (a b H : Rat) : Rat :=
  sumQ (List.range (2*n-1)) (fun s => max (dirRaw ns n s a b H-2*(n:Rat)^2) 0)

private theorem rat_pos_le {x y : Rat} (h : x≤y) (hy : 0≤y) : max x 0≤y := by
  rw [Rat.max_def]; split <;> assumption

/-- Weighted projection loss on one direction of length spectrum ns.
The spectrum has total length n² and at most 3n entries, including any
padded zero-length boundary lines. -/
theorem dir_excess_bound (ns : List Nat) {n : Nat} (hn : 0<n)
    (lengths : ∀ N∈ns, N≤n) (hNum : ns.length≤3*n)
    (hTotal : sumQ ns (fun N => (N:Rat)) = (n:Rat)^2)
    {a b H : Rat} (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hH : 2≤H) :
    6*(n:Rat)*H*dirExcess ns n a b H ≤ sumQ ns (lineCost n)+79*H^2*(n:Rat)^3 := by
  let labels := List.range (2*n-1)
  let wrap := fun (s N : Nat) => lineWrap N (halfBand N H) ((s:Int)-((n-N:Nat):Int)) ((N:Rat)/(n:Rat))
  let tot := fun s => sumQ ns (wrap s)
  have Hpos : 0≤H := by grind only
  have np : 0≤(n:Rat) := Rat.natCast_nonneg
  have scale : 0≤6*(n:Rat)*H := Rat.mul_nonneg (by grind only) Hpos
  have upper (s : Nat) : max (dirRaw ns n s a b H-2*(n:Rat)^2) 0 ≤ 2*H*(ns.length:Rat)+tot s := by
    have h := sumQ_le ns (fun N => let l := halfBand N H
      let t := (s:Int)-((n-N:Nat):Int)
      lineProjected N l t a b ((N:Rat)/(n:Rat))+2*lineOccupied N l t a b)
      (fun N => 2*(N:Rat)+2*H+wrap s N)
      (fun N hN => line_projection_bound _ Hpos (halfBand_spec N H hH).2.2 ha hb (density_on_line hn (lengths N hN)).2)
    change dirRaw ns n s a b H ≤ _ at h
    rw [sumQ_add,sumQ_add,sumQ_mul,sumQ_const,hTotal] at h
    have pos := sumQ_nonneg ns (wrap s) (fun N hN =>
      weight_wrap_nonneg _ _ _ _ (density_on_line hn (lengths N hN)).2)
    have aux := Rat.mul_nonneg Hpos (Rat.natCast_nonneg (a := ns.length))
    apply rat_pos_le <;> dsimp [tot] <;> grind only
  have pointwise := sumQ_le labels _ _ (fun s _ => upper s)
  change dirExcess ns n a b H ≤ _ at pointwise
  rw [sumQ_add,sumQ_const] at pointwise
  have per (N : Nat) (hN : N∈ns) : 6*(n:Rat)*H*sumQ labels (fun s => wrap s N) ≤
      lineCost n N + (7*H*(n:Rat))*(N:Rat) := by
    by_cases hz : N=0
    · subst N
      have he : sumQ labels (fun s => wrap s 0)=0 := by
        calc
          _ = sumQ labels (fun _ => 0) := sumQ_eq _ _ _ (fun s _=>scale_zero _ _ _ _ rfl)
          _ = 0 := by rw [sumQ_const,Rat.mul_zero]
      rw [he]; unfold lineCost; grind only
    · exact weighted_wrap_bound (by omega) (lengths N hN) (halfBand_spec N H hH).1 H _
        Hpos (halfBand_spec N H hH).2.1 (density_on_line hn (lengths N hN)).1 (density_on_line hn (lengths N hN)).2
  have wrapB := sumQ_le ns _ _ per
  rw [sumQ_mul,sumQ_add,sumQ_mul,hTotal] at wrapB
  have exch : sumQ labels tot = sumQ ns (fun N => sumQ labels (fun s => wrap s N)) := sumQ_fubini labels ns wrap
  rw [exch] at pointwise
  have hbig := Rat.mul_le_mul_of_nonneg_left pointwise scale
  let L : Rat := (labels.length : Rat)
  let D : Rat := (ns.length : Rat)
  have nL : L ≤ 2*(n:Rat) := by
    have t : labels.length≤2*n := by dsimp [labels]; simp
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr t
  have nD : D ≤ 3*(n:Rat) := by simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hNum
  have DL : D*L ≤ (3*(n:Rat))*(2*(n:Rat)) := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right nD (Rat.natCast_nonneg (a := labels.length)))
    (Rat.mul_le_mul_of_nonneg_left nL (by grind only))
  have p3 := Rat.mul_nonneg (Rat.mul_nonneg np np) np
  have Hsq : H ≤ H*H := by
    have h := Rat.mul_le_mul_of_nonneg_right (show 1≤H by grind only) Hpos; grind only
  have Hsq' := Rat.mul_le_mul_of_nonneg_right Hsq p3
  have rate := Rat.mul_le_mul_of_nonneg_left DL (Rat.mul_nonneg (show (0:Rat)≤12 by grind only) (Rat.mul_nonneg np (Rat.mul_nonneg Hpos Hpos)))
  change 6*(n:Rat)*H*dirExcess ns n a b H ≤ 6*(n:Rat)*H*(L*(2*H*D)+_) at hbig
  grind only



/-- In the diagonal case the range contributes harmless boundary lines of
length zero; all kernel masses on them vanish. -/
def spectrum (n : Nat) : Bool → List Nat
  | false => List.replicate n n
  | true => List.range n ++ [n] ++ List.range n

private theorem intSum_append {α : Type} (xs ys : List α) (f : α→Int) :
    intSum (xs++ys) f = intSum xs f + intSum ys f := by
  induction xs with
  | nil => simp [intSum]
  | cons x xs ih => simp only [List.cons_append,intSum,List.map_cons,List.sum_cons] at *; omega

private theorem intSum_range (f : Int→Int) (n : Nat) :
    intSum (List.range n) (fun i => f (i:Int)) = prefixSum f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,intSum_append,ih]; simp [intSum,prefixSum]

private theorem diag_first (n : Nat) : diagonalMoment n 1=(n:Int)^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [diagonalMoment,prefixSum,Int.natCast_succ,Int.pow_one] at ih ⊢
    grind only

private theorem spectrum_bounds (n : Nat) (hn : 0<n) (d : Bool) :
    (∀ N∈spectrum n d, N≤n) ∧ (spectrum n d).length ≤ 3*n := by
  cases d with
  | false =>
    constructor
    · intro N h
      have he : N=n := (List.mem_replicate.mp h).2
      omega
    · simp [spectrum]; omega
  | true =>
    constructor
    · intro N h
      simp only [spectrum,List.mem_append,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · simp [spectrum]; omega

private theorem shape_moment (n d : Nat) :
    sumQ (spectrum n true) (fun N => (N:Rat)^d) = (diagonalMoment n d : Rat) := by
  have ei : intSum (spectrum n true) (fun N => (N:Int)^d) = diagonalMoment n d := by
    unfold spectrum
    rw [intSum_append,intSum_append]
    have h1 := intSum_range (fun z => z^d) n
    simp only at h1
    rw [h1]; simp [intSum,diagonalMoment]; omega
  have ecast := congrArg (fun i:Int => (i:Rat)) ei
  dsimp only at ecast
  rw [←sumQ_int] at ecast
  simpa only [Rat.intCast_pow,Rat.intCast_natCast] using ecast

private theorem sumQ_replicate {α : Type} (n : Nat) (x : α) (f : α→Rat) :
    sumQ (List.replicate n x) f=(n:Rat)*f x := by
  induction n with
  | zero => simp [sumQ,Rat.zero_mul]
  | succ n ih =>
    simp only [List.replicate_succ,sumQ,List.map_cons,List.sum_cons,Rat.natCast_add,Rat.natCast_ofNat] at *
    grind only

private theorem spectrum_total (n : Nat) (d : Bool) :
    sumQ (spectrum n d) (fun N => (N:Rat)) = (n:Rat)^2 := by
  cases d with
  | false => rw [spectrum,sumQ_replicate]; grind
  | true =>
    have he := shape_moment n 1
    rw [diag_first] at he
    simpa only [Rat.pow_one,Rat.intCast_pow,Rat.intCast_natCast] using he

private theorem shape_cost (n : Nat) :
    2*sumQ (spectrum n false) (lineCost n) + 2*sumQ (spectrum n true) (lineCost n) =
      43*(n:Rat)^4+9*(n:Rat)^2 := by
  have e := congrArg (fun z:Int => (z:Rat)) (four_direction_coefficient n)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,Rat.intCast_natCast] at e
  unfold lineCost
  rw [show spectrum n false = List.replicate n n from rfl,sumQ_replicate,sumQ_add,sumQ_mul,shape_moment,shape_moment]
  grind only

def tau (n s : Nat) (d : Bool) (H : Rat) : Rat :=
    sumQ (spectrum n d) (fun N => singleMass N (halfBand N H)
      (cyclicDistinctAt N ((s:Int)-((n-N:Nat):Int)))) / (n:Rat)^2

def U (n s : Nat) (d : Bool) (a b H : Rat) : Rat :=
    sumQ (spectrum n d) (fun N => lineProjected N (halfBand N H)
      ((s:Int)-((n-N:Nat):Int)) a b ((N:Rat)/(n:Rat))) / (n:Rat)^2

private theorem div_le_same {a b c : Rat} (p : 0<c) (h : a≤b) : a/c ≤ b/c := by
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (by grind only),Rat.div_mul_cancel (by grind only)]
  exact h

theorem projection_pointwise {n : Nat} (hn : 0<n) (s : Nat) (d : Bool) {a b H : Rat}
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hH : 2≤H) :
    tau n s d H ≤ 1+3*H/(n:Rat) ∧ a*b*tau n s d H ≤ U n s d a b H := by
  have np : 0<(n:Rat) := Rat.natCast_lt_natCast.mpr hn
  have wp : 0<(n:Rat)^2 := Rat.pow_pos np
  have Hpos : 0≤H := by grind only
  obtain ⟨valid,card⟩ := spectrum_bounds n hn d
  let ns := spectrum n d
  let z := fun N : Nat => (s:Int)-((n-N:Nat):Int)
  let K := fun N : Nat => singleMass N (halfBand N H) (cyclicDistinctAt N (z N))
  have Kest := sumQ_le ns K (fun N => (N:Rat)+H) (by
    intro N _
    exact Rat.le_trans (distinct_le_full N _ _) (normalized_cyclic N _ _ _ (halfBand_spec N H hH).2.2))
  rw [sumQ_add,sumQ_const,spectrum_total] at Kest
  have count := Rat.natCast_le_natCast.mpr card
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at count
  have countH := Rat.mul_le_mul_of_nonneg_right count Hpos
  have tnorm : tau n s d H*(n:Rat)^2 = sumQ ns K := Rat.div_mul_cancel (by grind only)
  have hnorm : (3*H/(n:Rat))*(n:Rat)=3*H := Rat.div_mul_cancel (by grind only)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ wp
    rw [tnorm]
    change (ns.length:Rat)*H ≤ _ at countH
    have h1 := congrArg (fun x:Rat => x*(n:Rat)) hnorm
    grind only
  · let proj := fun N : Nat => lineProjected N (halfBand N H) (z N) a b ((N:Rat)/(n:Rat))
    have m := sumQ_le ns (fun N => a*b*K N) proj (fun N hN =>
      occupied_le_projected _ ha hb (density_on_line hn (valid N hN)).2)
    rw [sumQ_mul] at m
    have unorm : U n s d a b H*(n:Rat)^2 = sumQ ns proj := Rat.div_mul_cancel (by grind only)
    apply Rat.le_of_mul_le_mul_right _ wp
    rw [Rat.mul_assoc,tnorm,unorm]
    exact m

/-- The four special directions occur in two pairs with identical length
spectra. This is exactly their clipped projection sum, clearing the
normalization in each summand before taking its positive part. -/
def projectionLoss (n : Nat) (a b H : Rat) : Rat :=
  (2*dirExcess (spectrum n false) n a b H+2*dirExcess (spectrum n true) n a b H)/(2*(n:Rat)^3)

theorem projection_defect {n : Nat} (hn : 0<n) {a b H : Rat}
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hH : 2≤H) :
    projectionLoss n a b H ≤ 43/(12*H)+28*H/(n:Rat) := by
  have each (d : Bool) := dir_excess_bound (spectrum n d) hn (spectrum_bounds n hn d).1
      (spectrum_bounds n hn d).2 (spectrum_total n d) ha hb hH
  have t0 := each false
  have t1 := each true
  have shape := shape_cost n
  have big : 6*(n:Rat)*H*(2*dirExcess (spectrum n false) n a b H+
      2*dirExcess (spectrum n true) n a b H) ≤
      43*(n:Rat)^4+9*(n:Rat)^2+316*H^2*(n:Rat)^3 := by grind only
  let m : Rat := (n:Rat)
  have np : 0<m := Rat.natCast_lt_natCast.mpr hn
  have no : 1≤m := Rat.natCast_le_natCast.mpr (show 1≤n by omega)
  have np2 : 0<m^2 := Rat.pow_pos np
  have np3 : 0<m^3 := Rat.pow_pos np
  have np4 : 0<m^4 := Rat.pow_pos np
  have Hp : 0<H := by grind only
  have Hsq : 1≤H^2 := by
    have h := Rat.mul_le_mul_of_nonneg_right (show 1≤H by grind only) (Rat.le_of_lt Hp)
    grind only
  have err1 := Rat.mul_le_mul_of_nonneg_left no (Rat.le_of_lt np2)
  have err2 := Rat.mul_le_mul_of_nonneg_right Hsq (Rat.le_of_lt np3)
  have p : 0<12*H*m^4 := Rat.mul_pos (Rat.mul_pos (by grind only) Hp) np4
  have norm : projectionLoss n a b H*(2*m^3) =
      2*dirExcess (spectrum n false) n a b H+2*dirExcess (spectrum n true) n a b H :=
    Rat.div_mul_cancel (by grind only)
  have c1 : (43/(12*H))*(12*H)=43 := Rat.div_mul_cancel (by grind only)
  have c2 : (28*H/m)*m = 28*H := Rat.div_mul_cancel (by grind only)
  apply Rat.le_of_mul_le_mul_right _ p
  change projectionLoss n a b H * (12*H*m^4) ≤ (43/(12*H)+28*H/m)*(12*H*m^4)
  have e1 := congrArg (fun y:Rat => y*m^4) c1
  have e2 := congrArg (fun y:Rat => y*(12*H*m^3)) c2
  have e3 := congrArg (fun y:Rat => (6*m*H)*y) norm
  change 6*m*H*_ ≤ 43*m^4+9*m^2+316*H^2*m^3 at big
  grind only



/-- The unscaled sum of positive excesses over the geometric labels in a
single direction, in the notation of equation (4.3). -/
def normalizedDirection (n : Nat) (d : Bool) (a b H : Rat) : Rat :=
  ((List.range (2*n-1)).map (fun s =>
    max (U n s d a b H+2*(a*b*tau n s d H)-2) 0)).sum

private theorem max_scale (x c : Rat) (hc : 0≤c) : max (x*c) 0 = max x 0*c := by
  rw [Rat.max_def,Rat.max_def]
  by_cases h : x≤0
  · have s := Rat.mul_le_mul_of_nonneg_right h hc
    simp only [h,if_true,Rat.zero_mul] at *
    simp [s]
  · have hx : 0≤x := by grind only
    have s := Rat.mul_nonneg hx hc
    split <;> grind only

theorem dir_excess_normalization {n : Nat} (hn : 0<n) (d : Bool) (a b H : Rat) :
    dirExcess (spectrum n d) n a b H = (n:Rat)^2 * normalizedDirection n d a b H := by
  let ns := spectrum n d
  have np : 0<(n:Rat) := Rat.natCast_lt_natCast.mpr hn
  have sq := Rat.pow_pos (n := 2) np
  change sumQ _ _ = (n:Rat)^2*sumQ _ _
  rw [←sumQ_mul]
  apply sumQ_eq
  intro s _
  let t := fun N : Nat => (s:Int)-((n-N:Nat):Int)
  let f := fun N : Nat => singleMass N (halfBand N H) (cyclicDistinctAt N (t N))
  let g := fun N : Nat => lineProjected N (halfBand N H) (t N) a b ((N:Rat)/(n:Rat))
  have h₁ : U n s d a b H*(n:Rat)^2=sumQ ns g := Rat.div_mul_cancel (by grind only)
  have h₂ : tau n s d H*(n:Rat)^2=sumQ ns f := Rat.div_mul_cancel (by grind only)
  have he : dirRaw ns n s a b H = sumQ ns g + 2*(a*b)*sumQ ns f := by
    change sumQ ns (fun N => g N + 2*(a*b*f N))=_
    rw [sumQ_add,sumQ_mul,sumQ_mul]
    grind only
  have raw : dirRaw ns n s a b H-2*(n:Rat)^2 =
      (U n s d a b H+2*(a*b*tau n s d H)-2)*(n:Rat)^2 := by
    rw [he,←h₁,←h₂]
    grind only
  change max (dirRaw ns n s a b H-2*(n:Rat)^2) 0 = _
  rw [raw,max_scale _ _ (Rat.le_of_lt sq),Rat.mul_comm]

/-- Lemma 4.1 in the manuscript's normalization. The two straight
directions share one spectrum, and the two diagonal directions share
the other. The three inequalities hold for all positive side lengths. -/
theorem projection_lemma {n : Nat} (hn : 0<n) {a b H : Rat}
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hH : 2≤H) :
    (∀ (s : Nat) (d : Bool), tau n s d H ≤ 1+3*H/(n:Rat) ∧
      a*b*tau n s d H ≤ U n s d a b H) ∧
    (2*normalizedDirection n false a b H + 2*normalizedDirection n true a b H)/(2*(n:Rat)) ≤
      43/(12*H)+28*H/(n:Rat) := by
  refine ⟨fun s d => projection_pointwise hn s d ha hb hH,?_⟩
  have p := projection_defect hn ha hb hH
  have np : 0<(n:Rat) := Rat.natCast_lt_natCast.mpr hn
  have np3 := Rat.pow_pos (n := 3) np
  have n2 := Rat.pow_pos (n := 2) np
  let S := 2*normalizedDirection n false a b H + 2*normalizedDirection n true a b H
  have norm : projectionLoss n a b H*(2*(n:Rat)^3) =
      2*dirExcess (spectrum n false) n a b H+2*dirExcess (spectrum n true) n a b H :=
    Rat.div_mul_cancel (by grind only)
  rw [dir_excess_normalization hn,dir_excess_normalization hn] at norm
  have clear : S/(2*(n:Rat))*(2*(n:Rat))=S := Rat.div_mul_cancel (by grind only)
  have c := congrArg (fun x:Rat => x*(n:Rat)^2) clear
  have scale : 0<2*(n:Rat)^3 := by grind only
  change S/(2*(n:Rat)) ≤ _
  apply Rat.le_trans (b := projectionLoss n a b H) _ p
  apply Rat.le_of_mul_le_mul_right _ scale
  dsimp [S] at *
  grind only


private theorem band_atom (l : Nat) (t : Int) :
    bandSum (fun z => if z=t then (1:Int) else 0) l = if t.natAbs ≤ l then 1 else 0 := by
  induction l with
  | zero => simp only [bandSum]; split <;> split <;> omega
  | succ l ih =>
    rw [bandSum,ih]
    split <;> split <;> split <;> split <;> omega

/-- Literal modular interval indicator, with no endpoint double counting.
The strict separation 2l<N holds for the paper's H>8 and every nonempty
line, and it is the exact hypothesis needed here. -/
theorem literal_kernel_indicator {N l : Nat} (hband : 2*l<N) {i j : Nat} (hi : i<N) (hj : j<N) :
    bandSum (fun z => if (N:Int) ∣ (i:Int)-(j:Int)-z then 1 else 0) l =
      if min ((i:Int)-(j:Int)).natAbs (N-((i:Int)-(j:Int)).natAbs) ≤ l then 1 else 0 := by
  let v := (i:Int)-(j:Int)
  have vi : -(N:Int)<v ∧ v<(N:Int) := by dsimp [v]; omega
  have r : (wrapShift N v).natAbs = N-v.natAbs := by unfold wrapShift; split <;> omega
  have dv : (N:Int) ∣ v-wrapShift N v := by
    unfold wrapShift
    split
    · exact ⟨-1,by grind only⟩
    · exact ⟨1,by grind only⟩
  have unq {u z : Int} (hu : u.natAbs≤l) (hz : z.natAbs≤l)
      (ucon : (N:Int)∣v-u) (zcon : (N:Int)∣v-z) : u=z := by
    have x := Int.dvd_sub zcon ucon
    have he : (v-z)-(v-u)=u-z := by omega
    rw [he] at x
    have z0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs x (by omega)
    omega
  change bandSum (fun z => if (N:Int)∣v-z then 1 else 0) l =
      if min v.natAbs (N-v.natAbs) ≤ l then 1 else 0
  split
  next h =>
    obtain ⟨u,hu,hd⟩ : ∃ u : Int, u.natAbs≤l ∧ (N:Int)∣v-u := by
      by_cases small : v.natAbs≤l
      · exact ⟨v,small,⟨0,by grind only⟩⟩
      · exact ⟨wrapShift N v,by omega,dv⟩
    calc
      _ = bandSum (fun z => if z=u then 1 else 0) l := by
        apply band_congr; intro z h1 h2
        have zlen : z.natAbs≤l := by omega
        by_cases e : z=u
        · rw [e]; simp [hd]
        · have no : ¬(N:Int)∣v-z := fun h=>e (unq zlen hu h hd)
          simp [no,e]
      _ = 1 := by rw [band_atom,if_pos hu]
  next h =>
    calc
      _ = bandSum (fun _ => 0) l := by
        apply band_congr; intro z h1 h2
        have no : ¬(N:Int)∣v-z := by
          intro hz
          have he := (cyclic_differences (N := N) (i := (i:Int)) (j := (j:Int)) (z := z)
            (by omega) (by omega) (by omega) (by omega)).1 hz
          change v=z ∨ v=wrapShift N z at he
          unfold wrapShift at he
          split at he <;> omega
        rw [if_neg no]
      _ = 0 := by rw [band_const,Int.mul_zero]

theorem halfBand_separated (N : Nat) (hN : 0<N) (H : Rat) (hH : 2<H) : 2*halfBand N H < N := by
  have b := (halfBand_spec N H (Rat.le_of_lt hH)).2.1
  by_cases hzero : halfBand N H=0
  · rw [hzero]; omega
  · have hp : (0:Rat)<(halfBand N H : Rat) := Rat.natCast_lt_natCast.mpr (show 0<halfBand N H by omega)
    have strictly := Rat.mul_lt_mul_of_pos_left hH hp
    apply Rat.natCast_lt_natCast.mp
    simp only [Rat.natCast_mul,Rat.natCast_ofNat]
    grind only

/-- Pointwise identification of the one-mark pushforward law with the
paper's K_N indicator after removing the common factor N/(2l+1). -/
theorem manuscript_kernel_indicator (N : Nat) (hN : 0<N) (H : Rat) (hH : 2<H)
    {i j : Nat} (hi : i<N) (hj : j<N) :
    bandSum (fun z => if (N:Int) ∣ (i:Int)-(j:Int)-z then 1 else 0) (halfBand N H) =
      if min ((i:Int)-(j:Int)).natAbs (N-((i:Int)-(j:Int)).natAbs) ≤ halfBand N H then 1 else 0 :=
  literal_kernel_indicator (halfBand_separated N hN H hH) hi hj


/-- Integer indicator that two displacements agree in the cyclic group. -/
def residueIndicator (N : Nat) (z d : Int) : Int := if (N:Int)∣z-d then 1 else 0

def atomNumerator (N l : Nat) (z : Int) : Int := bandSum (residueIndicator N z) l

/-- The exact finite character-free convolution on the N residue classes.
It identifies the pair-displacement counts used above with the manuscript's
J_N kernel after multiplication by the common denominators. -/
theorem cyclic_convolution {N : Nat} (hN : 0<N) (l : Nat) (z : Int) :
    intSum (List.range N) (fun i => atomNumerator N l (i:Int)*atomNumerator N l (z-(i:Int))) =
      bandSum (fun x => bandSum (fun y => residueIndicator N z (x+y)) l) l := by
  have fixed (x y : Int) :
      intSum (List.range N) (fun (i : Nat) => residueIndicator N (i:Int) x*residueIndicator N (z-(i:Int)) y) =
        residueIndicator N z (x+y) := by
    let r := x%(N:Int)
    have hr0 : 0≤r := Int.emod_nonneg _ (by omega)
    have hrN : r<(N:Int) := Int.emod_lt_of_pos _ (by omega)
    have hd : (N:Int)∣r-x := Int.dvd_sub_self_of_emod_eq rfl
    have e : intSum (List.range N) (fun (i : Nat) => residueIndicator N (i:Int) x*residueIndicator N (z-(i:Int)) y) =
        intSum (List.range N) (fun (i : Nat) => if (i:Int)=r then residueIndicator N z (x+y) else 0) := by
      apply intSum_eq; intro i hi
      have hiN := List.mem_range.mp hi
      have unique : (N:Int)∣(i:Int)-x ↔ (i:Int)=r := by
        constructor
        · intro k
          have h := Int.dvd_sub k hd
          have s : ((i:Int)-x)-(r-x)=(i:Int)-r := by omega
          rw [s] at h
          have zz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
          omega
        · intro eqn; rw [eqn]; exact hd
      have congruence (hx : (N:Int)∣(i:Int)-x) :
          ((N:Int) ∣ z-(i:Int)-y) ↔ (N:Int)∣ z-(x+y) := by
        have v : (z-(x+y))-(z-(i:Int)-y)=(i:Int)-x := by omega
        exact (Int.dvd_iff_dvd_of_dvd_sub (v ▸ hx)).symm
      by_cases ri : (i:Int)=r
      · have d := unique.mpr ri
        simp only [residueIndicator,if_pos d,Int.one_mul,if_pos ri,congruence d]
      · have d : ¬(N:Int)∣(i:Int)-x := fun k=>ri (unique.mp k)
        simp only [residueIndicator,if_neg d,Int.zero_mul,if_neg ri]
    rw [e]
    by_cases h : (N:Int)∣ z-(x+y)
    · simp only [residueIndicator,if_pos h]; exact sum_indicator N r ⟨hr0,hrN⟩
    · simp only [residueIndicator,if_neg h,ite_self]; exact sum_zero _
  have prod (i : Nat) :
      atomNumerator N l (i:Int)*atomNumerator N l (z-(i:Int)) =
      bandSum (fun x=>bandSum (fun y=>residueIndicator N (i:Int) x*residueIndicator N (z-(i:Int)) y) l) l := by
    unfold atomNumerator
    calc
      _ = bandSum (fun x=>bandSum (residueIndicator N (z-(i:Int))) l *residueIndicator N (i:Int) x) l := by
        rw [band_mul_left,Int.mul_comm]
      _ = _ := by
        apply band_congr; intro x _ _; rw [band_mul_left,Int.mul_comm]
  rw [intSum_eq _ _ _ (fun i _=>prod i),sumBand_comm]
  apply band_congr; intro x _ _; rw [sumBand_comm]
  apply band_congr; intro y _ _; exact fixed x y

private theorem count_as_intSum {α : Type} (xs : List α) (p : α→Bool) :
    (xs.countP p:Int)=intSum xs (fun x=>if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.countP_cons]
    cases e : p a <;> simp [e,intSum] at * <;> omega

private theorem noWrap_as_sum (N : Nat) (t z : Int) :
    (noWrapAt N t z:Int)=intSum (List.range N) (fun (i : Nat)=>
      if 0≤t-(i:Int) ∧ t-(i:Int)<(N:Int) ∧ (i:Int)-(t-(i:Int))=z then 1 else 0) := by
  unfold noWrapAt; rw [count_as_intSum]; apply intSum_eq; intro i _
  simp only [decide_eq_true_eq]; split <;> split <;> omega

/-- The displacement count coincides with the literal restriction i+j=t
of the matrix of residues, with an optional exclusion of fixed pairs. -/
theorem cyclic_fiber {N : Nat} (hN : 0<N) (t z : Int) (hz : -(N:Int)<z ∧ z<(N:Int)) (dropFixed : Bool) :
    intSum (List.range N) (fun (i : Nat)=>
      if 0≤t-(i:Int) ∧ t-(i:Int)<(N:Int) ∧ (dropFixed=false ∨ (i:Int)≠t-(i:Int))
      then residueIndicator N ((i:Int)-(t-(i:Int))) z else 0) =
      (if dropFixed then (cyclicDistinctAt N t z:Int) else (cyclicAt N t z:Int)) := by
  have single (w : Int) :
      (if dropFixed && decide (w=0) then (0:Int) else (noWrapAt N t w:Int)) =
      intSum (List.range N) (fun (i : Nat)=> if 0≤t-(i:Int) ∧ t-(i:Int)<(N:Int) ∧
        (dropFixed=false ∨ (i:Int)≠t-(i:Int)) ∧ (i:Int)-(t-(i:Int))=w then 1 else 0) := by
    cases dropFixed with
    | false => simpa only [Bool.false_and,Bool.false_eq_true,if_false,true_or,true_and] using noWrap_as_sum N t w
    | true =>
      by_cases hw : w=0
      · subst w; simp only [decide_true,Bool.true_and,if_true]
        symm
        calc
          _ = intSum (List.range N) (fun _ => (0:Int)) := by
            apply intSum_eq; intro i _
            split
            · rename_i h
              obtain ⟨_,_,a,b⟩ := h
              rcases a with e|ne
              · contradiction
              · omega
            · rfl
          _ = 0 := sum_zero N
      · simp only [decide_eq_false hw,Bool.true_and,Bool.false_eq_true,if_false]
        rw [noWrap_as_sum]; apply intSum_eq; intro i _; split <;> split <;> omega
  have expan :
      (if dropFixed then (cyclicDistinctAt N t z:Int) else (cyclicAt N t z:Int)) =
      (if dropFixed && decide (z=0) then (0:Int) else (noWrapAt N t z:Int))+
      (if dropFixed && decide (wrapShift N z=0) then (0:Int) else (noWrapAt N t (wrapShift N z):Int)) := by
    have cast (x : Int) : ((if x=0 then 0 else noWrapAt N t x : Nat):Int)=
        (if x=0 then 0 else (noWrapAt N t x:Int)) := by split <;> rfl
    cases dropFixed
    · simp [cyclicAt]
    · simp only [cyclicDistinctAt,if_true,Bool.true_and,decide_eq_true_eq,Int.natCast_add,cast]
  rw [expan,single,single,←intSum_add]
  apply intSum_eq; intro i hmem
  have ir : 0≤(i:Int) ∧ (i:Int)<(N:Int) := by have hh := List.mem_range.mp hmem; omega
  by_cases valid : 0≤t-(i:Int) ∧ t-(i:Int)<(N:Int) ∧ (dropFixed=false ∨ (i:Int)≠t-(i:Int))
  · have eqn := cyclic_differences hN ir ⟨valid.1,valid.2.1⟩ hz
    have sep : z≠wrapShift N z := by unfold wrapShift; split <;> omega
    simp only [if_pos valid,residueIndicator,eqn]
    by_cases ex : (i:Int)-(t-(i:Int))=z <;> by_cases ew : (i:Int)-(t-(i:Int))=wrapShift N z <;>
      simp [valid.2.1,valid.2.2,ex,ew] <;> omega
  · have bad (w : Int) : ¬(0≤t-(i:Int) ∧ t-(i:Int)<(N:Int) ∧ (dropFixed=false ∨ (i:Int)≠t-(i:Int)) ∧ (i:Int)-(t-(i:Int))=w) := by
      rintro ⟨a,b,c,_⟩; exact valid ⟨a,b,c⟩
    simp only [if_neg valid,if_neg (bad _),Int.zero_add]

private def fiber (N : Nat) (t : Int) (dropFixed : Bool) (k : Int→Int) : Int :=
    intSum (List.range N) (fun (i : Nat)=> if 0≤t-(i:Int) ∧ t-(i:Int)<(N:Int) ∧
      (dropFixed=false ∨ (i:Int)≠t-(i:Int)) then k ((i:Int)-(t-(i:Int))) else 0)

private theorem fiber_band (N l : Nat) (t : Int) (dropFixed : Bool) (g : Int→Int→Int) :
    fiber N t dropFixed (fun z=>bandSum (g z) l)=bandSum (fun x=>fiber N t dropFixed (fun z=>g z x)) l := by
  unfold fiber
  rw [←sumBand_comm]; apply intSum_eq; intro i _
  split
  · congr 1
  · simp [band_const]

/-- Exact slice bridge for the numerator of the single-displacement
kernel, before multiplying by N/(2l+1). -/
theorem atom_fiber {N l : Nat} (hN : 0<N) (hl : l<N) (t : Int) (dropFixed : Bool) :
    fiber N t dropFixed (atomNumerator N l)=bandSum
      (fun x=>if dropFixed then (cyclicDistinctAt N t x:Int) else (cyclicAt N t x:Int)) l := by
  unfold atomNumerator; rw [fiber_band]; apply band_congr; intro x hx hy
  exact cyclic_fiber hN t x (by omega) dropFixed

/-- Exact slice bridge for the convolution appearing in J_N, after
clearing N and (2l+1)^2. The same statement supports both diagonal rules. -/
theorem convolution_fiber {N l : Nat} (hN : 0<N) (hl : 2*l<N) (t : Int) (dropFixed : Bool) :
    fiber N t dropFixed (fun z=>intSum (List.range N) (fun (i : Nat)=>atomNumerator N l (i:Int)*atomNumerator N l (z-(i:Int)))) =
    bandSum (fun x=>bandSum (fun y=>if dropFixed then (cyclicDistinctAt N t (x+y):Int) else (cyclicAt N t (x+y):Int)) l) l := by
  simp only [cyclic_convolution hN]; rw [fiber_band]; apply band_congr; intro x x₁ x₂
  rw [fiber_band]; apply band_congr; intro y y₁ y₂
  exact cyclic_fiber hN t (x+y) (by omega) dropFixed

/-- The rational value of the manuscript's special-line kernel. -/
def Kline (N l : Nat) (z : Int) : Rat := ((N:Rat)/width l)*(atomNumerator N l z:Rat)

private theorem residue_row {N : Nat} (hn : 0<N) (z x : Int) :
    intSum (List.range N) (fun (i : Nat)=>residueIndicator N (z-(i:Int)) x)=1 := by
  let r := (z-x)%(N:Int)
  have r0 : 0≤r := Int.emod_nonneg _ (by omega)
  have rN : r<(N:Int) := Int.emod_lt_of_pos _ (by omega)
  have hd : (N:Int)∣r-(z-x) := Int.dvd_sub_self_of_emod_eq rfl
  rw [←sum_indicator N r ⟨r0,rN⟩]
  apply intSum_eq; intro i hi; have b := List.mem_range.mp hi
  unfold residueIndicator
  have e : (N:Int)∣z-(i:Int)-x ↔ (i:Int)=r := by
    constructor
    · intro k
      have v := Int.dvd_add k hd
      have t : z-(i:Int)-x+(r-(z-x))=r-(i:Int) := by omega
      rw [t] at v
      have j := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs v (by omega); omega
    · intro eq; rw [eq]
      have q : z-r-x= -(r-(z-x)) := by omega
      rw [q]; exact Int.dvd_neg.mpr hd
  simp only [e]

/-- Each entire row over the integer line ranks sums to the line length. -/
theorem kernel_row_sum {N : Nat} (hn : 0<N) (l : Nat) (z : Int) :
    sumQ (List.range N) (fun (i : Nat)=>Kline N l (z-(i:Int)))=(N:Rat) := by
  have atom : intSum (List.range N) (fun (i : Nat)=>atomNumerator N l (z-(i:Int)))=2*(l:Int)+1 := by
    unfold atomNumerator; rw [sumBand_comm]
    rw [band_congr l (f:=fun x=>intSum (List.range N) (fun (i : Nat)=>residueIndicator N (z-(i:Int)) x)) (g:=fun _=>1)
      (fun x _ _=>residue_row hn z x),band_const]; omega
  unfold Kline; rw [sumQ_mul,sumQ_int,atom]
  have e : (((2*(l:Int)+1:Int):Rat))=width l := by simp [width,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast]
  rw [e,Rat.div_mul_cancel (show width l≠0 by have := width_pos l; grind only)]

theorem kernel_range {N : Nat} (hn : 0<N) {H : Rat} (hh : 2<H) {i j : Nat} (hi : i<N) (hj : j<N) :
    0≤Kline N (halfBand N H) ((i:Int)-(j:Int)) ∧ Kline N (halfBand N H) ((i:Int)-(j:Int))≤H := by
  unfold Kline atomNumerator residueIndicator
  rw [manuscript_kernel_indicator N hn H hh hi hj]
  have spec := (halfBand_spec N H (Rat.le_of_lt hh)).2.2
  have pos := width_pos (halfBand N H)
  have cap : (N:Rat)/width (halfBand N H)≤H := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rwa [Rat.div_mul_cancel (by grind only)]
  have low : 0≤(N:Rat)/width (halfBand N H) := by rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  split <;> simp <;> grind only

/-- Removing the rank of the root from the linear-factor proxy costs
exactly its diagonal kernel value minus one. This correction is always
nonpositive, with absolute value at most mu*H for H>2. -/
theorem free_factor_on_line {N : Nat} (hn : 0<N) {H mu : Rat} (hh : 2<H) (hm : 0≤mu)
    {z : Nat} (hz : z<N) :
    let l := halfBand N H
    let v := 1+mu*sumQ (List.range N) (fun i=>if i=z then 0 else Kline N l ((z:Int)-(i:Int))-1)
    v=1+mu*(1-(N:Rat)/width l) ∧ 1-mu*H≤v ∧ v≤1 := by
  let l := halfBand N H
  have exactDiag : Kline N l ((z:Int)-(z:Int))=(N:Rat)/width l := by
    unfold Kline atomNumerator residueIndicator l
    rw [manuscript_kernel_indicator N hn H hh hz hz]; simp
  have del : sumQ (List.range N) (fun i=>if i=z then 0 else Kline N l ((z:Int)-(i:Int))-1)=1-(N:Rat)/width l := by
    let F := fun (i : Nat)=>Kline N l ((z:Int)-(i:Int))
    have e := sumQ_eq (List.range N) (fun i=>if i=z then 0 else F i-1)
      (fun i=>F i+((-1:Rat)+(if i=z then 1-F z else 0))) (by
      intro i _; by_cases same : i=z <;> simp [same] <;> grind only)
    have ind : sumQ (List.range N) (fun i=>if i=z then 1-F z else 0)=1-F z := by
      have indInt := sum_indicator N (z:Int) (by omega)
      have unit : sumQ (List.range N) (fun i=>if i=z then (1:Rat) else 0)=1 := by
        calc
          _ = sumQ (List.range N) (fun (i : Nat)=>((if (i:Int)=(z:Int) then 1 else 0:Int):Rat)) := by
            apply sumQ_eq; intro i _
            by_cases eqn : i=z
            · simp [eqn]
            · have e' : (i:Int)≠(z:Int) := by omega
              simp [eqn,e']
          _ = 1 := by rw [sumQ_int (f:=fun (i : Nat)=>if (i:Int)=(z:Int) then 1 else 0),indInt]; rfl
      have k := sumQ_eq (List.range N) (fun (i : Nat)=>if i=z then 1-F z else 0)
        (fun (i : Nat)=>(1-F z)*(if i=z then 1 else 0)) (by intro i _; by_cases eqn : i=z <;> simp [eqn])
      rw [k,sumQ_mul,unit,Rat.mul_one]
    rw [sumQ_add,sumQ_add,ind,sumQ_const,List.length_range] at e
    change _=sumQ (List.range N) (fun i=>Kline N l ((z:Int)-(i:Int)))+((N:Rat)*(-1)+(1-Kline N l ((z:Int)-(z:Int)))) at e
    rw [kernel_row_sum hn,exactDiag] at e
    dsimp only [F] at e; grind only
  have widthBound := halfBand_separated N hn H hh
  have natCap : 2*l+1≤N := by omega
  have q := Rat.natCast_le_natCast.mpr natCap
  have w : width l≤(N:Rat) := by simpa [width,Rat.natCast_add,Rat.natCast_mul] using q
  have wp := width_pos l
  have one : (1:Rat)≤(N:Rat)/width l := by
    apply Rat.le_of_mul_le_mul_right _ wp
    rw [Rat.one_mul,Rat.div_mul_cancel (by grind only)]; exact w
  have cap := (kernel_range hn hh hz hz).2
  change Kline N l ((z:Int)-(z:Int))≤H at cap; rw [exactDiag] at cap
  have a := Rat.mul_le_mul_of_nonneg_left cap hm
  have b := Rat.mul_le_mul_of_nonneg_left one hm
  change 1+mu*_ = 1+mu*_ ∧ _∧_
  rw [del]; grind only

end CyclicProjection
end NoFourCircle


namespace NoFourCircle
namespace ActualRow
open RootTestVariance RootTestGeometry

private theorem size_sub {α : Type} [DecidableEq α] (s t : List α) (h : s.Nodup) (incl : ∀x∈s,x∈t) : s.length≤t.length := by
  induction s generalizing t with
  | nil => simp
  | cons a b ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp h
    have ha := incl a (by simp)
    have hs := ih (t.erase a) nd (by
      intro x hx
      apply (List.mem_erase_of_ne (a:=x) (b:=a) (by intro k; apply no; simpa [k] using hx)).mpr
      exact incl x (by simp [hx]))
    have := List.length_erase_of_mem ha
    have := List.length_pos_of_mem ha
    simp; omega

private theorem flat_cap {α β : Type} (xs : List α) (f : α→List β) (c : Nat) (h : ∀a∈xs,(f a).length≤c) :
    (xs.flatMap f).length≤xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy=>h y (by simp [hy]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

def tuples {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | M::Ms => M.flatMap fun a=>(tuples Ms).map (a::·)

private theorem tuple_cons {α} {M : List α} {Ms : List (List α)} {w : List α} :
    w∈tuples (M::Ms) ↔ ∃a∈M,∃u∈tuples Ms,w=a::u := by
  simp [tuples,eq_comm]

private theorem tuple_mem_slot {α} {Ms : List (List α)} {w : List α} (hw : w∈tuples Ms) {x : α} (hx : x∈w) :
    ∃M∈Ms,x∈M := by
  induction Ms generalizing w with
  | nil => simp [tuples] at hw; simp [hw] at hx
  | cons M Ms ih =>
    obtain ⟨a,ha,u,hu,rfl⟩ := tuple_cons.mp hw
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨M,by simp,ha⟩
    · obtain ⟨N,hN,k⟩ := ih hu h; exact ⟨N,by simp [hN],k⟩

def Apart {α} (Ms : List (List α)) : Prop := Ms.Pairwise (fun M N => ∀x∈M,x∉N)

private theorem tuple_nd {α} {Ms : List (List α)} {w : List α} (sep : Apart Ms) (hw : w∈tuples Ms) : w.Nodup := by
  induction Ms generalizing w with
  | nil => simp [tuples] at hw; simp [hw]
  | cons M Ms ih =>
    obtain ⟨k,s⟩ := List.pairwise_cons.mp sep
    obtain ⟨a,ha,u,hu,rfl⟩ := tuple_cons.mp hw
    apply List.nodup_cons.mpr
    refine ⟨?_,ih s hu⟩
    intro au; obtain ⟨N,hN,v⟩ := tuple_mem_slot hu au
    exact k N hN a ha v

private theorem tuple_len {α} {Ms : List (List α)} {w : List α} (hw : w∈tuples Ms) : w.length=Ms.length := by
  induction Ms generalizing w with
  | nil => simp [tuples] at hw; simp [hw]
  | cons M Ms ih =>
    obtain ⟨_,_,u,hu,rfl⟩ := tuple_cons.mp hw; simp [ih hu]

private theorem tuple_list_nd {α} {Ms : List (List α)} (nd : ∀M∈Ms,M.Nodup) : (tuples Ms).Nodup := by
  induction Ms with
  | nil => simp [tuples]
  | cons M Ms ih =>
    have Mnd := nd M (by simp)
    have tail := ih (fun N hN=>nd N (by simp [hN]))
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _; apply List.pairwise_map.mpr; exact tail.imp (by intro u v h eqn; exact h (List.cons.inj eqn).2)
    · apply Mnd.imp
      intro a b ne u hu v hv eqn
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
      exact ne (List.cons.inj eqn).1

private def narrowed {α : Type} [DecidableEq α] (T : List α) : List (List α) → List α → List (List α)
  | M::Ms,a::w => (if a∈T then [a] else M)::narrowed T Ms w
  | _,_ => []

private theorem forced_mem {α} [DecidableEq α] {Ms : List (List α)} {w z : List α} (T : List α) (sep : Apart Ms)
    (hw : w∈tuples Ms) (hz : z∈tuples Ms) (cover : ∀x∈w,x∈T→x∈z) : z∈tuples (narrowed T Ms w) := by
  induction Ms generalizing w z with
  | nil => simp [tuples] at hw hz; simp [hz,narrowed,tuples]
  | cons M Ms ih =>
    obtain ⟨k,s⟩ := List.pairwise_cons.mp sep
    obtain ⟨a,ha,u,hu,rfl⟩ := tuple_cons.mp hw
    obtain ⟨b,hb,v,hv,rfl⟩ := tuple_cons.mp hz
    have off {x : α} (xm : x∈M) {r : List α} (hr : r∈tuples Ms) : x∉r := by
      intro xr; obtain ⟨N,hN,h⟩ := tuple_mem_slot hr xr; exact k N hN x xm h
    apply tuple_cons.mpr
    refine ⟨b,?_,v,ih s hu hv ?_,rfl⟩
    · by_cases h : a∈T
      · have either := List.mem_cons.mp (cover a (by simp) h)
        have e := either.resolve_right (off ha hv)
        subst b; simp [h]
      · simp [h,hb]
    · intro x hx hT
      apply (List.mem_cons.mp (cover x (by simp [hx]) hT)).resolve_left
      intro e; exact off hb hu (e ▸ hx)

private theorem narrowed_size {α} [DecidableEq α] {Ms : List (List α)} {w : List α} (T : List α) {n : Nat}
    (hw : w∈tuples Ms) (cap : ∀M∈Ms,M.length≤n) :
    (tuples (narrowed T Ms w)).length≤n^(w.filter (fun a=>decide (a∉T))).length := by
  induction Ms generalizing w with
  | nil => simp [tuples] at hw; simp [hw,narrowed,tuples]
  | cons M Ms ih =>
    obtain ⟨a,_,u,hu,rfl⟩ := tuple_cons.mp hw
    have v := ih hu (fun N hN=>cap N (by simp [hN]))
    have c := cap M (by simp)
    by_cases aT : a∈T
    · simpa [narrowed,tuples,aT] using v
    · simp only [narrowed,if_neg aT,tuples]
      have cap2 := flat_cap M (fun b=>(tuples (narrowed T Ms u)).map (b::·))
        (n^(u.filter (fun q=>decide (q∉T))).length) (fun _ _=>by simpa using v)
      have h := Nat.le_trans cap2 (Nat.mul_le_mul_right _ c)
      simpa [aT,Nat.pow_succ,Nat.mul_comm] using h

/-- Each pinned site occupies exactly one free direction through a fixed root,
giving one power of n saved per prescribed point, with no multiplicity loss. -/
theorem pinned_tuples {α} [DecidableEq α] (Ms : List (List α)) (T : List α) (n : Nat)
    (sep : Apart Ms) (nd : ∀M∈Ms,M.Nodup) (cap : ∀M∈Ms,M.length≤n) (tnd : T.Nodup) :
    ((tuples Ms).filter (fun z=>contains T z)).length≤n^(Ms.length-T.length) := by
  let sel := (tuples Ms).filter (fun z=>contains T z)
  by_cases has : ∃w,w∈sel
  · obtain ⟨w,hw⟩ := has
    obtain ⟨wm,hT⟩ := List.mem_filter.mp hw
    have sub : ∀x∈T,x∈w := by simpa [contains] using hT
    have wn := tuple_nd sep wm
    let A := w.filter (fun x=>decide (x∈T))
    have c1 := size_sub T A tnd (by intro x hx; exact List.mem_filter.mpr ⟨sub x hx,by simpa⟩)
    have c2 := size_sub A T (wn.sublist List.filter_sublist) (by intro x hx; simpa using (List.mem_filter.mp hx).2)
    have complementary (s : List α) :
        (s.filter (fun x=>decide (x∈T))).length+(s.filter (fun x=>decide (x∉T))).length=s.length := by
      induction s with
      | nil => simp
      | cons a s ih => by_cases h : a∈T <;> simp [h] at * <;> omega
    have length := tuple_len wm
    have wh : (w.filter (fun a=>decide (a∉T))).length=Ms.length-T.length := by
      have := complementary w; change T.length≤(w.filter _).length at c1; change (w.filter _).length≤T.length at c2; omega
    have v := size_sub sel (tuples (narrowed T Ms w)) ((tuple_list_nd nd).sublist List.filter_sublist) (by
      intro z hz
      obtain ⟨zm,zT⟩ := List.mem_filter.mp hz
      have subz : ∀x∈T,x∈z := by simpa [contains] using zT
      exact forced_mem T sep wm zm (fun x _ hx=>subz x hx))
    have k := narrowed_size T wm cap; rw [wh] at k; exact Nat.le_trans v k
  · have nil : sel=[] := by cases eqn : sel with | nil => rfl | cons a l => exact False.elim (has ⟨a,by simp [eqn]⟩)
    change sel.length≤_; simp [nil]

inductive RowDirection
  | vertical | rising | falling
  deriving DecidableEq, Repr

def RowDirection.direction : RowDirection → GridPoint
  | .vertical => ⟨0,1⟩
  | .rising => ⟨1,1⟩
  | .falling => ⟨1,-1⟩

def RowDirection.rootX (d : RowDirection) (y : Int) (q : GridPoint) : Int :=
  match d with
  | .vertical => q.x
  | .rising => q.x-(q.y-y)
  | .falling => q.x+(q.y-y)

def marks (n : Nat) (y : Int) (i : Nat) (d : RowDirection) : List GridPoint :=
  (lineSites n d.direction ⟨(i:Int),y⟩).filter fun q=>decide (q.y≠y)

private theorem mark_root {n y i d q} (h : q∈marks n y i d) : (i:Int)=d.rootX y q ∧ q.y≠y := by
  obtain ⟨hq,neq⟩ := List.mem_filter.mp h
  have eqn : parallel d.direction ⟨(i:Int),y⟩ q := of_decide_eq_true (List.mem_filter.mp hq).2
  refine ⟨?_,of_decide_eq_true neq⟩
  cases d <;> dsimp [parallel,RowDirection.direction,RowDirection.rootX] at * <;> omega

private theorem marks_apart {n y i} {ds : List RowDirection} (nd : ds.Nodup) :
    Apart (ds.map (marks n y i)) := by
  apply List.pairwise_map.mpr
  apply nd.imp
  intro d e distinct q hd he
  obtain ⟨a,b⟩ := mark_root hd
  obtain ⟨c,_⟩ := mark_root he
  cases d <;> cases e <;> dsimp [RowDirection.rootX] at * <;> first | contradiction | omega

private theorem marks_cap (n y i d) : (marks n y i d).length≤n := by
  apply Nat.le_trans (List.length_filter_le _ _)
  apply line_choice_count; cases d <;> decide

private theorem marks_nd (n y i d) : (marks n y i d).Nodup :=
  ((gridRows_nodup n 0 n).sublist (List.filter_sublist (p:=fun q=>decide (parallel d.direction ⟨(i:Int),y⟩ q)))).sublist List.filter_sublist

def selections (n : Nat) (y : Int) (ds : List RowDirection) (T : List GridPoint) (i : Nat) : List (List GridPoint) :=
  (tuples (ds.map (marks n y i))).filter (fun z=>contains T z)

private theorem selections_cap (n y ds T i) (nd : ds.Nodup) (tnd : T.Nodup) :
    (selections n y ds T i).length ≤ n^(ds.length-T.length) := by
  have h := pinned_tuples (ds.map (marks n y i)) T n (marks_apart nd) (by
    intro M h; obtain ⟨d,_,rfl⟩ := List.mem_map.mp h; exact marks_nd n y i d) (by
    intro M h; obtain ⟨d,_,rfl⟩ := List.mem_map.mp h; exact marks_cap n y i d) tnd
  simpa [selections] using h

private theorem surviving_root {n y ds T i} {t : GridPoint} (ht : t∈T)
    (some : (selections n y ds T i).isEmpty=false) : i∈ds.map (fun d=>(d.rootX y t).toNat) := by
  obtain ⟨w,hw⟩ : ∃w,w∈selections n y ds T i := by
    cases h : selections n y ds T i with
    | nil => simp [h] at some
    | cons a _ => exact ⟨a,by simp⟩
  obtain ⟨wtupl,k⟩ := List.mem_filter.mp hw
  have sub : ∀x∈T,x∈w := by simpa [contains] using k
  obtain ⟨M,hM,hm⟩ := tuple_mem_slot wtupl (sub t ht)
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hM
  have h := (mark_root hm).1
  exact List.mem_map.mpr ⟨d,hd,by omega⟩

private theorem flat_drop {α β : Type} (xs : List α) (f : α→List β) :
    (xs.filter (fun x=> !(f x).isEmpty)).flatMap f = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a with
    | nil => simp [h,ih]
    | cons x l => simp [h,ih]

/-- For the actual vertical and two diagonal free factors on a horizontal
special line, pinning the first prescribed site leaves at most three row
roots. All other pins remove independent mark choices. -/
theorem row_assignment_budget (n : Nat) (y : Int) (ds : List RowDirection) (T : List GridPoint)
    (nd : ds.Nodup) (tnd : T.Nodup) :
    ((List.range n).flatMap (selections n y ds T)).length ≤
      (if T.isEmpty then n else ds.length)*n^(ds.length-T.length) := by
  let f := selections n y ds T
  cases T with
  | nil => simpa [f] using flat_cap (List.range n) f (n^(ds.length-0)) (fun i _=>selections_cap n y ds [] i nd tnd)
  | cons t tail =>
    let roots := (List.range n).filter (fun i=> !(f i).isEmpty)
    have sub : ∀i∈roots,i∈ds.map (fun d=>(d.rootX y t).toNat) := by
      intro i hi
      apply surviving_root (T:=t::tail) (by simp)
      simpa [f] using (List.mem_filter.mp hi).2
    have card := size_sub roots _ ((List.nodup_range).sublist List.filter_sublist) sub
    rw [List.length_map] at card
    have cap := flat_cap roots f (n^(ds.length-(t::tail).length)) (fun i _=>selections_cap n y ds _ i nd tnd)
    have eqn := flat_drop (List.range n) f
    change (roots.flatMap f).length≤_ at cap
    rw [←eqn]; exact Nat.le_trans cap (Nat.mul_le_mul_right _ card)

/-- Every term of the three unfrozen factors occurs in one of these eight
ordered role lists. Their order fixes the order of endpoints in a support. -/
def rowRoles : List (List RowDirection) :=
  let v := RowDirection.vertical
  let r := RowDirection.rising
  let f := RowDirection.falling
  [[],[v],[r],[f],[v,r],[v,f],[r,f],[v,r,f]]

private theorem role_properties : ∀ds∈rowRoles,ds.Nodup ∧ ds.length≤3 := by decide

abbrev Assignment := Nat × List GridPoint

def assignments (n : Nat) (y : Int) (ds : List RowDirection) : List Assignment :=
  (List.range n).flatMap (fun i=>(tuples (ds.map (marks n y i))).map (fun w=>(i,w)))

private theorem assignment_spec {n y ds a} (h : a∈assignments n y ds) :
    a.1∈List.range n ∧ a.2∈tuples (ds.map (marks n y a.1)) := by
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  exact ⟨hi,hw⟩

private theorem assignment_filter_size (n y ds T) :
    ((assignments n y ds).filter (fun a=>contains T a.2)).length=
    ((List.range n).flatMap (selections n y ds T)).length := by
  unfold assignments; rw [List.filter_flatMap,List.length_flatMap,List.length_flatMap]
  congr 1; apply List.map_congr_left; intro i _
  rw [List.filter_map,List.length_map]; rfl

private theorem abs_nonneg (x : Rat) : 0≤absRat x := by unfold absRat; split <;> grind only
private theorem abs_prod (a b : Rat) : absRat (a*b)=absRat a*absRat b := by
  by_cases ha : 0≤a <;> by_cases hb : 0≤b
  · have m := Rat.mul_nonneg ha hb
    simp only [absRat,ha,hb,m,if_true]
  · have m := Rat.mul_nonneg ha (show 0≤-b by grind only)
    unfold absRat; split <;> grind only
  · have m := Rat.mul_nonneg (show 0≤-a by grind only) hb
    unfold absRat; split <;> grind only
  · have m := Rat.mul_nonneg (show 0≤-a by grind only) (show 0≤-b by grind only)
    unfold absRat; split <;> grind only

/-- The factor at a selected role is the change from its empty value 1. -/
def productFactors (K : Nat→RowDirection→GridPoint→Rat) (i : Nat) : List RowDirection→List GridPoint→Rat
  | d::ds,q::qs => (K i d q-1)*productFactors K i ds qs
  | _,_ => 1

private theorem factors_le (K : Nat→RowDirection→GridPoint→Rat) (i : Nat) (ds : List RowDirection) (w : List GridPoint)
    {H : Rat} (hH : 1≤H) (hK : ∀d q,0≤K i d q ∧ K i d q≤H) :
    absRat (productFactors K i ds w)≤H^ds.length := by
  have pos : 0≤H := by grind only
  have pow1 (j : Nat) : 1≤H^j := by
    induction j with
    | zero => rw [Rat.pow_zero]; exact Rat.le_refl
    | succ j ih =>
      rw [Rat.pow_succ]
      apply Rat.le_trans ih
      simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hH (Rat.pow_nonneg (n:=j) pos)
  induction ds generalizing w with
  | nil => simp only [productFactors,List.length_nil,Rat.pow_zero]; decide
  | cons d ds ih =>
    cases w with
    | nil => simpa [productFactors,absRat] using pow1 (d::ds).length
    | cons q ws =>
      have ab : absRat (K i d q-1) ≤ H := by have := hK d q; unfold absRat; split <;> grind only
      have h := Rat.mul_le_mul_of_nonneg_right ab (abs_nonneg (productFactors K i ds ws))
      have k := Rat.mul_le_mul_of_nonneg_left (ih ws) pos
      simp only [productFactors,abs_prod,List.length_cons,Rat.pow_succ]; grind only

def polynomialTerm (K : Nat→RowDirection→GridPoint→Rat) (own : Nat→Rat)
    (keep : List GridPoint→Bool) (ds : List RowDirection) (a : Assignment) : Monomial GridPoint :=
  ⟨a.2,if keep a.2 then own a.1*productFactors K a.1 ds a.2 else 0⟩

def rowPolynomial (n : Nat) (y : Int) (K : Nat→RowDirection→GridPoint→Rat) (own : Nat→Rat)
    (keep : List GridPoint→Bool) : List (Monomial GridPoint) :=
  rowRoles.flatMap (fun ds=>(assignments n y ds).map (polynomialTerm K own keep ds))

private theorem sum_bound_card {α : Type} (xs : List α) (g : α→Rat) (p : α→Bool) (B : Rat)
    (h : ∀a∈xs,g a ≤ if p a then B else 0) : sumF xs g ≤ ((xs.filter p).length:Rat)*B := by
  induction xs with
  | nil => change (0:Rat)≤0*B; rw [Rat.zero_mul]; exact Rat.le_refl
  | cons a xs ih =>
    have k := h a (by simp)
    have j := ih (fun b hb=>h b (by simp [hb]))
    cases e : p a <;> simp [e,sumF] at k j ⊢ <;> grind only

private theorem sum_over_map {α β : Type} (xs : List α) (f : α→β) (g : β→Rat) :
    sumF (xs.map f) g=sumF xs (fun x=>g (f x)) := by simp [sumF,List.map_map,Function.comp_def]

private theorem sum_append {α : Type} (xs ys : List α) (f : α→Rat) :
    sumF (xs++ys) f = sumF xs f + sumF ys f := by
  induction xs with
  | nil => simp [sumF,Rat.zero_add]
  | cons a xs ih => simp only [sumF,List.cons_append,List.map_cons,List.sum_cons] at *; grind only

private theorem sum_over_flat {α β : Type} (xs : List α) (f : α→List β) (g : β→Rat) :
    sumF (xs.flatMap f) g=sumF xs (fun x=>sumF (f x) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,sum_append,ih]; rfl

private theorem pow_small (H : Rat) (hH : 1≤H) {d : Nat} (hd : d≤3) : H^d≤H^3 := by
  have hp : 0≤H := by grind only
  have up (j : Nat) : H^j≤H^(j+1) := by rw [Rat.pow_succ]; simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hH (Rat.pow_nonneg (n:=j) hp)
  have a := up 0; have b := up 1; have c := up 2
  cases d with
  | zero => grind only
  | succ i => cases i with
    | zero => grind only
    | succ j => cases j with
      | zero => grind only
      | succ k =>
        have eqn : k=0 := by omega
        subst k; exact Rat.le_refl

private theorem term_cap (K : Nat→RowDirection→GridPoint→Rat) (own : Nat→Rat) (keep : List GridPoint→Bool)
    (ds : List RowDirection) (a : Assignment) {H : Rat} (hH : 1≤H) (hd : ds.length≤3)
    (hK : ∀i d q,0≤K i d q ∧ K i d q≤H) (hown : ∀i,0≤own i ∧ own i≤H) :
    absRat (polynomialTerm K own keep ds a).coeff≤H^4 := by
  have hp : 0≤H := by grind only
  have h := Rat.le_trans (factors_le K a.1 ds a.2 hH (hK _)) (pow_small H hH hd)
  cases e : keep a.2 with
  | false => simpa [polynomialTerm,e,absRat] using Rat.pow_nonneg (n:=4) hp
  | true =>
    have ab : absRat (own a.1)≤H := by have h := hown a.1; simp [absRat,h.1,h.2]
    have k := Rat.mul_le_mul_of_nonneg_right ab (abs_nonneg (productFactors K a.1 ds a.2))
    have j := Rat.mul_le_mul_of_nonneg_left h hp
    simp only [polynomialTerm,e,if_true,abs_prod,Rat.pow_succ (n:=3)]; grind only

private theorem cast_power (n k : Nat) : ((n^k:Nat):Rat)=(n:Rat)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ,Rat.natCast_mul,ih,Rat.pow_succ]

/-- The actual signed index expansion of both horizontal row tests satisfies
the two raw coefficient bounds (3.3), including an arbitrary deletion of
incompatible monomials. In the empty record own is 1; a specified record
uses the same row kernel at the chosen old site. -/
theorem row_coefficient_bounds (n : Nat) (y : Int) (K : Nat→RowDirection→GridPoint→Rat)
    (own : Nat→Rat) (keep : List GridPoint→Bool) {H : Rat} (hH : 1≤H)
    (hK : ∀i d q,0≤K i d q ∧ K i d q≤H) (hown : ∀i,0≤own i ∧ own i≤H)
    (T : List GridPoint) (tnd : T.Nodup) (v : Nat) :
    rawMass (rowPolynomial n y K own keep) v T≤rawBudget (n:Rat) (24*H^4) v T := by
  let B : Rat := H^4
  have hB : 0≤B := Rat.pow_nonneg (by grind only)
  let per : Rat := (if T.isEmpty then (n:Rat) else 3)*((n:Rat)^(v-T.length))*B
  have npos : 0≤(n:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have ppos := Rat.pow_nonneg (n:=v-T.length) npos
  have hper : 0≤per := by
    apply Rat.mul_nonneg _ hB; apply Rat.mul_nonneg _ ppos
    split
    · exact npos
    · decide
  let g := fun (t : Monomial GridPoint)=> if t.support.length=v ∧ contains T t.support then absRat t.coeff else 0
  change sumF (rowRoles.flatMap _) g ≤ _
  rw [sum_over_flat]
  have upper (ds : List RowDirection) (mem : ds∈rowRoles) :
      sumF ((assignments n y ds).map (polynomialTerm K own keep ds)) g ≤ per := by
    rw [sum_over_map]
    have prop := role_properties ds mem
    by_cases dv : ds.length=v
    · have h := sum_bound_card (assignments n y ds) (fun a=>g (polynomialTerm K own keep ds a)) (fun a=>contains T a.2) B (by
        intro a _
        change (if a.2.length=v ∧ contains T a.2 then absRat (polynomialTerm K own keep ds a).coeff else 0)≤(if contains T a.2 then B else 0)
        cases k : contains T a.2 with
        | false => simp only [Bool.false_eq_true, and_false,if_false]; exact Rat.le_refl
        | true =>
          simp only [and_true,if_true]; split
          · exact term_cap K own keep ds a hH prop.2 hK hown
          · exact hB)
      rw [assignment_filter_size] at h
      have count := row_assignment_budget n y ds T prop.1 tnd
      have dcap : (if T.isEmpty then n else ds.length)≤(if T.isEmpty then n else 3) := by split <;> simp_all
      have ub := Nat.le_trans count (Nat.mul_le_mul_right _ dcap)
      rw [dv] at ub
      have cast := Rat.natCast_le_natCast.mpr ub
      rw [Rat.natCast_mul,cast_power] at cast
      have e : ((if T.isEmpty then n else 3 : Nat):Rat)=(if T.isEmpty then (n:Rat) else 3) := by split <;> rfl
      rw [e] at cast
      exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right cast hB)
    · have h := sum_bound_card (assignments n y ds) (fun a=>g (polynomialTerm K own keep ds a)) (fun _=>false) (0:Rat) (by
        intro a ha
        have sz := tuple_len (assignment_spec ha).2
        rw [List.length_map] at sz
        have no : a.2.length≠v := by omega
        simp [g,polynomialTerm,no]; exact Rat.le_refl)
      rw [Rat.mul_zero] at h
      exact Rat.le_trans h hper
  have k := sum_bound_card rowRoles _ (fun _=>true) per (fun ds h=>by simpa using upper ds h)
  change _≤(8:Rat)*per at k
  apply Rat.le_trans k
  have nonnegProd := Rat.mul_nonneg (Rat.mul_nonneg npos ppos) hB
  unfold per rawBudget; cases T.isEmpty <;> simp only [Bool.false_eq_true,if_false,if_true] <;> unfold B at * <;> grind only

theorem row_polynomial_degree (n y K own keep) {t : Monomial GridPoint} (h : t∈rowPolynomial n y K own keep) :
    t.support.Nodup ∧ t.support.length≤3 := by
  obtain ⟨ds,hd,h⟩ := List.mem_flatMap.mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have p := role_properties ds hd
  have w := (assignment_spec ha).2
  have sz := tuple_len w
  rw [List.length_map] at sz
  exact ⟨tuple_nd (marks_apart p.1) w,by change a.2.length≤3; omega⟩

/-- The manuscript's coefficient-inflation step now applies to both
horizontal-row tests with their genuine integer-grid supports. -/
theorem conditioned_row_coefficients (n : Nat) (y : Int) (K : Nat→RowDirection→GridPoint→Rat)
    (own : Nat→Rat) (compatible keepAfter : List GridPoint→Bool) (J T : List GridPoint) (v : Nat)
    {H : Rat} (hn : 1≤n) (hH : 1≤H) (tnd : T.Nodup)
    (hK : ∀i d q,0≤K i d q ∧ K i d q≤H) (hown : ∀i,0≤own i ∧ own i≤H) :
    rawMass ((rowPolynomial n y K own compatible).map (freeze J keepAfter)) v T ≤
      (((1+J.length)^3:Nat):Rat)*rawBudget (n:Rat) (24*H^4) v T := by
  apply freeze_raw_bound _ J keepAfter 3 (Rat.natCast_le_natCast.mpr hn) (by have := Rat.pow_nonneg (n:=4) (show 0≤H by grind only); grind only)
  · exact fun _ h=>(row_polynomial_degree _ _ _ _ _ h).1
  · exact fun _ h=>(row_polynomial_degree _ _ _ _ _ h).2
  · exact fun Q hQ u=>row_coefficient_bounds n y K own compatible hH hK hown Q hQ u
  · exact tnd

private theorem sumEq {α : Type} (xs : List α) (f g : α→Rat) (h : ∀x∈xs,f x=g x) :
    sumF xs f=sumF xs g := congrArg List.sum (List.map_congr_left h)

private theorem sumAdd {α : Type} (xs : List α) (f g : α→Rat) :
    sumF xs (fun x => f x+g x)=sumF xs f+sumF xs g := by
  induction xs with
  | nil => change 0 = (0:Rat)+0; grind only
  | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons] at *; grind only

private theorem sumScale {α : Type} (xs : List α) (c : Rat) (f : α→Rat) :
    sumF xs (fun x => c*f x)=c*sumF xs f := by
  induction xs with
  | nil => simp [sumF]
  | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons] at *; grind only

private theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α→β→Rat) :
    sumF xs (fun x => sumF ys (f x))=sumF ys (fun y => sumF xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have zero (ls : List β) : sumF ls (fun _=>(0:Rat))=0 := by
      induction ls with
      | nil => rfl
      | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons,Rat.zero_add] at *; exact ih
    exact (zero ys).symm
  | cons x xs ih =>
    change sumF ys (f x)+sumF xs (fun x => sumF ys (f x)) =
      sumF ys (fun y => f x y+sumF xs (fun x => f x y))
    rw [sumAdd,ih]

def markSum (n : Nat) (y : Int) (K : Nat→RowDirection→GridPoint→Rat) (o : List GridPoint)
    (i : Nat) (d : RowDirection) : Rat :=
  sumF (marks n y i d) (fun q=>(K i d q-1)*occurs [q] o)

def products (f : RowDirection→Rat) : List RowDirection→Rat
  | []=>1
  | d::ds=>f d*products f ds

private theorem occurs_cons (a : GridPoint) (w o : List GridPoint) :
    occurs (a::w) o=occurs [a] o*occurs w o := by
  unfold occurs
  cases ha : decide (a∈o) <;> cases hw : w.all (fun q=>decide (q∈o)) <;> simp [ha,hw]

private theorem evaluated_branch (n : Nat) (y : Int) (K : Nat→RowDirection→GridPoint→Rat)
    (o : List GridPoint) (i : Nat) (ds : List RowDirection) :
    sumF (tuples (ds.map (marks n y i))) (fun w=>productFactors K i ds w*occurs w o) =
      products (markSum n y K o i) ds := by
  induction ds with
  | nil => simp [tuples,productFactors,products,occurs,sumF,Rat.add_zero]
  | cons d ds ih =>
    simp only [List.map_cons,tuples,sum_over_flat,products]
    have point (q : GridPoint) :
        sumF ((tuples (ds.map (marks n y i))).map (q::·))
          (fun w=>productFactors K i (d::ds) w*occurs w o)=
        ((K i d q-1)*occurs [q] o)*products (markSum n y K o i) ds := by
      rw [sum_over_map,←ih,←sumScale]
      apply sumEq; intro w _
      rw [productFactors,occurs_cons]; grind only
    rw [sumEq _ _ _ (fun q _=>point q)]
    unfold markSum
    rw [Rat.mul_comm,←sumScale]
    apply sumEq; intro q _; grind only

/-- Numerical value of the weighted upper test for the chosen row and record. -/
def rowTest (n : Nat) (y : Int) (K : Nat→RowDirection→GridPoint→Rat)
    (own : Nat→Rat) (o : List GridPoint) : Rat :=
  sumF (List.range n) (fun i=>own i *
    ((1+markSum n y K o i .vertical)*(1+markSum n y K o i .rising)*(1+markSum n y K o i .falling)))

/-- Equality of the formal square-grid polynomial with the product of the
three actual free row factors. Internal incompatibilities may be erased
whenever their inclusion indicators vanish on the history in question. -/
theorem evaluate_row (n : Nat) (y : Int) (K : Nat→RowDirection→GridPoint→Rat) (own : Nat→Rat)
    (o : List GridPoint) (keep : List GridPoint→Bool) (out : ∀S,keep S=false→occurs S o=0) :
    evaluate (rowPolynomial n y K own keep) o=rowTest n y K own o := by
  let term := fun (d : List RowDirection) (a : Assignment) => polynomialTerm K own keep d a
  have branch (ds : List RowDirection) :
      sumF ((assignments n y ds).map (term ds)) (fun t=>t.coeff*occurs t.support o)=
        sumF (List.range n) (fun i=>own i*products (markSum n y K o i) ds) := by
    rw [sum_over_map]; unfold assignments; rw [sum_over_flat]
    apply sumEq; intro i _; rw [sum_over_map,←evaluated_branch,←sumScale]
    apply sumEq; intro w _
    cases e : keep w with
    | false => simp [term,polynomialTerm,e,out w e]
    | true => simp [term,polynomialTerm,e]; grind only
  unfold evaluate rowPolynomial rowTest; rw [sum_over_flat]
  rw [sumEq _ _ _ (fun ds _=>branch ds),exchange]
  apply sumEq; intro i _
  change sumF rowRoles (fun ds=>own i*products (markSum n y K o i) ds)=_
  rw [sumScale]
  simp only [rowRoles,sumF,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,products]
  grind only

end ActualRow
end NoFourCircle


namespace NoFourCircle
namespace RowConditional
open RootTestVariance RootTestGeometry ActualRow

/-- A support of distinct sites is admissible if it lies in the actual
square and contains no pair on one of the heavy direction lines. -/
def gridOK (n : Nat) (dirs : List GridPoint) (S : List GridPoint) : Bool :=
  S.all (fun p=>decide (p∈squarePoints n)) &&
  S.all (fun p=>S.all (fun q=>decide (p=q) || dirs.all (fun d=>decide (¬parallel d p q))))

private theorem ok_iff {n dirs S} : gridOK n dirs S=true ↔
    (∀p∈S,p∈squarePoints n) ∧ (∀p∈S,∀q∈S,p≠q→∀d∈dirs,¬parallel d p q) := by
  unfold gridOK
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨a,b⟩; exact ⟨a,fun p hp q hq ne=>(b p hp q hq).resolve_left ne⟩
  · rintro ⟨a,b⟩; refine ⟨a,?_⟩; intro p hp q hq
    by_cases eq : p=q
    · exact Or.inl eq
    · exact Or.inr (b p hp q hq eq)

private theorem mem_join {α} [DecidableEq α] (x : α) (S T : List α) :
    x∈joinSupports S T ↔ x∈S ∨ x∈T := by
  unfold joinSupports; simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
  by_cases h : x∈S <;> simp [h]

private theorem good_sub {n dirs S T} (good : gridOK n dirs T=true) (sub : ∀x∈S,x∈T) : gridOK n dirs S=true := by
  obtain ⟨g,p⟩ := ok_iff.mp good
  exact ok_iff.mpr ⟨fun x hx=>g x (sub x hx),fun x hx y hy=>p x (sub x hx) y (sub y hy)⟩

private theorem sym_parallel {d p q : GridPoint} (h : parallel d p q) : parallel d q p := by unfold parallel at *; grind only

private theorem paired_obstruction {n dirs J S T} (a : gridOK n dirs (joinSupports J S)=true)
    (b : gridOK n dirs (joinSupports J T)=true)
    (bad : gridOK n dirs (joinSupports J (joinSupports S T))=false) :
    ∃q∈neighborhood n dirs S,q∈T := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨A,u⟩ := ok_iff.mp a
  obtain ⟨B,v⟩ := ok_iff.mp b
  have mk {p q d} (ps : p∈S) (qt : q∈T) (dd : d∈dirs) (line : parallel d p q) : False :=
    no ⟨q,List.mem_flatMap.mpr ⟨p,ps,List.mem_flatMap.mpr ⟨d,dd,List.mem_filter.mpr
      ⟨B q ((mem_join _ _ _).mpr (Or.inr qt)),decide_eq_true line⟩⟩⟩,qt⟩
  have ok : gridOK n dirs (joinSupports J (joinSupports S T))=true := by
    apply ok_iff.mpr; constructor
    · intro p hp
      rcases (mem_join _ _ _).mp hp with hj|hs
      · exact A p ((mem_join _ _ _).mpr (Or.inl hj))
      · rcases (mem_join _ _ _).mp hs with hs|ht
        · exact A p ((mem_join _ _ _).mpr (Or.inr hs))
        · exact B p ((mem_join _ _ _).mpr (Or.inr ht))
    · intro p hp q hq ne d hd line
      have ppos : p∈J ∨ p∈S ∨ p∈T := by simpa only [mem_join] using hp
      have qpos : q∈J ∨ q∈S ∨ q∈T := by simpa only [mem_join] using hq
      simp only [mem_join] at u v
      rcases ppos with pj|ps|pt <;> rcases qpos with qj|qs|qt
      · exact u p (Or.inl pj) q (Or.inl qj) ne d hd line
      · exact u p (Or.inl pj) q (Or.inr qs) ne d hd line
      · exact v p (Or.inl pj) q (Or.inr qt) ne d hd line
      · exact u p (Or.inr ps) q (Or.inl qj) ne d hd line
      · exact u p (Or.inr ps) q (Or.inr qs) ne d hd line
      · exact mk ps qt hd line
      · exact v p (Or.inr pt) q (Or.inl qj) ne d hd line
      · exact mk qs pt hd (sym_parallel line)
      · exact v p (Or.inr pt) q (Or.inr qt) ne d hd line
  rw [ok] at bad; contradiction

private theorem join_free_eq {n dirs J S} : gridOK n dirs (joinSupports J (free J S))=gridOK n dirs (joinSupports J S) := by
  have eqn (x : GridPoint) : x∈joinSupports J (free J S) ↔ x∈joinSupports J S := by
    simp only [mem_join,free,List.mem_filter,decide_eq_true_eq]
    by_cases h : x∈J <;> simp [h]
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact fun h=>good_sub h (fun x hx=>(eqn x).mpr hx)
  · exact fun h=>good_sub h (fun x hx=>(eqn x).mp hx)

private theorem direct_obstruction {n dirs J S} (jok : gridOK n dirs J=true) (sok : gridOK n dirs S=true)
    (bad : gridOK n dirs (joinSupports J S)=false) : ∃q∈neighborhood n dirs J,q∈S := by
  have e (A : List GridPoint) : joinSupports [] A=A := by simp [joinSupports]
  exact paired_obstruction (J:=[]) (by rwa [e]) (by rwa [e]) (by rwa [e])

private theorem abs_pos (a : Rat) : 0≤absRat a := by unfold absRat; split <;> grind only

private theorem filter_raw {α : Type} [DecidableEq α] (terms : List (Monomial α)) (pred : Monomial α→Bool) (v : Nat) (T : List α) :
    rawMass (terms.filter pred) v T≤rawMass terms v T := by
  let w := fun (t : Monomial α)=> if t.support.length=v ∧ contains T t.support then absRat t.coeff else 0
  have h : ∀t,0≤w t := by intro t; unfold w; split; exact abs_pos _; exact Rat.le_refl
  change sumF (terms.filter pred) w≤sumF terms w
  induction terms with
  | nil => exact Rat.le_refl
  | cons a xs ih => cases k : pred a <;> simp [k,sumF] at * <;> have := h a <;> grind only

private theorem discrepancy_filter (xs : List (Monomial GridPoint)) (pred : Monomial GridPoint→Bool) (mu : Rat) (o : List GridPoint)
    (zero : ∀t∈xs,pred t=false→t.coeff=0) : discrepancy (xs.filter pred) mu o=discrepancy xs mu o := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have eqn := ih (fun x hx=>zero x (by simp [hx]))
    cases e : pred a with
    | false => have z := zero a (by simp) e; simp [e,discrepancy,sumF,z,Rat.zero_add] at eqn ⊢; exact eqn
    | true => simp only [List.filter_cons_of_pos e,discrepancy,sumF,List.map_cons,List.sum_cons] at eqn ⊢; rw [eqn]

private def safeKeep (n : Nat) (dirs J S : List GridPoint) : Bool :=
  !gridOK n dirs S || gridOK n dirs (joinSupports J S)

private theorem row_bad_coeff {n y K own keep t} (h : t∈rowPolynomial n y K own keep) (bad : keep t.support=false) : t.coeff=0 := by
  obtain ⟨ds,_,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  change keep a.2=false at bad; simp [polynomialTerm,bad]

private theorem occurs_zero {n dirs o S} (good : gridOK n dirs o=true) (bad : gridOK n dirs S=false) : occurs S o=0 := by
  have absent : ¬ ∀x∈S,x∈o := by intro sub; have := good_sub good sub; rw [bad] at this; contradiction
  simp [occurs,absent]

/-- Coefficient scale after the three free factors are conditioned on J. -/
def rowA (H : Rat) (j : Nat) : Rat := (((1+j)^3:Nat):Rat)*(24*H^4)

def varianceCost (n m eps A : Rat) : Rat :=
  432*eps*A^2*n^2+180*(1+8*eps)*m*A^2*n+1152*(4+12*eps)*A^2*n

def centerCost (n : Nat) (mu H : Rat) (dirs J : List GridPoint) : Rat :=
  ((((1+J.length)^3:Nat):Rat)+(neighborhood n dirs J).length*mu)*(96*H^4)

private theorem mean_congr (law : FiniteLaw GridPoint) (f g : List GridPoint→Rat) (h : ∀o∈law.outcomes,f o=g o) :
    mean law f=mean law g := by
  unfold mean sumF; congr 1; apply List.map_congr_left
  intro o ho; rw [h o ho]

/-- For the square-grid weighted row, the matching inclusion law up to
|J|+10 yields the conditional second moment around its original center.
All coefficient, shared-mark, and conflicting-neighborhood estimates are
derived here for this test. No conditional-law or variance hypothesis is
assumed. The probability of the prescribed event must be positive. -/
theorem weighted_row_conditional_variance
    (n : Nat) (y : Int) (dirs J : List GridPoint) (K : Nat→RowDirection→GridPoint→Rat)
    (own : Nat→Rat) (law : FiniteLaw GridPoint) {H mu eps : Rat}
    (hn : 1≤n) (hH : 1≤H) (hmu : 0≤mu ∧ mu≤1) (he : 0≤eps ∧ 2*eps≤1) (small : (n:Rat)*mu≤1)
    (hK : ∀i d q,0≤K i d q ∧ K i d q≤H) (hown : ∀i,0≤own i ∧ own i≤H)
    (nz : ∀d∈dirs,d.x≠0 ∨ d.y≠0) (jnd : J.Nodup) (jok : gridOK n dirs J=true)
    (support : ∀o∈law.outcomes,gridOK n dirs o=true) (pos : 0<inclusion law J)
    (source : SourceLaw law (gridOK n dirs) mu eps (J.length+10)) :
    mean (conditionalLaw law J pos) (fun o=>(rowTest n y K own o-proxy (rowPolynomial n y K own (gridOK n dirs)) mu)^2) ≤
       2*varianceCost (n:Rat) dirs.length eps (rowA H J.length)+2*(centerCost n mu H dirs J)^2 := by
  let ok := gridOK n dirs
  let terms := rowPolynomial n y K own ok
  let keep := safeKeep n dirs J
  let frozen := terms.map (freeze J keep)
  let pred := fun t : Monomial GridPoint=>ok (joinSupports J t.support)
  let active := frozen.filter pred
  let cond := conditionalLaw law J pos
  let A := rowA H J.length
  have np : 0≤(n:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have mp : 0≤(dirs.length:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have Hp : 0≤H^4 := Rat.pow_nonneg (by grind only)
  have ant : 0≤(24:Rat)*H^4 := by grind only
  have Ap : 0≤A := Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) ant
  have inf (t : Monomial GridPoint) (h : t∈terms) := row_polynomial_degree n y K own ok h
  have raw (T : List GridPoint) (nd : T.Nodup) (v : Nat) :
      rawMass terms v T≤rawBudget (n:Rat) (24*H^4) v T := row_coefficient_bounds n y K own ok hH hK hown T nd v
  have orig (t : Monomial GridPoint) (h : t∈active) : ∃u∈terms,t=freeze J keep u := by
    obtain ⟨u,hu,eqn⟩ := List.mem_map.mp (List.mem_filter.mp h).1; exact ⟨u,hu,eqn.symm⟩
  have fan (t : Monomial GridPoint) (ht : t∈active) : t.support.Nodup ∧ t.support.length≤3 := by
    obtain ⟨u,hu,rfl⟩ := orig t ht
    have ii := inf u hu
    exact ⟨ii.1.sublist List.filter_sublist,Nat.le_trans List.filter_sublist.length_le ii.2⟩
  have frozenRaw (T : List GridPoint) (nd : T.Nodup) (v : Nat) :
      rawMass active v T ≤ rawBudget (n:Rat) A v T := by
    have k := conditioned_row_coefficients n y K own ok keep J T v hn hH nd hK hown
    have trans := Rat.le_trans (filter_raw frozen pred v T) k
    apply Rat.le_trans trans
    unfold rawBudget A rowA; split <;> grind only
  have keys (t : Monomial GridPoint) (ht : t∈active) :
      ((neighborhood n dirs t.support).length:Rat)≤5*(dirs.length:Rat)*(n:Rat) := by
    have h := Nat.le_trans (neighborhood_size n dirs t.support nz)
      (Nat.mul_le_mul_right (dirs.length*n) (show t.support.length≤5 by have := (fan t ht).2; omega))
    have c := Rat.natCast_le_natCast.mpr h
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at c; grind only
  have survive (t : Monomial GridPoint) (ht : t∈active) : ok (joinSupports J t.support)=true :=
    (List.mem_filter.mp ht).2
  have core := degree_five_from_matching law ok J active (neighborhood n dirs) hmu he Ap np mp small pos jnd jok source
    (fun t ht=>(fan t ht).1) (fun t ht=>by have := (fan t ht).2; omega)
    (by intro t ht; obtain ⟨u,_,rfl⟩ := orig t ht; simp [disjoint,freeze,free])
    survive
    (fun v _=>by simpa [rawBudget] using frozenRaw [] (by simp) v)
    (fun T nd ne v _=>by cases T with
       | nil => contradiction
       | cons t ta => simpa [rawBudget] using frozenRaw (t::ta) nd v)
    keys (fun t ht u hu _ bad=>paired_obstruction (survive t ht) (survive u hu) bad)
  have noCoeff (t : Monomial GridPoint) (ht : t∈frozen) (bad : pred t=false) : t.coeff=0 := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    change gridOK n dirs (joinSupports J (free J u.support))=false at bad
    rw [join_free_eq] at bad
    cases iok : ok u.support with
    | false =>
      have c := row_bad_coeff (keep:=ok) hu iok
      simp [freeze,c]
    | true =>
      change gridOK n dirs u.support=true at iok
      simp [freeze,keep,safeKeep,bad,iok]
  have cv : mean cond (fun o=>(discrepancy frozen mu o)^2)≤varianceCost (n:Rat) dirs.length eps A := by
    have eqn := mean_congr cond (fun o=>(discrepancy active mu o)^2) (fun o=>(discrepancy frozen mu o)^2)
      (fun o _=>congrArg (fun z : Rat=>z^2) (discrepancy_filter frozen pred mu o noCoeff))
    rw [←eqn]; exact core
  have shift : absRat (proxy frozen mu-proxy terms mu)≤centerCost n mu H dirs J := by
    apply frozen_center_shift terms J (neighborhood n dirs J) keep 3 hmu (by grind only)
      (fun t h=>(inf t h).1) (fun t h=>(inf t h).2)
    · intro Q ne nd
      have h := normalized_rooted_mass terms Q hmu.1 np small ant (fun t ht=>(inf t ht).2) (fun v _=>by
        cases Q with
        | nil => contradiction
        | cons a xs => simpa [rawBudget] using raw (a::xs) nd v)
      change _≤(96:Rat)*H^4
      apply Rat.le_trans h
      change (4:Rat)*(24*H^4)≤96*H^4; grind only
    · intro t _ _ failed
      change (!gridOK n dirs t.support || gridOK n dirs (joinSupports J t.support))=false at failed
      cases s : gridOK n dirs t.support with
      | false => simp [s] at failed
      | true =>
        have bad : gridOK n dirs (joinSupports J t.support)=false := by simpa [s] using failed
        exact direct_obstruction jok s bad
  have out (o : List GridPoint) (ho : o∈cond.outcomes) : gridOK n dirs o=true := support o (List.mem_filter.mp ho).1
  have z := recenter_conditional_second_moment law J pos terms keep mu _ _ (by
    intro o ho t _ bad
    have Jsub := conditional_contains law J pos ho
    have sj : gridOK n dirs (joinSupports J t.support)=false := by
      change (!gridOK n dirs t.support || gridOK n dirs (joinSupports J t.support))=false at bad
      cases v : gridOK n dirs (joinSupports J t.support) <;> first | rfl | simp [v] at bad
    have absent : ¬∀x∈t.support,x∈o := by
      intro sub
      have ok' := good_sub (out o ho) (S:=joinSupports J t.support) (by
        intro x hx; rcases (mem_join _ _ _).mp hx with h|h; exact Jsub x h; exact sub x h)
      simp [ok'] at sj
    simp [occurs,absent]) cv shift
  have eqn := mean_congr cond (fun o=>(evaluate terms o-proxy terms mu)^2) (fun o=>(rowTest n y K own o-proxy terms mu)^2)
    (by intro o ho; dsimp only; rw [show evaluate terms o=rowTest n y K own o from evaluate_row n y K own o ok (fun _ h=>occurs_zero (out o ho) h)])
  rw [←eqn]; exact z

/-- Uniform finite conditional clipping for any degree-five signed test on
the actual square, from its original coefficient bounds and first-layer
matching law. Both line and axis tests can use the same calculation. -/
theorem grid_clipping_from_coefficients
    (n : Nat) (dirs J : List GridPoint) (terms : List (Monomial GridPoint)) (law : FiniteLaw GridPoint) {A₀ mu eps : Rat}
    (hn : 1≤n) (nonneg : 0≤A₀) (hmu : 0≤mu ∧ mu≤1) (he : 0≤eps ∧ 2*eps≤1) (small : (n:Rat)*mu≤1)
    (inf : ∀t∈terms,t.support.Nodup ∧ t.support.length≤5)
    (zero : ∀t∈terms,gridOK n dirs t.support=false→t.coeff=0)
    (raw : ∀T : List GridPoint,T.Nodup→∀v,rawMass terms v T≤rawBudget (n:Rat) A₀ v T)
    (nz : ∀d∈dirs,d.x≠0 ∨ d.y≠0) (jnd : J.Nodup) (jok : gridOK n dirs J=true)
    (support : ∀o∈law.outcomes,gridOK n dirs o=true) (pos : 0<inclusion law J)
    (source : SourceLaw law (gridOK n dirs) mu eps (J.length+10)) :
    mean (conditionalLaw law J pos) (fun o=>(evaluate terms o-proxy terms mu)^2) ≤
       2*varianceCost (n:Rat) dirs.length eps ((((1+J.length)^5:Nat):Rat)*A₀)+
       2*(((((1+J.length)^5:Nat):Rat)+(neighborhood n dirs J).length*mu)*(6*A₀))^2 := by
  let ok := gridOK n dirs
  let keep := safeKeep n dirs J
  let frozen := terms.map (freeze J keep)
  let pred := fun t : Monomial GridPoint=>ok (joinSupports J t.support)
  let active := frozen.filter pred
  let cond := conditionalLaw law J pos
  let A := (((1+J.length)^5:Nat):Rat)*A₀
  have np : 0≤(n:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have mp : 0≤(dirs.length:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have Ap : 0≤A := Rat.mul_nonneg (Rat.natCast_le_natCast.mpr (Nat.zero_le _)) nonneg
  have orig (t : Monomial GridPoint) (h : t∈active) : ∃u∈terms,t=freeze J keep u := by
    obtain ⟨u,hu,eqn⟩ := List.mem_map.mp (List.mem_filter.mp h).1; exact ⟨u,hu,eqn.symm⟩
  have fan (t : Monomial GridPoint) (ht : t∈active) : t.support.Nodup ∧ t.support.length≤5 := by
    obtain ⟨u,hu,rfl⟩ := orig t ht
    have ii := inf u hu
    exact ⟨ii.1.sublist List.filter_sublist,Nat.le_trans List.filter_sublist.length_le ii.2⟩
  have frozenRaw (T : List GridPoint) (nd : T.Nodup) (v : Nat) :
      rawMass active v T ≤ rawBudget (n:Rat) A v T := by
    have k := freeze_raw_bound terms J keep 5 (Rat.natCast_le_natCast.mpr hn) nonneg (fun t h=>(inf t h).1) (fun t h=>(inf t h).2) raw v T nd
    have trans := Rat.le_trans (filter_raw frozen pred v T) k
    apply Rat.le_trans trans
    unfold rawBudget A; split <;> grind only
  have keys (t : Monomial GridPoint) (ht : t∈active) :
      ((neighborhood n dirs t.support).length:Rat)≤5*(dirs.length:Rat)*(n:Rat) := by
    have h := Nat.le_trans (neighborhood_size n dirs t.support nz)
      (Nat.mul_le_mul_right (dirs.length*n) (fan t ht).2)
    have c := Rat.natCast_le_natCast.mpr h
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at c; grind only
  have survive (t : Monomial GridPoint) (ht : t∈active) : ok (joinSupports J t.support)=true :=
    (List.mem_filter.mp ht).2
  have core := degree_five_from_matching law ok J active (neighborhood n dirs) hmu he Ap np mp small pos jnd jok source
    (fun t ht=>(fan t ht).1) (fun t ht=>(fan t ht).2)
    (by intro t ht; obtain ⟨u,_,rfl⟩ := orig t ht; simp [disjoint,freeze,free])
    survive
    (fun v _=>by simpa [rawBudget] using frozenRaw [] (by simp) v)
    (fun T nd ne v _=>by cases T with
       | nil => contradiction
       | cons t ta => simpa [rawBudget] using frozenRaw (t::ta) nd v)
    keys (fun t ht u hu _ bad=>paired_obstruction (survive t ht) (survive u hu) bad)
  have noCoeff (t : Monomial GridPoint) (ht : t∈frozen) (bad : pred t=false) : t.coeff=0 := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    change gridOK n dirs (joinSupports J (free J u.support))=false at bad
    rw [join_free_eq] at bad
    cases iok : ok u.support with
    | false =>
      have c := zero u hu iok
      simp [freeze,c]
    | true =>
      change gridOK n dirs u.support=true at iok
      simp [freeze,keep,safeKeep,bad,iok]
  have cv : mean cond (fun o=>(discrepancy frozen mu o)^2)≤varianceCost (n:Rat) dirs.length eps A := by
    have eqn := mean_congr cond (fun o=>(discrepancy active mu o)^2) (fun o=>(discrepancy frozen mu o)^2)
      (fun o _=>congrArg (fun z : Rat=>z^2) (discrepancy_filter frozen pred mu o noCoeff))
    rw [←eqn]; exact core
  have shift : absRat (proxy frozen mu-proxy terms mu)≤((((1+J.length)^5:Nat):Rat)+(neighborhood n dirs J).length*mu)*(6*A₀) := by
    apply frozen_center_shift terms J (neighborhood n dirs J) keep 5 hmu (by grind only)
      (fun t h=>(inf t h).1) (fun t h=>(inf t h).2)
    · intro Q ne nd
      have h := normalized_rooted_mass terms Q hmu.1 np small nonneg (fun t ht=>(inf t ht).2) (fun v _=>by
        cases Q with
        | nil => contradiction
        | cons a xs => simpa [rawBudget] using raw (a::xs) nd v)
      exact h
    · intro t _ _ failed
      change (!gridOK n dirs t.support || gridOK n dirs (joinSupports J t.support))=false at failed
      cases s : gridOK n dirs t.support with
      | false => simp [s] at failed
      | true =>
        have bad : gridOK n dirs (joinSupports J t.support)=false := by simpa [s] using failed
        exact direct_obstruction jok s bad
  have out (o : List GridPoint) (ho : o∈cond.outcomes) : gridOK n dirs o=true := support o (List.mem_filter.mp ho).1
  have z := recenter_conditional_second_moment law J pos terms keep mu _ _ (by
    intro o ho t _ bad
    have Jsub := conditional_contains law J pos ho
    have sj : gridOK n dirs (joinSupports J t.support)=false := by
      change (!gridOK n dirs t.support || gridOK n dirs (joinSupports J t.support))=false at bad
      cases v : gridOK n dirs (joinSupports J t.support) <;> first | rfl | simp [v] at bad
    have absent : ¬∀x∈t.support,x∈o := by
      intro sub
      have ok' := good_sub (out o ho) (S:=joinSupports J t.support) (by
        intro x hx; rcases (mem_join _ _ _).mp hx with h|h; exact Jsub x h; exact sub x h)
      simp [ok'] at sj
    simp [occurs,absent]) cv shift
  exact z

end RowConditional
end NoFourCircle


namespace NoFourCircle
namespace AxisAssignments
open RootTestVariance RootTestGeometry ActualRow

private theorem card {α} [DecidableEq α] (s t : List α) (nd : s.Nodup) (sub : ∀x∈s,x∈t) : s.length≤t.length := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    obtain ⟨no,d⟩ := List.nodup_cons.mp nd
    have ha := sub a (by simp)
    have k := ih (t.erase a) d (by intro x hx; apply (List.mem_erase_of_ne (a:=x) (b:=a) (by intro j; apply no; simpa [j] using hx)).mpr; exact sub x (by simp [hx]))
    have := List.length_erase_of_mem ha; have := List.length_pos_of_mem ha; simp; omega

private theorem flatCap {α β : Type} (xs : List α) (f : α→List β) (b : Nat) (h : ∀x∈xs,(f x).length≤b) :
    (xs.flatMap f).length≤xs.length*b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have k := h a (by simp)
    have j := ih (fun x hx=>h x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

private theorem flatActive {α β : Type} (s : List α) (f : α→List β) :
    (s.filter (fun a=> !(f a).isEmpty)).flatMap f=s.flatMap f := by
  induction s with
  | nil => rfl
  | cons a s ih => cases e : f a with
    | nil => simp [e,ih]
    | cons t u => simp [e,ih]

private theorem flatPartition {α β : Type} (s : List α) (f : α→List β) (p : α→Bool) :
    (s.flatMap f).length=((s.filter p).flatMap f).length+((s.filter (fun a=> !p a)).flatMap f).length := by
  induction s with
  | nil => simp
  | cons a s ih => cases e : p a <;> simp [e] at * <;> omega

private theorem squareLength (n : Nat) : (squarePoints n).length=n*n := by
  have go (m y : Nat) : (gridRowsFrom n y m).length=n*m := by
    induction m generalizing y with
    | zero => simp [gridRowsFrom]
    | succ m ih => simp [gridRowsFrom,ih,Nat.mul_succ]; omega
  exact go n 0

def nonparallel (d e : GridPoint) : Prop := d.x*e.y-d.y*e.x≠0

def sites (n : Nat) (p d : GridPoint) : List GridPoint :=
  (lineSites n d p).filter (fun q=>decide (q≠p))

private theorem zeroLine (d p : GridPoint) : parallel d p p := by simp [parallel]

private theorem lineSym {d p q} (h : parallel d p q) : parallel d q p := by unfold parallel at *; grind only

private theorem reflSym {d c p q} (h : Reflected d c p q) : Reflected d c q p := by
  obtain ⟨a,b⟩ := h; exact ⟨lineSym a,by grind only⟩

private instance (d c p q) : Decidable (Reflected d c p q) := by unfold Reflected; infer_instance

abbrev RootPair := GridPoint × GridPoint

def pairs (n : Nat) (d : GridPoint) (c : Int) : List RootPair :=
  (squarePoints n).flatMap (fun p=> ((squarePoints n).filter (fun u=>decide (u≠p ∧ Reflected d c u p))).map (fun u=>(p,u)))

private theorem pair_spec {n d c} {a : RootPair} (ha : a∈pairs n d c) :
    a.1∈squarePoints n ∧ a.2∈squarePoints n ∧ a.2≠a.1 ∧ Reflected d c a.2 a.1 := by
  obtain ⟨p,hp,g⟩ := List.mem_flatMap.mp ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp g
  obtain ⟨ug,rest⟩ := List.mem_filter.mp hu
  exact ⟨hp,ug,of_decide_eq_true rest⟩

private theorem pairs_nd (n d c) : (pairs n d c).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p _; apply List.pairwise_map.mpr
    apply ((gridRows_nodup n 0 n).sublist List.filter_sublist).imp
    intro a b ne eqn; exact ne (Prod.mk.inj eqn).2
  · apply (gridRows_nodup n 0 n).imp
    intro a b ne p hp q hq eqn
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hq
    exact ne (Prod.mk.inj eqn).1

private theorem coord_nd {n d c} (nz : d.x≠0 ∨ d.y≠0) (pick : Bool) :
    ((pairs n d c).map (fun a=>if pick then a.1 else a.2)).Nodup := by
  apply List.pairwise_map.mpr
  apply (pairs_nd n d c).imp_of_mem
  intro p q hp hq ne eqn
  have pp := (pair_spec hp).2.2.2
  have qq := (pair_spec hq).2.2.2
  apply ne
  cases pick with
  | false =>
    change p.2=q.2 at eqn
    have pp' : Reflected d c q.2 p.1 := eqn ▸ pp
    exact Prod.ext (reflection_unique nz pp' qq) eqn
  | true =>
    change p.1=q.1 at eqn
    have pp' : Reflected d c q.1 p.2 := eqn ▸ reflSym pp
    exact Prod.ext eqn (reflection_unique nz pp' (reflSym qq))

private theorem filtered_coord {n d c} (nz : d.x≠0 ∨ d.y≠0) (Q : List RootPair) (hq : Q.Sublist (pairs n d c)) (pick : Bool)
    (targets : List GridPoint) (cover : ∀a∈Q,(if pick then a.1 else a.2)∈targets) : Q.length≤targets.length := by
  let coord := fun (a : RootPair)=>if pick then a.1 else a.2
  have nd : (Q.map coord).Nodup := (coord_nd nz pick).sublist (hq.map coord)
  have h := card (Q.map coord) targets nd (by intro x hx; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx; exact cover a ha)
  simpa using h

private theorem slots_apart {n p} {Ds : List GridPoint} (separate : Ds.Pairwise nonparallel) : Apart (Ds.map (sites n p)) := by
  apply List.pairwise_map.mpr
  apply separate.imp
  intro d e det q hd he
  obtain ⟨hd,no⟩ := List.mem_filter.mp hd
  have h1 : parallel d p q := of_decide_eq_true (List.mem_filter.mp hd).2
  have h2 : parallel e p q := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp he).1).2
  exact (of_decide_eq_true no) (line_intersection_unique det h1 (zeroLine d p) h2 (zeroLine e p))

private theorem slot_nd (n p d) : (sites n p d).Nodup := by
  have h : (lineSites n d p).Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
  exact h.sublist List.filter_sublist

private theorem tuple_member {α} {Ms : List (List α)} {w : List α} (hw : w∈tuples Ms) {x : α} (hx : x∈w) :
    ∃M∈Ms,x∈M := by
  induction Ms generalizing w with
  | nil => simp [tuples] at hw; simp [hw] at hx
  | cons M Ms ih =>
    obtain ⟨a,ha,k⟩ := List.mem_flatMap.mp hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp k
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨M,by simp,ha⟩
    · obtain ⟨N,hn,hh⟩ := ih hu h; exact ⟨N,by simp [hn],hh⟩

private theorem tuple_length {α} {Ms : List (List α)} {w : List α} (hw : w∈tuples Ms) : w.length=Ms.length := by
  induction Ms generalizing w with
  | nil => simp [tuples] at hw; simp [hw]
  | cons M Ms ih =>
    obtain ⟨_,_,k⟩ := List.mem_flatMap.mp hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp k; simp [ih hu]

def choices (n : Nat) (Ds : List GridPoint) (T : List GridPoint) (a : RootPair) : List (List GridPoint) :=
  (tuples (Ds.map (sites n a.1))).filter (fun w=>contains T (a.2::w))

private theorem reduced_pin (n Ds T a) (nd : T.Nodup) :
    choices n Ds T a =
    (tuples (Ds.map (sites n a.1))).filter (fun w=>contains (T.erase a.2) w) := by
  unfold choices
  apply List.filter_congr
  intro w _
  apply Bool.eq_iff_iff.mpr
  simp only [contains,List.all_eq_true,decide_eq_true_eq,List.mem_cons]
  constructor
  · intro sub x hx
    obtain ⟨ne,hT⟩ := nd.mem_erase_iff.mp hx
    exact (sub x hT).resolve_left ne
  · intro sub x hx
    by_cases same : x=a.2
    · exact Or.inl same
    · exact Or.inr (sub x (nd.mem_erase_iff.mpr ⟨same,hx⟩))

private theorem local_budget {n Ds T a} (nd : T.Nodup) (sep : Ds.Pairwise nonparallel)
    (nz : ∀d∈Ds,d.x≠0 ∨ d.y≠0) :
    (choices n Ds T a).length≤n^(Ds.length-(T.erase a.2).length) := by
  rw [reduced_pin n Ds T a nd]
  have h := pinned_tuples (Ds.map (sites n a.1)) (T.erase a.2) n (slots_apart sep)
    (by intro M hm; obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm; exact slot_nd n a.1 d)
    (by intro M hm; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm; exact Nat.le_trans (List.length_filter_le _ _) (line_choice_count a.1 d (nz d hd)))
    (nd.erase _)
  simpa using h

private theorem witness {n Ds T a} (active : (choices n Ds T a).isEmpty=false) :
    ∃w∈tuples (Ds.map (sites n a.1)),∀q∈T,q∈a.2::w := by
  obtain ⟨w,hw⟩ : ∃w,w∈choices n Ds T a := by
    cases eqn : choices n Ds T a with
    | nil => simp [eqn] at active
    | cons x xs => exact ⟨x,by simp⟩
  obtain ⟨tw,cond⟩ := List.mem_filter.mp hw
  exact ⟨w,tw,by simpa [contains] using cond⟩

/-- An axis has a compulsory reflected old site. A prescribed compulsory
site determines the root uniquely. If all prescribed sites are free marks,
the first one leaves at most n roots per permitted direction. This is
the two-case axis count in (3.3), on actual integral reflections. -/
theorem axis_assignment_budget (n : Nat) (d : GridPoint) (c : Int) (Ds T : List GridPoint)
    (dn : d.x≠0 ∨ d.y≠0) (nd : T.Nodup) (sep : Ds.Pairwise nonparallel)
    (nz : ∀e∈Ds,e.x≠0 ∨ e.y≠0) :
    ((pairs n d c).flatMap (choices n Ds T)).length≤
      (if T.isEmpty then n else T.length+Ds.length)*n^(Ds.length+1-T.length) := by
  let roots := pairs n d c
  let f := choices n Ds T
  cases T with
  | nil =>
    have count := filtered_coord (n:=n) (c:=c) dn roots (.refl _) true (squarePoints n) (fun a ha=>(pair_spec ha).1)
    rw [squareLength] at count
    have h := flatCap roots f (n^Ds.length) (by
      intro a _
      simpa [f] using local_budget (T:=[]) (a:=a) (n:=n) (by simp) sep nz)
    have tot := Nat.le_trans h (Nat.mul_le_mul_right (n^Ds.length) count)
    simpa [f,roots,Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using tot
  | cons t tail =>
    let T := t::tail
    let b := fun (a : RootPair)=>decide (a.2∈T)
    let L := roots.filter b
    let R := roots.filter (fun a=> !b a)
    let live := R.filter (fun a=> !(f a).isEmpty)
    let bound := n^(Ds.length+1-T.length)
    have decomp := flatPartition roots f b
    have lcount := filtered_coord (n:=n) (c:=c) dn L List.filter_sublist false T (by
      intro a ha; exact of_decide_eq_true (List.mem_filter.mp ha).2)
    have capL := flatCap L f bound (by
      intro a ha
      have h := local_budget (n:=n) (a:=a) nd sep nz
      have member : a.2∈T := of_decide_eq_true (List.mem_filter.mp ha).2
      have eqn := List.length_erase_of_mem member
      have positive : 0<T.length := by simp [T]
      have eq : Ds.length-(T.erase a.2).length=Ds.length+1-T.length := by omega
      change (f a).length≤n^(Ds.length-(T.erase a.2).length) at h
      rw [eq] at h; exact h)
    have leftCost := Nat.le_trans capL (Nat.mul_le_mul_right bound lcount)
    have rsub : live.Sublist roots := List.filter_sublist.trans List.filter_sublist
    have livepair (a : RootPair) (ha : a∈live) : a∈roots := rsub.subset ha
    have liveWitness (a : RootPair) (ha : a∈live) :
        (a.2∉T) ∧ ∃w∈tuples (Ds.map (sites n a.1)),∀q∈T,q∈w := by
      obtain ⟨ar,nonempty⟩ := List.mem_filter.mp ha
      have no : a.2∉T := by simpa [b] using (List.mem_filter.mp ar).2
      have act : (choices n Ds T a).isEmpty=false := by simpa [f] using nonempty
      obtain ⟨w,hw,h⟩ := witness act
      exact ⟨no,w,hw,fun q hq=>(List.mem_cons.mp (h q hq)).resolve_left (by intro e; exact no (e ▸ hq))⟩
    let dirsThrough := Ds.flatMap (fun e=>lineSites n e t)
    have qcount := filtered_coord (n:=n) (c:=c) dn live rsub true dirsThrough (by
      intro a ha
      obtain ⟨_,w,hw,cover⟩ := liveWitness a ha
      obtain ⟨M,hm,h⟩ := tuple_member hw (cover t (by simp [T]))
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
      have lt : parallel e a.1 t := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2
      exact List.mem_flatMap.mpr ⟨e,he,List.mem_filter.mpr ⟨(pair_spec (livepair a ha)).1,decide_eq_true (lineSym lt)⟩⟩)
    have dirsCap := flatCap Ds (fun e=>lineSites n e t) n (fun e he=>line_choice_count t e (nz e he))
    have rcount := Nat.le_trans qcount dirsCap
    have fm : live.flatMap f=R.flatMap f := flatActive R f
    have rightCost : (R.flatMap f).length≤Ds.length*bound := by
      rw [←fm]
      by_cases small : T.length≤Ds.length
      · have h := flatCap live f (n^(Ds.length-T.length)) (by
          intro a ha
          have no := (liveWitness a ha).1
          have v := local_budget (n:=n) (a:=a) nd sep nz
          have eqn : T.erase a.2=T := List.erase_of_not_mem no
          change (f a).length≤n^(Ds.length-(T.erase a.2).length) at v
          rwa [eqn] at v)
        have j := Nat.le_trans h (Nat.mul_le_mul_right _ rcount)
        have ex : Ds.length+1-T.length=(Ds.length-T.length)+1 := by omega
        unfold bound; rw [ex,Nat.pow_succ]; simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using j
      · have nil : live=[] := by
          cases e : live with
          | nil => rfl
          | cons a xs =>
            have mem : a∈live := by simp [e]
            obtain ⟨_,w,hw,sub⟩ := liveWitness a mem
            have lc := card T w nd sub
            have sz := tuple_length hw
            rw [List.length_map] at sz
            exact False.elim (small (by omega))
        simp [nil]
    change (roots.flatMap f).length≤(T.length+Ds.length)*bound
    change (roots.flatMap f).length=(L.flatMap f).length+(R.flatMap f).length at decomp
    rw [decomp,Nat.add_mul]; omega

/-- All ordered subsets of the optional old-mark directions. -/
def roles : List GridPoint→List (List GridPoint)
  | [] => [[]]
  | d::D => roles D ++ (roles D).map (d::·)

private theorem roles_count (D : List GridPoint) : (roles D).length=2^D.length := by
  induction D with
  | nil => rfl
  | cons d D ih => simp [roles,ih,Nat.pow_succ]; omega

private theorem roles_sublist {D ds : List GridPoint} (h : ds∈roles D) : ds.Sublist D := by
  induction D generalizing ds with
  | nil => simp [roles] at h; simp [h]
  | cons d D ih =>
    rcases List.mem_append.mp h with old|added
    · exact (ih old).cons d
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp added; exact (ih hr).cons₂ d

abbrev AxisAssignment := RootPair × List GridPoint

def axisAssignments (n : Nat) (d : GridPoint) (c : Int) (ds : List GridPoint) : List AxisAssignment :=
  (pairs n d c).flatMap (fun r=>(tuples (ds.map (sites n r.1))).map (fun w=>(r,w)))

private theorem actual_spec {n d c ds a} (h : a∈axisAssignments n d c ds) :
    a.1∈pairs n d c ∧ a.2∈tuples (ds.map (sites n a.1.1)) := by
  obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
  exact ⟨hr,hw⟩

private theorem filtered_assignments (n d c ds T) :
    ((axisAssignments n d c ds).filter (fun a=>contains T (a.1.2::a.2))).length=
      ((pairs n d c).flatMap (choices n ds T)).length := by
  unfold axisAssignments; rw [List.filter_flatMap,List.length_flatMap,List.length_flatMap]
  congr 1; apply List.map_congr_left; intro a _
  rw [List.filter_map,List.length_map]; rfl

private theorem abs_nonneg (x : Rat) : 0≤absRat x := by unfold absRat; split <;> grind only
private theorem abs_prod (a b : Rat) : absRat (a*b)=absRat a*absRat b := by
  by_cases ha : 0≤a <;> by_cases hb : 0≤b
  · have m := Rat.mul_nonneg ha hb
    simp only [absRat,ha,hb,m,if_true]
  · have m := Rat.mul_nonneg ha (show 0≤-b by grind only)
    unfold absRat; split <;> grind only
  · have m := Rat.mul_nonneg (show 0≤-a by grind only) hb
    unfold absRat; split <;> grind only
  · have m := Rat.mul_nonneg (show 0≤-a by grind only) (show 0≤-b by grind only)
    unfold absRat; split <;> grind only

/-- The factor at a selected role is the change from its empty value 1. -/
def productFactors (K : RootPair→GridPoint→GridPoint→Rat) (i : RootPair) : List GridPoint→List GridPoint→Rat
  | d::ds,q::qs => (K i d q-1)*productFactors K i ds qs
  | _,_ => 1

private theorem factors_le (K : RootPair→GridPoint→GridPoint→Rat) (i : RootPair) (ds : List GridPoint) (w : List GridPoint)
    {H : Rat} (hH : 1≤H) (hK : ∀d q,0≤K i d q ∧ K i d q≤H) :
    absRat (productFactors K i ds w)≤H^ds.length := by
  have pos : 0≤H := by grind only
  have pow1 (j : Nat) : 1≤H^j := by
    induction j with
    | zero => rw [Rat.pow_zero]; exact Rat.le_refl
    | succ j ih =>
      rw [Rat.pow_succ]
      apply Rat.le_trans ih
      simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hH (Rat.pow_nonneg (n:=j) pos)
  induction ds generalizing w with
  | nil => simp only [productFactors,List.length_nil,Rat.pow_zero]; decide
  | cons d ds ih =>
    cases w with
    | nil => simpa [productFactors,absRat] using pow1 (d::ds).length
    | cons q ws =>
      have ab : absRat (K i d q-1) ≤ H := by have := hK d q; unfold absRat; split <;> grind only
      have h := Rat.mul_le_mul_of_nonneg_right ab (abs_nonneg (productFactors K i ds ws))
      have k := Rat.mul_le_mul_of_nonneg_left (ih ws) pos
      simp only [productFactors,abs_prod,List.length_cons,Rat.pow_succ]; grind only

def axisTerm (K : RootPair→GridPoint→GridPoint→Rat) (own : RootPair→Rat)
    (keep : List GridPoint→Bool) (ds : List GridPoint) (a : AxisAssignment) : Monomial GridPoint :=
  ⟨a.1.2::a.2,if keep (a.1.2::a.2) then own a.1*productFactors K a.1 ds a.2 else 0⟩

def axisPolynomial (n : Nat) (d : GridPoint) (c : Int) (D : List GridPoint)
    (K : RootPair→GridPoint→GridPoint→Rat) (own : RootPair→Rat)
    (keep : List GridPoint→Bool) : List (Monomial GridPoint) :=
  (roles D).flatMap (fun ds=>(axisAssignments n d c ds).map (axisTerm K own keep ds))

private theorem sum_bound_card {α : Type} (xs : List α) (g : α→Rat) (p : α→Bool) (B : Rat)
    (h : ∀a∈xs,g a ≤ if p a then B else 0) : sumF xs g ≤ ((xs.filter p).length:Rat)*B := by
  induction xs with
  | nil => change (0:Rat)≤0*B; rw [Rat.zero_mul]; exact Rat.le_refl
  | cons a xs ih =>
    have k := h a (by simp)
    have j := ih (fun b hb=>h b (by simp [hb]))
    cases e : p a <;> simp [e,sumF] at k j ⊢ <;> grind only

private theorem sum_over_map {α β : Type} (xs : List α) (f : α→β) (g : β→Rat) :
    sumF (xs.map f) g=sumF xs (fun x=>g (f x)) := by simp [sumF,List.map_map,Function.comp_def]

private theorem sum_append {α : Type} (xs ys : List α) (f : α→Rat) :
    sumF (xs++ys) f = sumF xs f + sumF ys f := by
  induction xs with
  | nil => simp [sumF,Rat.zero_add]
  | cons a xs ih => simp only [sumF,List.cons_append,List.map_cons,List.sum_cons] at *; grind only

private theorem sum_over_flat {α β : Type} (xs : List α) (f : α→List β) (g : β→Rat) :
    sumF (xs.flatMap f) g=sumF xs (fun x=>sumF (f x) g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,sum_append,ih]; rfl

private theorem pow_mono (H : Rat) (hH : 1≤H) {d k : Nat} (hd : d≤k) : H^d≤H^k := by
  have hp : 0≤H := by grind only
  have grow (j : Nat) : H^j≤H^(j+1) := by
    rw [Rat.pow_succ]; simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left hH (Rat.pow_nonneg (n:=j) hp)
  have move (r : Nat) : H^d≤H^(d+r) := by
    induction r with
    | zero => exact Rat.le_refl
    | succ r ih => exact Rat.le_trans ih (grow _)
  have e : d+(k-d)=k := by omega
  simpa only [e] using move (k-d)

private theorem term_cap (K : RootPair→GridPoint→GridPoint→Rat) (own : RootPair→Rat) (keep : List GridPoint→Bool)
    (ds : List GridPoint) (a : AxisAssignment) {H : Rat} (hH : 1≤H) (hd : ds.length≤4)
    (hK : ∀i d q,0≤K i d q ∧ K i d q≤H) (hown : ∀i,0≤own i ∧ own i≤H) :
    absRat (axisTerm K own keep ds a).coeff≤H^5 := by
  have hp : 0≤H := by grind only
  have h := Rat.le_trans (factors_le K a.1 ds a.2 hH (hK _)) (pow_mono H hH hd)
  cases e : keep (a.1.2::a.2) with
  | false => simpa [axisTerm,e,absRat] using Rat.pow_nonneg (n:=5) hp
  | true =>
    have ab : absRat (own a.1)≤H := by have h := hown a.1; simp [absRat,h.1,h.2]
    have k := Rat.mul_le_mul_of_nonneg_right ab (abs_nonneg (productFactors K a.1 ds a.2))
    have j := Rat.mul_le_mul_of_nonneg_left h hp
    simp only [axisTerm,e,if_true,abs_prod,Rat.pow_succ (n:=4)]; grind only

private theorem cast_power (n k : Nat) : ((n^k:Nat):Rat)=(n:Rat)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ,Rat.natCast_mul,ih,Rat.pow_succ]

private theorem tuples_no_repeat {n ds p w} (sep : (ds : List GridPoint).Pairwise nonparallel)
    (hw : w∈tuples (ds.map (sites n p))) : w.Nodup := by
  induction ds generalizing w with
  | nil => simp [tuples] at hw; simp [hw]
  | cons a ds ih =>
    obtain ⟨x,hx,xx⟩ := List.mem_flatMap.mp hw
    obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp xx
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (List.pairwise_cons.mp sep).2 hr⟩
    intro bad; obtain ⟨M,hm,hit⟩ := tuple_member hr bad
    exact (List.pairwise_cons.mp (slots_apart (n:=n) (p:=p) sep)).1 M hm x hx hit

private theorem actual_degree {n d c ds a} (h : a∈axisAssignments n d c ds) (sep : ds.Pairwise nonparallel)
    (avoid : ∀e∈ds,nonparallel d e) : (a.1.2::a.2).Nodup ∧ (a.1.2::a.2).length=ds.length+1 := by
  obtain ⟨hr,hw⟩ := actual_spec h
  have pp := pair_spec hr
  refine ⟨List.nodup_cons.mpr ⟨?_,tuples_no_repeat sep hw⟩,?_⟩
  · intro old
    obtain ⟨M,hm,hh⟩ := tuple_member hw old
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    have ownLine := (reflSym pp.2.2.2).1
    have freeLine : parallel e a.1.1 a.1.2 := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hh).1).2
    exact pp.2.2.1 (line_intersection_unique (avoid e he) ownLine (zeroLine d _) freeLine (zeroLine e _))
  · have len := tuple_length hw; rw [List.length_map] at len; simp [len]

theorem axis_polynomial_degree (n d c D K own keep) (dim : D.length≤4)
    (sep : D.Pairwise nonparallel) (avoid : ∀e∈D,nonparallel d e) {t : Monomial GridPoint}
    (ht : t∈axisPolynomial n d c D K own keep) : t.support.Nodup ∧ t.support.length≤5 := by
  obtain ⟨ds,hd,hs⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  have sub := roles_sublist hd
  have l := sub.length_le
  have h := actual_degree ha (sep.sublist sub) (fun e he=>avoid e (sub.subset he))
  exact ⟨h.1,by change (a.1.2::a.2).length≤5; omega⟩

/-- Original, unconditioned coefficient budgets for every ordinary or
special reflection axis. A general upper bound H^5 covers both cases. -/
theorem axis_coefficient_bounds (n : Nat) (d : GridPoint) (c : Int) (D : List GridPoint)
    (K : RootPair→GridPoint→GridPoint→Rat) (own : RootPair→Rat)
    (keep : List GridPoint→Bool) {H : Rat} (hH : 1≤H)
    (dn : d.x≠0 ∨ d.y≠0) (dim : D.length≤4) (sep : D.Pairwise nonparallel)
    (nz : ∀e∈D,e.x≠0 ∨ e.y≠0) (avoid : ∀e∈D,nonparallel d e)
    (hK : ∀r e q,0≤K r e q ∧ K r e q≤H) (hown : ∀r,0≤own r ∧ own r≤H)
    (T : List GridPoint) (tnd : T.Nodup) (v : Nat) :
    rawMass (axisPolynomial n d c D K own keep) v T≤rawBudget (n:Rat) (144*H^5) v T := by
  let B : Rat := H^5
  have hB : 0≤B := Rat.pow_nonneg (by grind only)
  let per : Rat := (if T.isEmpty then (n:Rat) else 9)*((n:Rat)^(v-T.length))*B
  have npos : 0≤(n:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have ppos := Rat.pow_nonneg (n:=v-T.length) npos
  have hper : 0≤per := by
    apply Rat.mul_nonneg _ hB; apply Rat.mul_nonneg _ ppos; split; exact npos; decide
  let g := fun (t : Monomial GridPoint)=> if t.support.length=v ∧ contains T t.support then absRat t.coeff else 0
  change sumF ((roles D).flatMap _) g ≤ _
  rw [sum_over_flat]
  have upper (ds : List GridPoint) (mem : ds∈roles D) :
      sumF ((axisAssignments n d c ds).map (axisTerm K own keep ds)) g≤per := by
    rw [sum_over_map]
    have sub := roles_sublist mem
    have dl := Nat.le_trans sub.length_le dim
    have sep' := sep.sublist sub
    have av := fun e (he : e∈ds)=>avoid e (sub.subset he)
    by_cases feasible : ds.length+1=v ∧ T.length≤v
    · have h := sum_bound_card (axisAssignments n d c ds) (fun a=>g (axisTerm K own keep ds a))
          (fun a=>contains T (a.1.2::a.2)) B (by
        intro a _
        change (if (a.1.2::a.2).length=v ∧ contains T (a.1.2::a.2) then absRat (axisTerm K own keep ds a).coeff else 0)≤
          (if contains T (a.1.2::a.2) then B else 0)
        cases v' : contains T (a.1.2::a.2) with
        | false => simp only [Bool.false_eq_true,and_false,if_false]; exact Rat.le_refl
        | true => simp only [and_true,if_true]; split
                  · exact term_cap K own keep ds a hH dl hK hown
                  · exact hB)
      rw [filtered_assignments] at h
      have count := axis_assignment_budget n d c ds T dn tnd sep' (fun e he=>nz e (sub.subset he))
      have dc : (if T.isEmpty then n else T.length+ds.length)≤(if T.isEmpty then n else 9) := by
        split <;> omega
      have ub := Nat.le_trans count (Nat.mul_le_mul_right _ dc)
      rw [feasible.1] at ub
      have cast := Rat.natCast_le_natCast.mpr ub
      rw [Rat.natCast_mul,cast_power] at cast
      have e : ((if T.isEmpty then n else 9 : Nat):Rat)=(if T.isEmpty then (n:Rat) else 9) := by split <;> rfl
      rw [e] at cast; exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right cast hB)
    · have h := sum_bound_card (axisAssignments n d c ds) (fun a=>g (axisTerm K own keep ds a)) (fun _=>false) (0:Rat) (by
        intro a ha
        have sz := (actual_degree ha sep' av).2
        have no : ¬((a.1.2::a.2).length=v ∧ contains T (a.1.2::a.2)=true) := by
          rintro ⟨l,t⟩
          have cap := card T (a.1.2::a.2) tnd (by simpa [contains] using t)
          exact feasible ⟨by omega,by omega⟩
        simp only [g,axisTerm,no,if_false,Bool.false_eq_true]; exact Rat.le_refl)
      rw [Rat.mul_zero] at h; exact Rat.le_trans h hper
  have k := sum_bound_card (roles D) _ (fun _=>true) per (fun ds h=>by simpa using upper ds h)
  have fl : ((roles D).filter (fun _=>true))=roles D := List.filter_eq_self.mpr (by simp)
  rw [fl,roles_count] at k
  have cv : 2^D.length≤16 := Nat.le_trans (Nat.pow_le_pow_right (by decide) dim) (by decide)
  have con := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cv) hper
  apply Rat.le_trans (Rat.le_trans k con)
  have nonnegProd := Rat.mul_nonneg (Rat.mul_nonneg npos ppos) hB
  change 16*per≤_
  unfold per rawBudget; cases T.isEmpty <;> simp only [Bool.false_eq_true,if_false,if_true] <;> unfold B at * <;> grind only

private theorem sumEq {α : Type} (xs : List α) (f g : α→Rat) (h : ∀x∈xs,f x=g x) :
    sumF xs f=sumF xs g := congrArg List.sum (List.map_congr_left h)

private theorem sumAdd {α : Type} (xs : List α) (f g : α→Rat) :
    sumF xs (fun x => f x+g x)=sumF xs f+sumF xs g := by
  induction xs with
  | nil => change 0 = (0:Rat)+0; grind only
  | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons] at *; grind only

private theorem sumScale {α : Type} (xs : List α) (c : Rat) (f : α→Rat) :
    sumF xs (fun x => c*f x)=c*sumF xs f := by
  induction xs with
  | nil => simp [sumF]
  | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons] at *; grind only

private theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α→β→Rat) :
    sumF xs (fun x => sumF ys (f x))=sumF ys (fun y => sumF xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    have zero (ls : List β) : sumF ls (fun _=>(0:Rat))=0 := by
      induction ls with
      | nil => rfl
      | cons x xs ih => simp only [sumF,List.map_cons,List.sum_cons,Rat.zero_add] at *; exact ih
    exact (zero ys).symm
  | cons x xs ih =>
    change sumF ys (f x)+sumF xs (fun x => sumF ys (f x)) =
      sumF ys (fun y => f x y+sumF xs (fun x => f x y))
    rw [sumAdd,ih]

def products (f : GridPoint→Rat) : List GridPoint→Rat
  | []=>1
  | d::ds=>f d*products f ds

private theorem occurs_cons (a : GridPoint) (w o : List GridPoint) :
    occurs (a::w) o=occurs [a] o*occurs w o := by
  unfold occurs
  cases ha : decide (a∈o) <;> cases hw : w.all (fun q=>decide (q∈o)) <;> simp [ha,hw]

def lineMoment (n : Nat) (K : RootPair→GridPoint→GridPoint→Rat) (o : List GridPoint)
    (r : RootPair) (e : GridPoint) : Rat :=
  sumF (sites n r.1 e) (fun q=>(K r e q-1)*occurs [q] o)

private theorem full_product (D : List GridPoint) (f : GridPoint→Rat) :
    sumF (roles D) (products f)=products (fun e=>1+f e) D := by
  induction D with
  | nil => simp [roles,products,sumF,Rat.add_zero]
  | cons e D i =>
    rw [roles,sum_append,sum_over_map]
    change sumF (roles D) (products f)+sumF (roles D) (fun w=>f e*products f w) = (1+f e)*products (fun e=>1+f e) D
    rw [sumScale,i]; grind only

private theorem evaluated_branch (n : Nat) (K : RootPair→GridPoint→GridPoint→Rat)
    (o : List GridPoint) (i : RootPair) (ds : List GridPoint) :
    sumF (tuples (ds.map (sites n i.1))) (fun w=>productFactors K i ds w*occurs w o) =
      products (lineMoment n K o i) ds := by
  induction ds with
  | nil => simp [tuples,productFactors,products,occurs,sumF,Rat.add_zero]
  | cons d ds ih =>
    simp only [List.map_cons,tuples,sum_over_flat,products]
    have point (q : GridPoint) :
        sumF ((tuples (ds.map (sites n i.1))).map (q::·))
          (fun w=>productFactors K i (d::ds) w*occurs w o)=
        ((K i d q-1)*occurs [q] o)*products (lineMoment n K o i) ds := by
      rw [sum_over_map,←ih,←sumScale]
      apply sumEq; intro w _
      rw [productFactors,occurs_cons]; grind only
    rw [sumEq _ _ _ (fun q _=>point q)]
    unfold lineMoment
    rw [Rat.mul_comm,←sumScale]
    apply sumEq; intro q _; grind only

/-- The actual product for an axis resource: one compulsory reflected
old site, the factor for its own direction if special, and each
unfrozen weighted line through the root. -/
def axisTest (n : Nat) (d : GridPoint) (c : Int) (D : List GridPoint)
    (K : RootPair→GridPoint→GridPoint→Rat) (own : RootPair→Rat) (o : List GridPoint) : Rat :=
  sumF (pairs n d c) (fun r=>(own r*occurs [r.2] o)*products (fun e=>1+lineMoment n K o r e) D)

theorem evaluate_axis (n : Nat) (d : GridPoint) (c : Int) (D : List GridPoint)
    (K : RootPair→GridPoint→GridPoint→Rat) (own : RootPair→Rat) (o : List GridPoint)
    (keep : List GridPoint→Bool) (out : ∀S,keep S=false→occurs S o=0) :
    evaluate (axisPolynomial n d c D K own keep) o=axisTest n d c D K own o := by
  let term := fun (ds : List GridPoint) (a : AxisAssignment) => axisTerm K own keep ds a
  have branch (ds : List GridPoint) :
      sumF ((axisAssignments n d c ds).map (term ds)) (fun t=>t.coeff*occurs t.support o)=
        sumF (pairs n d c) (fun r=>(own r*occurs [r.2] o)*products (lineMoment n K o r) ds) := by
    rw [sum_over_map]; unfold axisAssignments; rw [sum_over_flat]
    apply sumEq; intro r _; rw [sum_over_map,←evaluated_branch,←sumScale]
    apply sumEq; intro w _
    cases e : keep (r.2::w) with
    | false =>
      have z := out _ e
      have h := occurs_cons r.2 w o
      simp [term,axisTerm,e]; grind only
    | true => simp [term,axisTerm,e]; rw [occurs_cons r.2 w o]; grind only
  unfold evaluate axisPolynomial axisTest; rw [sum_over_flat]
  rw [sumEq _ _ _ (fun ds _=>branch ds),exchange]
  apply sumEq; intro r _
  change sumF (roles D) (fun ds=>(own r*occurs [r.2] o)*products (lineMoment n K o r) ds)=_
  rw [sumScale,full_product]

open RowConditional

/-- Conditional variance for all ordinary and special actual square-grid
reflection-axis tests. The only probabilistic input is the first matching's
unconditional inclusion law, together with its stated matching support. -/
theorem weighted_axis_conditional_variance (n : Nat) (d : GridPoint) (c : Int) (D dirs J : List GridPoint)
    (K : RootPair→GridPoint→GridPoint→Rat) (own : RootPair→Rat) (law : FiniteLaw GridPoint) {H mu eps : Rat}
    (hn : 1≤n) (hH : 1≤H) (hmu : 0≤mu ∧ mu≤1) (he : 0≤eps ∧ 2*eps≤1) (small : (n:Rat)*mu≤1)
    (dn : d.x≠0 ∨ d.y≠0) (dim : D.length≤4) (sep : D.Pairwise nonparallel)
    (nz : ∀e∈D,e.x≠0 ∨ e.y≠0) (avoids : ∀e∈D,nonparallel d e)
    (hK : ∀r e q,0≤K r e q ∧ K r e q≤H) (hown : ∀r,0≤own r ∧ own r≤H)
    (dirsNz : ∀e∈dirs,e.x≠0 ∨ e.y≠0) (jnd : J.Nodup) (jok : gridOK n dirs J=true)
    (support : ∀o∈law.outcomes,gridOK n dirs o=true) (pos : 0<inclusion law J)
    (source : SourceLaw law (gridOK n dirs) mu eps (J.length+10)) :
    mean (conditionalLaw law J pos) (fun o=>(axisTest n d c D K own o-proxy (axisPolynomial n d c D K own (gridOK n dirs)) mu)^2) ≤
      2*varianceCost (n:Rat) dirs.length eps ((((1+J.length)^5:Nat):Rat)*(144*H^5))+
      2*(((((1+J.length)^5:Nat):Rat)+(neighborhood n dirs J).length*mu)*(6*(144*H^5)))^2 := by
  let terms := axisPolynomial n d c D K own (gridOK n dirs)
  have hp : 0≤H^5 := Rat.pow_nonneg (by grind only)
  have b := grid_clipping_from_coefficients n dirs J terms law (A₀:=144*H^5) hn (by grind only) hmu he small
    (fun t ht=>axis_polynomial_degree n d c D K own _ dim sep avoids ht) (by
      intro t ht bad
      obtain ⟨ds,_,f⟩ := List.mem_flatMap.mp ht
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp f
      change gridOK n dirs (a.1.2::a.2)=false at bad; simp [axisTerm,bad])
    (fun T tnd v=>axis_coefficient_bounds n d c D K own _ hH dn dim sep nz avoids hK hown T tnd v)
    dirsNz jnd jok support pos source
  have equiv : mean (conditionalLaw law J pos) (fun o=>(evaluate terms o-proxy terms mu)^2)=
      mean (conditionalLaw law J pos) (fun o=>(axisTest n d c D K own o-proxy terms mu)^2) := by
    unfold mean
    apply sumEq; intro o ho
    have good := support o (List.mem_filter.mp ho).1
    have nod (S : List GridPoint) (bad : gridOK n dirs S=false) : occurs S o=0 := by
      have sub : ¬∀x∈S,x∈o := by
        intro incl
        have admissible : gridOK n dirs S=true := by
          unfold gridOK at *
          simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true] at good ⊢
          exact ⟨fun p h=>good.1 p (incl p h),fun p hp q hq=>good.2 p (incl p hp) q (incl q hq)⟩
        rw [admissible] at bad; contradiction
      simp [occurs,sub]
    have eqn : evaluate terms o=axisTest n d c D K own o := evaluate_axis n d c D K own o (gridOK n dirs) nod
    dsimp only; rw [eqn]
  rw [←equiv]; exact b

namespace AllLine

private theorem intersection_size {n : Nat} {p q d e : GridPoint} (cross : nonparallel d e) :
    ((lineSites n d p).filter (fun r=>decide (parallel e q r))).length≤1 := by
  let pts := (lineSites n d p).filter (fun r=>decide (parallel e q r))
  have nd : pts.Nodup := ((gridRows_nodup n 0 n).sublist (List.filter_sublist (p:=fun r=>decide (parallel d p r)))).sublist List.filter_sublist
  by_cases ex : ∃r,r∈pts
  · obtain ⟨r,hr⟩ := ex
    have condition {v} (h : v∈pts) : parallel d p v ∧ parallel e q v :=
      ⟨of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2,of_decide_eq_true (List.mem_filter.mp h).2⟩
    have m := card pts [r] nd (by
      intro x hx
      have w := line_intersection_unique cross (condition hx).1 (condition hr).1 (condition hx).2 (condition hr).2
      simp [w])
    exact m
  · have nil : pts=[] := by cases e : pts with | nil => rfl | cons x xs => exact False.elim (ex ⟨x,by simp [e]⟩)
    change pts.length≤1; simp [nil]

def picks (n : Nat) (ds T : List GridPoint) (p : GridPoint) : List (List GridPoint) :=
  (tuples (ds.map (sites n p))).filter (fun w=>contains T w)

theorem any_line_assignment_budget (n : Nat) (p d : GridPoint) (Ds T : List GridPoint)
    (dn : d.x≠0 ∨ d.y≠0) (nd : T.Nodup) (sep : Ds.Pairwise nonparallel)
    (nz : ∀e∈Ds,e.x≠0 ∨ e.y≠0) (outside : ∀e∈Ds,nonparallel d e) :
    ((lineSites n d p).flatMap (picks n Ds T)).length≤
      (if T.isEmpty then n else Ds.length)*n^(Ds.length-T.length) := by
  let L := lineSites n d p
  let f := picks n Ds T
  have cap (r : GridPoint) : (f r).length≤n^(Ds.length-T.length) := by
    have k := pinned_tuples (Ds.map (sites n r)) T n (slots_apart sep)
      (by intro M hx; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx; exact slot_nd n r e)
      (by intro M hx; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx; exact Nat.le_trans (List.length_filter_le _ _) (line_choice_count r e (nz e he))) nd
    simpa [f,picks] using k
  cases T with
  | nil =>
    have k := flatCap L f (n^(Ds.length-0)) (fun r _=>cap r)
    exact Nat.le_trans k (Nat.mul_le_mul_right _ (line_choice_count p d dn))
  | cons t ts =>
    let good := L.filter (fun r=> !(f r).isEmpty)
    let targets := Ds.flatMap fun e=>L.filter (fun r=>decide (parallel e t r))
    have size := flatCap Ds (fun e=>L.filter (fun r=>decide (parallel e t r))) 1 (fun e he=>intersection_size (outside e he))
    have ndL : L.Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
    have smaller := card good targets (ndL.sublist List.filter_sublist) (by
      intro r hr; obtain ⟨inL,active⟩ := List.mem_filter.mp hr
      obtain ⟨w,hw⟩ : ∃w,w∈f r := by cases e : f r with
        | nil => simp [e] at active
        | cons x xs => exact ⟨x,by simp⟩
      obtain ⟨tw,ws⟩ := List.mem_filter.mp hw
      have tt : t∈w := by
        have h : ∀x∈t::ts,x∈w := by simpa [contains] using ws
        exact h t (by simp)
      obtain ⟨M,m,mw⟩ := tuple_member tw tt
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
      have l : parallel e r t := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp mw).1).2
      exact List.mem_flatMap.mpr ⟨e,he,List.mem_filter.mpr ⟨inL,decide_eq_true (lineSym l)⟩⟩)
    have nb : good.length≤Ds.length := Nat.le_trans smaller (by simpa [targets] using size)
    have total := flatCap good f (n^(Ds.length-(t::ts).length)) (fun r _=>cap r)
    have eqn := flatActive L f
    change (L.flatMap f).length≤Ds.length*n^(Ds.length-(t::ts).length)
    rw [←eqn]; exact Nat.le_trans total (Nat.mul_le_mul_right _ nb)

abbrev LineAssignment := GridPoint × List GridPoint

def lineAssignments (n : Nat) (base d : GridPoint) (ds : List GridPoint) : List LineAssignment :=
  (lineSites n d base).flatMap (fun p=>(tuples (ds.map (sites n p))).map (fun w=>(p,w)))

private theorem line_spec {n d base ds a} (h : a∈lineAssignments n base d ds) :
    a.1∈lineSites n d base ∧ a.2∈tuples (ds.map (sites n a.1)) := by
  obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m; exact ⟨hr,hw⟩

private theorem filtered_lines (n base d ds T) :
    ((lineAssignments n base d ds).filter (fun a=>contains T a.2)).length=
      ((lineSites n d base).flatMap (picks n ds T)).length := by
  unfold lineAssignments; rw [List.filter_flatMap,List.length_flatMap,List.length_flatMap]
  congr 1; apply List.map_congr_left; intro a _
  rw [List.filter_map,List.length_map]; rfl

def liftK (K : GridPoint→GridPoint→GridPoint→Rat) (r : RootPair) := K r.1

def lineTerm (K : GridPoint→GridPoint→GridPoint→Rat) (own : GridPoint→Rat)
    (keep : List GridPoint→Bool) (ds : List GridPoint) (a : LineAssignment) : Monomial GridPoint :=
  ⟨a.2,if keep a.2 then own a.1*productFactors (liftK K) (a.1,a.1) ds a.2 else 0⟩

def linePolynomial (n : Nat) (base d : GridPoint) (D : List GridPoint)
    (K : GridPoint→GridPoint→GridPoint→Rat) (own : GridPoint→Rat)
    (keep : List GridPoint→Bool) : List (Monomial GridPoint) :=
  (roles D).flatMap (fun ds=>(lineAssignments n base d ds).map (lineTerm K own keep ds))

private theorem line_cap (K : GridPoint→GridPoint→GridPoint→Rat) (own : GridPoint→Rat) (keep : List GridPoint→Bool)
    (ds : List GridPoint) (a : LineAssignment) {H : Rat} (hH : 1≤H) (hd : ds.length≤4)
    (hK : ∀r e q,0≤K r e q ∧ K r e q≤H) (hown : ∀r,0≤own r ∧ own r≤H) :
    absRat (lineTerm K own keep ds a).coeff≤H^5 := by
  have h := term_cap (liftK K) (fun r=>own r.1) (fun _=>keep a.2) ds ((a.1,a.1),a.2) hH hd
    (fun r=>hK r.1) (fun r=>hown r.1)
  exact h

private theorem line_degree {n base d ds a} (h : a∈lineAssignments n base d ds) (sep : ds.Pairwise nonparallel) :
    a.2.Nodup ∧ a.2.length=ds.length := by
  have w := (line_spec h).2; exact ⟨tuples_no_repeat sep w,by simpa using tuple_length w⟩

theorem line_polynomial_degree (n base d D K own keep) (dim : D.length≤4)
    (sep : D.Pairwise nonparallel) {t : Monomial GridPoint} (ht : t∈linePolynomial n base d D K own keep) :
    t.support.Nodup ∧ t.support.length≤5 := by
  obtain ⟨ds,hd,hs⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  have sub := roles_sublist hd
  have len := sub.length_le
  have h := line_degree ha (sep.sublist sub)
  exact ⟨h.1,by change a.2.length≤5; omega⟩

/-- Original, unconditioned coefficient budgets for every ordinary or
special heavy line, including each feasible value of a frozen record. -/
theorem line_coefficient_bounds (n : Nat) (base d : GridPoint) (D : List GridPoint)
    (K : GridPoint→GridPoint→GridPoint→Rat) (own : GridPoint→Rat)
    (keep : List GridPoint→Bool) {H : Rat} (hH : 1≤H)
    (dn : d.x≠0 ∨ d.y≠0) (dim : D.length≤4) (sep : D.Pairwise nonparallel)
    (nz : ∀e∈D,e.x≠0 ∨ e.y≠0) (avoid : ∀e∈D,nonparallel d e)
    (hK : ∀r e q,0≤K r e q ∧ K r e q≤H) (hown : ∀r,0≤own r ∧ own r≤H)
    (T : List GridPoint) (tnd : T.Nodup) (v : Nat) :
    rawMass (linePolynomial n base d D K own keep) v T≤rawBudget (n:Rat) (64*H^5) v T := by
  let B : Rat := H^5
  have hB : 0≤B := Rat.pow_nonneg (by grind only)
  let per : Rat := (if T.isEmpty then (n:Rat) else 4)*((n:Rat)^(v-T.length))*B
  have npos : 0≤(n:Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le _)
  have ppos := Rat.pow_nonneg (n:=v-T.length) npos
  have hper : 0≤per := by
    apply Rat.mul_nonneg _ hB; apply Rat.mul_nonneg _ ppos; split; exact npos; decide
  let g := fun (t : Monomial GridPoint)=> if t.support.length=v ∧ contains T t.support then absRat t.coeff else 0
  change sumF ((roles D).flatMap _) g ≤ _
  rw [sum_over_flat]
  have upper (ds : List GridPoint) (mem : ds∈roles D) :
      sumF ((lineAssignments n base d ds).map (lineTerm K own keep ds)) g≤per := by
    rw [sum_over_map]
    have sub := roles_sublist mem
    have dl := Nat.le_trans sub.length_le dim
    have sep' := sep.sublist sub
    have av := fun e (he : e∈ds)=>avoid e (sub.subset he)
    by_cases feasible : ds.length=v ∧ T.length≤v
    · have h := sum_bound_card (lineAssignments n base d ds) (fun a=>g (lineTerm K own keep ds a))
          (fun a=>contains T (a.2)) B (by
        intro a _
        change (if (a.2).length=v ∧ contains T (a.2) then absRat (lineTerm K own keep ds a).coeff else 0)≤
          (if contains T (a.2) then B else 0)
        cases v' : contains T (a.2) with
        | false => simp only [Bool.false_eq_true,and_false,if_false]; exact Rat.le_refl
        | true => simp only [and_true,if_true]; split
                  · exact line_cap K own keep ds a hH dl hK hown
                  · exact hB)
      rw [filtered_lines] at h
      have count := any_line_assignment_budget n base d ds T dn tnd sep' (fun e he=>nz e (sub.subset he)) av
      have dc : (if T.isEmpty then n else ds.length)≤(if T.isEmpty then n else 4) := by
        split <;> omega
      have ub := Nat.le_trans count (Nat.mul_le_mul_right _ dc)
      rw [feasible.1] at ub
      have cast := Rat.natCast_le_natCast.mpr ub
      rw [Rat.natCast_mul,cast_power] at cast
      have e : ((if T.isEmpty then n else 4 : Nat):Rat)=(if T.isEmpty then (n:Rat) else 4) := by split <;> rfl
      rw [e] at cast; exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_right cast hB)
    · have h := sum_bound_card (lineAssignments n base d ds) (fun a=>g (lineTerm K own keep ds a)) (fun _=>false) (0:Rat) (by
        intro a ha
        have sz := (line_degree ha sep').2
        have no : ¬((a.2).length=v ∧ contains T (a.2)=true) := by
          rintro ⟨l,t⟩
          have cap := card T (a.2) tnd (by simpa [contains] using t)
          exact feasible ⟨by omega,by omega⟩
        simp only [g,lineTerm,no,if_false,Bool.false_eq_true]; exact Rat.le_refl)
      rw [Rat.mul_zero] at h; exact Rat.le_trans h hper
  have k := sum_bound_card (roles D) _ (fun _=>true) per (fun ds h=>by simpa using upper ds h)
  have fl : ((roles D).filter (fun _=>true))=roles D := List.filter_eq_self.mpr (by simp)
  rw [fl,roles_count] at k
  have cv : 2^D.length≤16 := Nat.le_trans (Nat.pow_le_pow_right (by decide) dim) (by decide)
  have con := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cv) hper
  apply Rat.le_trans (Rat.le_trans k con)
  have nonnegProd := Rat.mul_nonneg (Rat.mul_nonneg npos ppos) hB
  change 16*per≤_
  unfold per rawBudget; cases T.isEmpty <;> simp only [Bool.false_eq_true,if_false,if_true] <;> unfold B at * <;> grind only

def lineTest (n : Nat) (base d : GridPoint) (D : List GridPoint)
    (K : GridPoint→GridPoint→GridPoint→Rat) (own : GridPoint→Rat) (o : List GridPoint) : Rat :=
  sumF (lineSites n d base) (fun p=>own p*products (fun e=>1+lineMoment n (liftK K) o (p,p) e) D)

theorem evaluate_line (n : Nat) (base d : GridPoint) (D : List GridPoint)
    (K : GridPoint→GridPoint→GridPoint→Rat) (own : GridPoint→Rat) (o : List GridPoint)
    (keep : List GridPoint→Bool) (out : ∀S,keep S=false→occurs S o=0) :
    evaluate (linePolynomial n base d D K own keep) o=lineTest n base d D K own o := by
  let term := fun (ds : List GridPoint) (a : LineAssignment) => lineTerm K own keep ds a
  have branch (ds : List GridPoint) :
      sumF ((lineAssignments n base d ds).map (term ds)) (fun t=>t.coeff*occurs t.support o)=
        sumF (lineSites n d base) (fun p=>own p*products (lineMoment n (liftK K) o (p,p)) ds) := by
    rw [sum_over_map]; unfold lineAssignments; rw [sum_over_flat]
    apply sumEq; intro p _; rw [sum_over_map,←evaluated_branch,←sumScale]
    apply sumEq; intro w _
    cases e : keep w with
    | false => simp [term,lineTerm,e,out _ e]
    | true => simp [term,lineTerm,e]; grind only
  unfold evaluate linePolynomial lineTest; rw [sum_over_flat]
  rw [sumEq _ _ _ (fun ds _=>branch ds),exchange]
  apply sumEq; intro p _
  change sumF (roles D) (fun ds=>own p*products (lineMoment n (liftK K) o (p,p)) ds)=_
  rw [sumScale,full_product]

/-- Conditional variance for all ordinary and special actual square-grid
resource-line tests. The only probabilistic input is the first matching's
unconditional inclusion law, together with its stated matching support. -/
theorem weighted_line_conditional_variance (n : Nat) (base d : GridPoint) (D dirs J : List GridPoint)
    (K : GridPoint→GridPoint→GridPoint→Rat) (own : GridPoint→Rat) (law : FiniteLaw GridPoint) {H mu eps : Rat}
    (hn : 1≤n) (hH : 1≤H) (hmu : 0≤mu ∧ mu≤1) (he : 0≤eps ∧ 2*eps≤1) (small : (n:Rat)*mu≤1)
    (dn : d.x≠0 ∨ d.y≠0) (dim : D.length≤4) (sep : D.Pairwise nonparallel)
    (nz : ∀e∈D,e.x≠0 ∨ e.y≠0) (avoids : ∀e∈D,nonparallel d e)
    (hK : ∀r e q,0≤K r e q ∧ K r e q≤H) (hown : ∀r,0≤own r ∧ own r≤H)
    (dirsNz : ∀e∈dirs,e.x≠0 ∨ e.y≠0) (jnd : J.Nodup) (jok : gridOK n dirs J=true)
    (support : ∀o∈law.outcomes,gridOK n dirs o=true) (pos : 0<inclusion law J)
    (source : SourceLaw law (gridOK n dirs) mu eps (J.length+10)) :
    mean (conditionalLaw law J pos) (fun o=>(lineTest n base d D K own o-proxy (linePolynomial n base d D K own (gridOK n dirs)) mu)^2) ≤
      2*varianceCost (n:Rat) dirs.length eps ((((1+J.length)^5:Nat):Rat)*(64*H^5))+
      2*(((((1+J.length)^5:Nat):Rat)+(neighborhood n dirs J).length*mu)*(6*(64*H^5)))^2 := by
  let terms := linePolynomial n base d D K own (gridOK n dirs)
  have hp : 0≤H^5 := Rat.pow_nonneg (by grind only)
  have b := grid_clipping_from_coefficients n dirs J terms law (A₀:=64*H^5) hn (by grind only) hmu he small
    (fun t ht=>line_polynomial_degree n base d D K own _ dim sep ht) (by
      intro t ht bad
      obtain ⟨ds,_,f⟩ := List.mem_flatMap.mp ht
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp f
      change gridOK n dirs (a.2)=false at bad; simp [lineTerm,bad])
    (fun T tnd v=>line_coefficient_bounds n base d D K own _ hH dn dim sep nz avoids hK hown T tnd v)
    dirsNz jnd jok support pos source
  have equiv : mean (conditionalLaw law J pos) (fun o=>(evaluate terms o-proxy terms mu)^2)=
      mean (conditionalLaw law J pos) (fun o=>(lineTest n base d D K own o-proxy terms mu)^2) := by
    unfold mean
    apply sumEq; intro o ho
    have good := support o (List.mem_filter.mp ho).1
    have nod (S : List GridPoint) (bad : gridOK n dirs S=false) : occurs S o=0 := by
      have sub : ¬∀x∈S,x∈o := by
        intro incl
        have admissible : gridOK n dirs S=true := by
          unfold gridOK at *
          simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true] at good ⊢
          exact ⟨fun p h=>good.1 p (incl p h),fun p hp q hq=>good.2 p (incl p hp) q (incl q hq)⟩
        rw [admissible] at bad; contradiction
      simp [occurs,sub]
    have eqn : evaluate terms o=lineTest n base d D K own o := evaluate_line n base d D K own o (gridOK n dirs) nod
    dsimp only; rw [eqn]
  rw [←equiv]; exact b

private theorem parallel_transfer {d e x y : GridPoint} (nz : d.x≠0 ∨ d.y≠0) (par : ¬nonparallel d e)
    (h : parallel d x y) : parallel e x y := by
  have eqn : d.x*e.y=d.y*e.x := by unfold nonparallel at par; omega
  unfold parallel at h ⊢
  have ex := congrArg (fun z : Int=>z*e.x) h
  have ey := congrArg (fun z : Int=>z*e.y) h
  have t₁ := congrArg (fun z : Int=>z*(y.x-x.x)) eqn
  have t₂ := congrArg (fun z : Int=>z*(y.y-x.y)) eqn
  rcases nz with dx|dy
  · have f : d.x*(e.x*(y.y-x.y)-e.y*(y.x-x.x))=0 := by grind only
    have v := (Int.mul_eq_zero.mp f).resolve_left dx; omega
  · have f : d.y*(e.x*(y.y-x.y)-e.y*(y.x-x.x))=0 := by grind only
    have v := (Int.mul_eq_zero.mp f).resolve_left dy; omega

private instance (d e : GridPoint) : Decidable (nonparallel d e) := by unfold nonparallel; infer_instance

/-- When a fixed point x is off the mark's allowed line, an extra parallel
incidence with x permits at most one choice of the mark, even when the
tested direction is parallel to the mark line. -/
theorem off_line_choices (n : Nat) (p x e g : GridPoint) (nz : g.x≠0 ∨ g.y≠0) (off : ¬parallel e p x) :
    ((sites n p e).filter (fun q=>decide (parallel g x q))).length≤1 := by
  by_cases div : nonparallel e g
  · have k := intersection_size (n:=n) (p:=p) (q:=x) div
    have sub : ((sites n p e).filter (fun q=>decide (parallel g x q))).Sublist
        ((lineSites n e p).filter (fun q=>decide (parallel g x q))) :=
      List.filter_sublist.filter _
    exact Nat.le_trans sub.length_le k
  · have gpar : ¬nonparallel g e := by unfold nonparallel at *; grind only
    have nil : (sites n p e).filter (fun q=>decide (parallel g x q))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro q hq hit
      have a : parallel e p q := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hq).1).2
      have b := parallel_transfer nz gpar (of_decide_eq_true hit)
      apply off; unfold parallel at *; grind only
    simp [nil]

def extraPair (n : Nat) (p e f g : GridPoint) : List (GridPoint × GridPoint) :=
  (sites n p e).flatMap (fun x=>((sites n p f).filter (fun y=>decide (parallel g x y))).map (fun y=>(x,y)))

/-- Two free marks on different lines and an additional heavy incidence
have only n simultaneous choices with the root fixed, instead of n². -/
theorem extra_pair_choices (n : Nat) (p e f g : GridPoint) (cross : nonparallel e f)
    (en : e.x≠0 ∨ e.y≠0) (gn : g.x≠0 ∨ g.y≠0) : (extraPair n p e f g).length≤n := by
  have limit := flatCap (sites n p e) (fun x=>((sites n p f).filter (fun y=>decide (parallel g x y))).map (fun y=>(x,y))) 1 (by
    intro x hx
    obtain ⟨ln,diff⟩ := List.mem_filter.mp hx
    have a : parallel e p x := of_decide_eq_true (List.mem_filter.mp ln).2
    have ne := of_decide_eq_true diff
    have off : ¬parallel f p x := by intro h; exact ne (line_intersection_unique cross a (zeroLine e p) h (zeroLine f p))
    rw [List.length_map]; exact off_line_choices n p x f g gn off)
  change (extraPair n p e f g).length≤(sites n p e).length*1 at limit
  rw [Nat.mul_one] at limit
  exact Nat.le_trans limit (Nat.le_trans (List.length_filter_le _ _) (line_choice_count p e en))

/-- The compulsory reflected mark of an axis is off all the free lines.
Its unintended incidence with a mark therefore has at most one possible
free endpoint, uniformly in the reflected pair. -/
theorem forced_extra_choices {n d c r} (pair : r∈pairs n d c) (e g : GridPoint)
    (cross : nonparallel d e) (gn : g.x≠0 ∨ g.y≠0) :
    ((sites n r.1 e).filter (fun q=>decide (parallel g r.2 q))).length≤1 := by
  have spec := pair_spec pair
  apply off_line_choices n r.1 r.2 e g gn
  intro h
  exact spec.2.2.1 (line_intersection_unique cross (reflSym spec.2.2.2).1 (zeroLine d _) h (zeroLine e _))

private theorem cartesian_nd {α : Type} {Ms : List (List α)} (nd : ∀M∈Ms,M.Nodup) : (tuples Ms).Nodup := by
  induction Ms with
  | nil => simp [tuples]
  | cons M Ms ih =>
    have Mnd := nd M (by simp)
    have tail := ih (fun N hN=>nd N (by simp [hN]))
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _; apply List.pairwise_map.mpr; exact tail.imp (by intro u v h eqn; exact h (List.cons.inj eqn).2)
    · apply Mnd.imp
      intro a b ne u hu v hv eqn
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hv
      exact ne (List.cons.inj eqn).1

private theorem unique_per_slot {α : Type} {Ms : List (List α)} (sep : Apart Ms) {w : List α} (hw : w∈tuples Ms)
    {M : List α} (hm : M∈Ms) {x y : α} (xw : x∈w) (yw : y∈w) (xm : x∈M) (ym : y∈M) : x=y := by
  induction Ms generalizing w with
  | nil => simp at hm
  | cons A Ms ih =>
    obtain ⟨a,ha,g⟩ := List.mem_flatMap.mp hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp g
    obtain ⟨z,s⟩ := List.pairwise_cons.mp sep
    have alone {q} (inA : q∈A) : q∉u := by
      intro qu; obtain ⟨N,hN,qn⟩ := tuple_member hu qu; exact z N hN q inA qn
    rcases List.mem_cons.mp hm with rfl|mt
    · have ex := (List.mem_cons.mp xw).resolve_right (alone xm)
      have ey := (List.mem_cons.mp yw).resolve_right (alone ym)
      exact ex.trans ey.symm
    · have not_a := z M mt a ha
      have xu := (List.mem_cons.mp xw).resolve_left (by intro eqn; exact not_a (eqn ▸ xm))
      have yu := (List.mem_cons.mp yw).resolve_left (by intro eqn; exact not_a (eqn ▸ ym))
      exact ih s hu mt xu yu

private theorem symmetric_cross (d e : GridPoint) (h : nonparallel d e) : nonparallel e d := by
  unfold nonparallel at *; grind only

private theorem distinct_heading {Ds : List GridPoint} (sep : Ds.Pairwise nonparallel) {e f : GridPoint}
    (em : e∈Ds) (fm : f∈Ds) (ne : e≠f) : nonparallel e f := by
  induction Ds with
  | nil => simp at em
  | cons a ds ih =>
    obtain ⟨h,s⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp em with rfl|e' <;> rcases List.mem_cons.mp fm with rfl|f'
    · contradiction
    · exact h _ f'
    · exact symmetric_cross _ _ (h _ e')
    · exact ih s e' f'

def forbiddenPairs (n : Nat) (p : GridPoint) (Ds heavy : List GridPoint) : List (GridPoint × GridPoint) :=
  Ds.flatMap (fun e=>Ds.flatMap (fun f=>if nonparallel e f then heavy.flatMap (extraPair n p e f) else []))

private theorem forbiddenPair_length (n : Nat) (p : GridPoint) (Ds heavy : List GridPoint)
    (nz : ∀e∈Ds,e.x≠0 ∨ e.y≠0) (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0) :
    (forbiddenPairs n p Ds heavy).length≤Ds.length*(Ds.length*(heavy.length*n)) := by
  apply flatCap; intro e he; apply flatCap; intro f _
  split
  · rename_i np; apply flatCap; intro g hg; exact extra_pair_choices n p e f g np (nz e he) (hnz g hg)
  · simp

private theorem free_collision_record {n p Ds heavy w} (sep : (Ds : List GridPoint).Pairwise nonparallel)
    (tw : w∈tuples (Ds.map (sites n p))) {x y g} (xm : x∈w) (ym : y∈w) (ne : x≠y)
    (hh : g∈heavy) (hit : parallel g x y) : (x,y)∈forbiddenPairs n p Ds heavy := by
  obtain ⟨M,hm,k⟩ := tuple_member tw xm
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
  obtain ⟨N,hn,yh⟩ := tuple_member tw ym
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hn
  have ef : e≠f := by
    intro eqn; subst f; apply ne
    exact unique_per_slot (slots_apart sep) tw (List.mem_map.mpr ⟨e,he,rfl⟩) xm ym k yh
  let np := distinct_heading sep he hf ef
  apply List.mem_flatMap.mpr; refine ⟨e,he,List.mem_flatMap.mpr ⟨f,hf,?_⟩⟩
  simp only [if_pos np]; apply List.mem_flatMap.mpr
  exact ⟨g,hh,List.mem_flatMap.mpr ⟨x,k,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨yh,decide_eq_true hit⟩,rfl⟩⟩⟩

/-- Tuple assignments with two distinct freely chosen old sites on a heavy
line. All mark lists are the actual punctured grid lines through p. -/
def internalClash (heavy w : List GridPoint) : Bool :=
  w.any (fun x=>w.any (fun y=>decide (x≠y) && heavy.any (fun g=>decide (parallel g x y))))

private theorem clash_witness {heavy w} (h : internalClash heavy w=true) :
    ∃x∈w,∃y∈w,x≠y ∧ ∃g∈heavy,parallel g x y := by simpa [internalClash] using h

/-- At a fixed root, deletion of monomials containing two free sites on a
heavy line saves one whole site parameter. -/
theorem internal_free_count (n : Nat) (p : GridPoint) (Ds heavy : List GridPoint)
    (sep : Ds.Pairwise nonparallel) (nz : ∀e∈Ds,e.x≠0 ∨ e.y≠0)
    (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0) :
    ((tuples (Ds.map (sites n p))).filter (internalClash heavy)).length≤
      Ds.length^2*heavy.length*n^(Ds.length-1) := by
  let slots := Ds.map (sites n p)
  let old := (tuples slots).filter (internalClash heavy)
  let bad := forbiddenPairs n p Ds heavy
  let pinned := fun (r : GridPoint × GridPoint)=> if r.1≠r.2 then
    (tuples slots).filter (fun w=>contains [r.1,r.2] w) else []
  have nd : (tuples slots).Nodup := cartesian_nd (by
    intro M hm; obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm; exact slot_nd n p d)
  have cover : old.length≤(bad.flatMap pinned).length := card old _ (nd.sublist List.filter_sublist) (by
    intro w hw
    obtain ⟨tw,clash⟩ := List.mem_filter.mp hw
    obtain ⟨x,xw,y,yw,ne,g,hg,h⟩ := clash_witness clash
    refine List.mem_flatMap.mpr ⟨(x,y),free_collision_record sep tw xw yw ne hg h,?_⟩
    simp only [pinned,if_pos ne]; apply List.mem_filter.mpr; exact ⟨tw,by simp [contains,xw,yw]⟩)
  by_cases len : 2≤Ds.length
  · have cost := flatCap bad pinned (n^(Ds.length-2)) (by
      intro r _
      by_cases ne : r.1=r.2
      · simp [pinned,ne]
      · have cap := pinned_tuples slots [r.1,r.2] n (slots_apart sep)
          (by intro M hm; obtain ⟨d,_,rfl⟩ := List.mem_map.mp hm; exact slot_nd n p d)
          (by intro M hm; obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm; exact Nat.le_trans (List.length_filter_le _ _) (line_choice_count _ _ (nz d hd)))
          (by simp [ne])
        simpa [pinned,ne,slots] using cap)
    have b := forbiddenPair_length n p Ds heavy nz hnz
    have total := Nat.le_trans (Nat.le_trans cover cost) (Nat.mul_le_mul_right _ b)
    have e : Ds.length-1=(Ds.length-2)+1 := by omega
    rw [e,Nat.pow_succ]; simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using total
  · have no : old=[] := by
      apply List.filter_eq_nil_iff.mpr; intro w hw clash
      obtain ⟨x,xw,y,yw,ne,_⟩ := clash_witness clash
      have k := card [x,y] w (by simp [ne]) (by intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz; rcases hz with rfl|rfl; exact xw; exact yw)
      have sz := tuple_length hw
      change w.length=slots.length at sz; simp only [slots,List.length_map] at sz
      change 2≤w.length at k; omega
    change old.length≤_; simp [no]

def forcedBadSites (n : Nat) (r : RootPair) (Ds heavy : List GridPoint) : List GridPoint :=
  Ds.flatMap (fun e=>heavy.flatMap (fun g=>(sites n r.1 e).filter (fun x=>decide (parallel g r.2 x))))

private theorem forced_bad_size {n d c r} (pair : r∈pairs n d c) (Ds heavy : List GridPoint)
    (away : ∀e∈Ds,nonparallel d e) (nz : ∀g∈heavy,g.x≠0 ∨ g.y≠0) :
    (forcedBadSites n r Ds heavy).length≤Ds.length*heavy.length := by
  apply flatCap; intro e he
  have h := flatCap heavy (fun g=>(sites n r.1 e).filter (fun x=>decide (parallel g r.2 x))) 1
    (fun g hg=>forced_extra_choices pair e g (away e he) (nz g hg))
  simpa using h

private theorem clash_with_forced {n Ds heavy r w} (tw : w∈tuples ((Ds : List GridPoint).map (sites n r.1)))
    (bad : internalClash heavy (r.2::w)=true) : internalClash heavy w=true ∨ ∃q∈forcedBadSites n r Ds heavy,q∈w := by
  obtain ⟨x,xw,y,yw,ne,g,hg,hit⟩ := clash_witness bad
  have byForced {z : GridPoint} (zw : z∈w) (eqn : parallel g r.2 z) :
      ∃q∈forcedBadSites n r Ds heavy,q∈w := by
    obtain ⟨M,hm,h⟩ := tuple_member tw zw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    exact ⟨z,List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr ⟨g,hg,List.mem_filter.mpr ⟨h,decide_eq_true eqn⟩⟩⟩,zw⟩
  rcases List.mem_cons.mp xw with eqx|xm <;> rcases List.mem_cons.mp yw with eqy|ym
  · exact False.elim (ne (eqx.trans eqy.symm))
  · exact Or.inr (byForced ym (eqx ▸ hit))
  · exact Or.inr (byForced xm (eqy ▸ lineSym hit))
  · left
    apply List.any_eq_true.mpr; refine ⟨x,xm,List.any_eq_true.mpr ⟨y,ym,?_⟩⟩
    simp only [decide_eq_true ne,Bool.true_and]; exact List.any_eq_true.mpr ⟨g,hg,decide_eq_true hit⟩

/-- Per-root signed-deletion counting including the forced reflected old
site. Pairwise collisions among free marks and collisions with this site
are counted separately; they have the same single-parameter saving. -/
theorem internal_axis_count {n d c r} (pair : r∈pairs n d c) (Ds heavy : List GridPoint)
    (sep : Ds.Pairwise nonparallel) (away : ∀e∈Ds,nonparallel d e)
    (nz : ∀e∈Ds,e.x≠0 ∨ e.y≠0) (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0) :
    ((tuples (Ds.map (sites n r.1))).filter (fun w=>internalClash heavy (r.2::w))).length≤
      (Ds.length^2+Ds.length)*heavy.length*n^(Ds.length-1) := by
  let slots := Ds.map (sites n r.1)
  let old := (tuples slots).filter (fun w=>internalClash heavy (r.2::w))
  let optional := (tuples slots).filter (internalClash heavy)
  let keys := forcedBadSites n r Ds heavy
  let withPoint := fun (q : GridPoint)=>(tuples slots).filter (fun w=>contains [q] w)
  have nd : (tuples slots).Nodup := cartesian_nd (by
    intro M hm; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hm; exact slot_nd n r.1 e)
  have covering := card old (optional++keys.flatMap withPoint) (nd.sublist List.filter_sublist) (by
    intro w hw
    obtain ⟨wm,cl⟩ := List.mem_filter.mp hw
    rcases clash_with_forced wm cl with free|⟨q,hq,qw⟩
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨wm,free⟩)
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_filter.mpr ⟨wm,by simp [contains,qw]⟩⟩))
  have cap := flatCap keys withPoint (n^(Ds.length-1)) (by
    intro q _
    have h := pinned_tuples slots [q] n (slots_apart sep)
      (by intro M hm; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hm; exact slot_nd n r.1 e)
      (by intro M hm; obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm; exact Nat.le_trans (List.length_filter_le _ _) (line_choice_count _ _ (nz e he)))
      (by simp)
    simpa [slots,withPoint] using h)
  have hkeys := forced_bad_size pair Ds heavy away hnz
  have forced := Nat.le_trans cap (Nat.mul_le_mul_right _ hkeys)
  have optionalCap := internal_free_count n r.1 Ds heavy sep nz hnz
  change optional.length≤_ at optionalCap
  rw [List.length_append] at covering
  change old.length≤_
  rw [Nat.add_mul,Nat.add_mul]; omega

private theorem bad_iff_clash (n : Nat) (heavy w : List GridPoint) (field : ∀x∈w,x∈squarePoints n) :
    (!gridOK n heavy w)=internalClash heavy w := by
  apply Bool.eq_iff_iff.mpr
  have m : w.all (fun p=>decide (p∈squarePoints n))=true := by simpa using field
  unfold gridOK internalClash
  simp only [m,Bool.true_and,Bool.not_eq_true',List.all_eq_false,List.any_eq_true,
    decide_eq_true_eq,Bool.and_eq_true]
  simp

private theorem num_rows_bad (n : Nat) (base d : GridPoint) (Ds heavy : List GridPoint) (dn : d.x≠0 ∨ d.y≠0)
    (sep : Ds.Pairwise nonparallel) (nz : ∀e∈Ds,e.x≠0 ∨ e.y≠0) (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0) :
    ((lineAssignments n base d Ds).filter (fun a=> !(gridOK n heavy a.2))).length≤
    (Ds.length^2*heavy.length)*n^Ds.length := by
  unfold lineAssignments; rw [List.filter_flatMap]
  have cap := flatCap (lineSites n d base) (fun p=>((tuples (Ds.map (sites n p))).map (fun w=>(p,w))).filter (fun a=> !(gridOK n heavy a.2)))
    (Ds.length^2*heavy.length*n^(Ds.length-1)) (by
    intro p _; dsimp only; rw [List.filter_map,List.length_map]
    have eqn : (tuples (Ds.map (sites n p))).filter ((fun a : LineAssignment=> !(gridOK n heavy a.2)) ∘ (fun w=>(p,w))) =
        (tuples (Ds.map (sites n p))).filter (internalClash heavy) := by
      apply List.filter_congr; intro w hw; apply bad_iff_clash; intro x hx
      obtain ⟨M,hm,mem⟩ := tuple_member hw hx; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hm
      exact (List.mem_filter.mp (List.mem_filter.mp mem).1).1
    rw [eqn]; exact internal_free_count n p Ds heavy sep nz hnz)
  have total := Nat.le_trans cap (Nat.mul_le_mul_right _ (line_choice_count base d dn))
  apply Nat.le_trans total
  cases l : Ds.length with
  | zero => simp
  | succ e => simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm]

private theorem num_axes_bad (n : Nat) (d : GridPoint) (c : Int) (Ds heavy : List GridPoint)
    (dn : d.x≠0 ∨ d.y≠0) (sep : Ds.Pairwise nonparallel) (away : ∀e∈Ds,nonparallel d e)
    (nz : ∀e∈Ds,e.x≠0 ∨ e.y≠0) (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0) :
    ((axisAssignments n d c Ds).filter (fun a=> !(gridOK n heavy (a.1.2::a.2)))).length≤
    ((Ds.length^2+Ds.length)*heavy.length)*n^(Ds.length+1) := by
  unfold axisAssignments; rw [List.filter_flatMap]
  let roots := pairs n d c
  have ct := filtered_coord (n:=n) (c:=c) dn roots (.refl _) true (squarePoints n) (fun a ha=>(pair_spec ha).1)
  rw [squareLength] at ct
  have cap := flatCap roots (fun r=>((tuples (Ds.map (sites n r.1))).map (fun w=>(r,w))).filter (fun a=> !(gridOK n heavy (a.1.2::a.2))))
    ((Ds.length^2+Ds.length)*heavy.length*n^(Ds.length-1)) (by
    intro r hr; dsimp only; rw [List.filter_map,List.length_map]
    have eqn : (tuples (Ds.map (sites n r.1))).filter ((fun a : AxisAssignment=> !(gridOK n heavy (a.1.2::a.2))) ∘ (fun w=>(r,w))) =
        (tuples (Ds.map (sites n r.1))).filter (fun w=>internalClash heavy (r.2::w)) := by
      apply List.filter_congr; intro w hw; apply bad_iff_clash; intro x hx
      rcases List.mem_cons.mp hx with rfl|xw
      · exact (pair_spec hr).2.1
      · obtain ⟨M,hm,mem⟩ := tuple_member hw xw; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hm
        exact (List.mem_filter.mp (List.mem_filter.mp mem).1).1
    rw [eqn]; exact internal_axis_count hr Ds heavy sep away nz hnz)
  have total := Nat.le_trans cap (Nat.mul_le_mul_right _ ct)
  apply Nat.le_trans total
  cases l : Ds.length with
  | zero => simp
  | succ e => simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm]

private theorem sumLe {α : Type} (xs : List α) (f g : α→Rat) (h : ∀x∈xs,f x≤g x) :
    sumF xs f ≤ sumF xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [sumF,List.map_cons,List.sum_cons] at *; grind only

private theorem abs_le_of_bracket {x z : Rat} (h : -z≤x ∧ x≤z) : absRat x≤z := by
  unfold absRat; split <;> grind only

private theorem abs_brackets (x : Rat) : -absRat x≤x ∧ x≤absRat x := by
  unfold absRat; split <;> grind only

private theorem sum_abs_bound {α : Type} (xs : List α) (f : α→Rat) : absRat (sumF xs f)≤sumF xs (fun x=>absRat (f x)) := by
  have a := sumLe xs f _ (fun x _=>(abs_brackets (f x)).2)
  have b := sumLe xs (fun x=>(-1)*absRat (f x)) f (fun x _=>by have := (abs_brackets (f x)).1; grind only)
  rw [sumScale] at b; exact abs_le_of_bracket ⟨by grind only,a⟩

private theorem prod_pow (a b : Rat) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ]; grind only

private theorem pow_le_one {s : Rat} (h : 0≤s ∧ s≤1) (n : Nat) : s^n≤1 := by
  induction n with
  | zero => simp; exact Rat.le_refl
  | succ m ih =>
    rw [Rat.pow_succ]
    have i := Rat.mul_le_mul_of_nonneg_right ih h.1
    grind only

private def expansion {α β : Type} (branches : List α) (idx : α→List β) (support : β→List GridPoint)
    (W : α→β→Rat) (ok : List GridPoint→Bool) : List (Monomial GridPoint) :=
  branches.flatMap (fun b=>(idx b).map (fun a=>⟨support a,if ok (support a) then W b a else 0⟩))

private theorem expansion_delta {α β : Type} (branches : List α) (idx : α→List β) (support : β→List GridPoint)
    (W : α→β→Rat) (ok : List GridPoint→Bool) (mu : Rat) :
    proxy (expansion branches idx support W ok) mu-proxy (expansion branches idx support W (fun _=>true)) mu=
      sumF branches (fun b=>sumF (idx b) (fun a=>if ok (support a) then 0 else -W b a*mu^(support a).length)) := by
  unfold proxy expansion; rw [sum_over_flat,sum_over_flat]
  let c := fun b=>sumF ((idx b).map (fun a=>(⟨support a,if ok (support a) then W b a else 0⟩ : Monomial GridPoint)))
    (fun t=>t.coeff*reference mu t.support)
  let f := fun b=>sumF ((idx b).map (fun a=>(⟨support a,W b a⟩ : Monomial GridPoint)))
    (fun t=>t.coeff*reference mu t.support)
  change sumF branches c-sumF branches f=_
  have e₀ := sumScale branches (-1) f
  have e₁ := sumAdd branches c (fun b=>(-1)*f b)
  have eqn : sumF branches c-sumF branches f=sumF branches (fun b=>c b+(-1)*f b) := by grind only
  rw [eqn]; apply sumEq; intro b _; unfold c f; rw [sum_over_map,sum_over_map,←sumScale,←sumAdd]
  apply sumEq; intro a _; cases h : ok (support a) <;> simp [reference] <;> grind only

private theorem signed_restoration {α β : Type} (branches : List α) (idx : α→List β) (support : β→List GridPoint)
    (W : α→β→Rat) (ok : List GridPoint→Bool) (deg : α→Nat) (n C : Nat) {mu H : Rat}
    (hm : 0≤mu) (small : (n:Rat)*mu≤1) (hp : 0≤H) (weight : ∀b∈branches,∀a∈idx b,absRat (W b a)≤H)
    (sizes : ∀b∈branches,∀a∈idx b,(support a).length=deg b)
    (exceptional : ∀b∈branches,((idx b).filter (fun a=> !ok (support a))).length≤C*n^(deg b)) :
    absRat (proxy (expansion branches idx support W ok) mu-proxy (expansion branches idx support W (fun _=>true)) mu)≤
      (branches.length:Rat)*(C:Rat)*H := by
  rw [expansion_delta]
  apply Rat.le_trans (sum_abs_bound _ _)
  let cb : Rat := (C:Rat)*H
  have hcb : 0≤cb := Rat.mul_nonneg Rat.natCast_nonneg hp
  have each (b : α) (bh : b∈branches) :
      absRat (sumF (idx b) (fun a=>if ok (support a) then 0 else -W b a*mu^(support a).length))≤cb := by
    apply Rat.le_trans (sum_abs_bound _ _)
    have limit := sum_bound_card (idx b) (fun a=>absRat (if ok (support a) then 0 else -W b a*mu^(support a).length))
      (fun a=> !ok (support a)) (H*mu^deg b) (by
        intro a ah; dsimp only; rw [sizes b bh a ah]
        cases e : ok (support a) with
        | true => simp [absRat]; exact Rat.le_refl
        | false =>
          simp only [Bool.false_eq_true,if_false,Bool.not_false,if_true]
          rw [abs_prod]
          have absNeg : absRat (-W b a)=absRat (W b a) := by unfold absRat; split <;> split <;> grind only
          have positive := Rat.pow_nonneg (n:=deg b) hm
          rw [absNeg,show absRat (mu^deg b)=mu^deg b from by simp [absRat,positive]]
          exact Rat.mul_le_mul_of_nonneg_right (weight b bh a ah) positive)
    have eh := exceptional b bh
    have cast := Rat.natCast_le_natCast.mpr eh
    rw [Rat.natCast_mul,cast_power] at cast
    have step := Rat.mul_le_mul_of_nonneg_right cast (Rat.mul_nonneg hp (Rat.pow_nonneg (n:=deg b) hm))
    have m : 0≤(n:Rat)*mu := Rat.mul_nonneg Rat.natCast_nonneg hm
    have q := pow_le_one ⟨m,small⟩ (deg b)
    rw [prod_pow] at q
    have v := Rat.mul_le_mul_of_nonneg_left q hcb
    apply Rat.le_trans (Rat.le_trans limit step)
    unfold cb at *; grind only
  have k := sum_bound_card branches _ (fun _=>true) cb (fun b hb=>by simpa using each b hb)
  rw [List.filter_eq_self.mpr (by simp)] at k
  apply Rat.le_trans k; unfold cb; grind only

private theorem counts_roles (D : List GridPoint) (dim : D.length≤4) : (roles D).length≤16 := by
  rw [roles_count]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) dim) (by decide)

/-- Total error in the original unnormalized center of a heavy line test
from restoring internally invalid monomials. The normalized error is at
most 256 H^5 m/n. -/
theorem restore_line_proxy (n : Nat) (base d : GridPoint) (D heavy : List GridPoint)
    (K : GridPoint→GridPoint→GridPoint→Rat) (own : GridPoint→Rat) {H mu : Rat} (hh : 1≤H)
    (hm : 0≤mu) (small : (n:Rat)*mu≤1) (dn : d.x≠0 ∨ d.y≠0)
    (dim : D.length≤4) (sep : D.Pairwise nonparallel) (nz : ∀e∈D,e.x≠0 ∨ e.y≠0) (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0)
    (hK : ∀r e q,0≤K r e q ∧ K r e q≤H) (hown : ∀r,0≤own r ∧ own r≤H) :
    absRat (proxy (linePolynomial n base d D K own (gridOK n heavy)) mu -
        proxy (linePolynomial n base d D K own (fun _=>true)) mu)≤256*(heavy.length:Rat)*H^5 := by
  let W := fun (ds : List GridPoint) (a : LineAssignment)=>own a.1*productFactors (liftK K) (a.1,a.1) ds a.2
  have hp : 0≤H^5 := Rat.pow_nonneg (by grind only)
  have sub (ds : List GridPoint) (h : ds∈roles D) : ds.Sublist D := roles_sublist h
  have h := signed_restoration (roles D) (lineAssignments n base d) Prod.snd W (gridOK n heavy)
    List.length n (16*heavy.length) hm small hp
    (fun ds hd a _=>line_cap K own (fun _=>true) ds a hh (Nat.le_trans (sub ds hd).length_le dim) hK hown)
    (fun ds hd a ha=>(line_degree ha (sep.sublist (sub ds hd))).2) (by
      intro ds hd
      have s := sub ds hd
      have ct := num_rows_bad n base d ds heavy dn (sep.sublist s) (fun e he=>nz e (s.subset he)) hnz
      have hh' : ds.length^2≤16 := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans s.length_le dim) 2) (by decide)
      exact Nat.le_trans ct (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh')))
  have k := Rat.natCast_le_natCast.mpr (counts_roles D dim)
  have bound := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right k (show 0≤((16*heavy.length:Nat):Rat) from Rat.natCast_nonneg)) hp
  apply Rat.le_trans h
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at bound ⊢; grind only

/-- The compulsory reflection does not increase the order of the deleted
mass. Its possible coincidences add only the four single-mark terms. -/
theorem restore_axis_proxy (n : Nat) (d : GridPoint) (c : Int) (D heavy : List GridPoint)
    (K : RootPair→GridPoint→GridPoint→Rat) (own : RootPair→Rat) {H mu : Rat} (hh : 1≤H)
    (hm : 0≤mu) (small : (n:Rat)*mu≤1) (dn : d.x≠0 ∨ d.y≠0)
    (dim : D.length≤4) (sep : D.Pairwise nonparallel) (away : ∀e∈D,nonparallel d e)
    (nz : ∀e∈D,e.x≠0 ∨ e.y≠0) (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0)
    (hK : ∀r e q,0≤K r e q ∧ K r e q≤H) (hown : ∀r,0≤own r ∧ own r≤H) :
    absRat (proxy (axisPolynomial n d c D K own (gridOK n heavy)) mu -
        proxy (axisPolynomial n d c D K own (fun _=>true)) mu)≤320*(heavy.length:Rat)*H^5 := by
  let W := fun (ds : List GridPoint) (a : AxisAssignment)=>own a.1*productFactors K a.1 ds a.2
  have hp : 0≤H^5 := Rat.pow_nonneg (by grind only)
  have sub (ds : List GridPoint) (h : ds∈roles D) : ds.Sublist D := roles_sublist h
  have h := signed_restoration (roles D) (axisAssignments n d c) (fun a=>a.1.2::a.2) W (gridOK n heavy)
    (fun ds=>ds.length+1) n (20*heavy.length) hm small hp
    (fun ds hd a _=>term_cap K own (fun _=>true) ds a hh (Nat.le_trans (sub ds hd).length_le dim) hK hown)
    (fun ds hd a ha=>(actual_degree ha (sep.sublist (sub ds hd)) (fun e he=>away e ((sub ds hd).subset he))).2) (by
      intro ds hd
      have s := sub ds hd
      have use := num_axes_bad n d c ds heavy dn (sep.sublist s) (fun e he=>away e (s.subset he)) (fun e he=>nz e (s.subset he)) hnz
      have dl := Nat.le_trans s.length_le dim
      have q : ds.length^2≤16 := Nat.le_trans (Nat.pow_le_pow_left dl 2) (by decide)
      have hh' : ds.length^2+ds.length≤20 := by omega
      exact Nat.le_trans use (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh')))
  have k := Rat.natCast_le_natCast.mpr (counts_roles D dim)
  have bound := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right k (show 0≤((20*heavy.length:Nat):Rat) from Rat.natCast_nonneg)) hp
  apply Rat.le_trans h
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at bound ⊢; grind only

/-- The line is enumerated in square-grid order. Consecutive points on
one line therefore receive consecutive ranks. The kernel is symmetric
under reversal of these ranks. Outside the indicated line its value is 0. -/
def gridKernel (n : Nat) (H : Rat) (p e q : GridPoint) : Rat :=
  let L := lineSites n e p
  if p∈L ∧ q∈L then
    CyclicProjection.Kline L.length (CyclicProjection.halfBand L.length H) ((L.idxOf p:Int)-(L.idxOf q:Int))
  else 0

private theorem ranks {α : Type} [DecidableEq α] (L : List α) (nd : L.Nodup) :
    L.map L.idxOf=List.range L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨off,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.length_cons,List.range_succ_eq_map,List.idxOf_cons_self,←ih rest,List.map_map]
    congr 1; apply List.map_congr_left
    intro q ql; have ne : a≠q := by intro e; exact off (e ▸ ql)
    simp [List.idxOf_cons,cond_eq_ite,beq_iff_eq,ne]

private theorem rank_unique {α : Type} [DecidableEq α] (L : List α) (nd : L.Nodup)
    {x y : α} (hx : x∈L) (hy : y∈L) : L.idxOf x=L.idxOf y ↔ x=y := by
  constructor
  · have rn : (L.map L.idxOf).Nodup := by rw [ranks L nd]; exact List.nodup_range
    have f := List.pairwise_map.mp rn
    intro eqn
    by_cases ne : x=y
    · exact ne
    · have blocks {s : List α} (memx : x∈s) (memy : y∈s)
          (ok : s.Pairwise (fun a b=>L.idxOf a≠L.idxOf b)) : False := by
        induction s with
        | nil => simp at memx
        | cons a s ih =>
          obtain ⟨k,t⟩ := List.pairwise_cons.mp ok
          rcases List.mem_cons.mp memx with h|h <;> rcases List.mem_cons.mp memy with m|m
          · exact ne (h.trans m.symm)
          · exact (k y m) (h ▸ eqn)
          · exact (k x h) (m ▸ eqn.symm)
          · exact ih h m t
      exact False.elim (blocks hx hy f)
  · intro h; rw [h]

private theorem sum_filter_gate {α : Type} (L : List α) (pred : α→Bool) (f : α→Rat) :
    sumF (L.filter pred) f=sumF L (fun q=>if pred q then f q else 0) := by
  induction L with
  | nil => rfl
  | cons a L ih => cases e : pred a <;> simp [e,sumF] at * <;> grind only

theorem grid_kernel_bounds (n : Nat) {H : Rat} (hh : 2<H) (p e q : GridPoint) :
    0≤gridKernel n H p e q ∧ gridKernel n H p e q≤H := by
  unfold gridKernel; dsimp only; split
  · rename_i h
    exact CyclicProjection.kernel_range (List.length_pos_of_mem h.1) hh
      (List.idxOf_lt_length_of_mem h.1) (List.idxOf_lt_length_of_mem h.2)
  · grind only

/-- The scalar error bound for every real square-grid free line factor. -/
theorem grid_free_factor (n : Nat) {H mu : Rat} (hh : 2<H) (hm : 0≤mu) {p : GridPoint} (inGrid : p∈squarePoints n) (e : GridPoint) :
    let N := (lineSites n e p).length
    let v := 1+mu*sumF (sites n p e) (fun q=>gridKernel n H p e q-1)
    v=1+mu*(1-(N:Rat)/CyclicProjection.width (CyclicProjection.halfBand N H)) ∧ 1-mu*H≤v ∧ v≤1 := by
  let L := lineSites n e p
  let N := L.length
  let l := CyclicProjection.halfBand N H
  let z := L.idxOf p
  have pp : p∈L := List.mem_filter.mpr ⟨inGrid,decide_eq_true (zeroLine _ _)⟩
  have nd : L.Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
  let f := fun i : Nat=>if i=z then (0:Rat) else CyclicProjection.Kline N l ((z:Int)-(i:Int))-1
  have eqn : sumF (sites n p e) (fun q=>gridKernel n H p e q-1)=sumF (List.range N) f := by
    change sumF (L.filter (fun q=>decide (q≠p))) _=sumF (List.range L.length) f
    rw [sum_filter_gate,←ranks L nd,sum_over_map]
    apply sumEq; intro q hq
    have jc := rank_unique L nd hq pp
    by_cases qp : q=p
    · subst q; simp [f,z]
    · have dr : L.idxOf q≠z := fun v=>qp (jc.mp v)
      change (if decide (q≠p) then gridKernel n H p e q-1 else 0)=f (L.idxOf q)
      simp only [decide_eq_true qp,if_true,gridKernel,show p∈lineSites n e p from pp,show q∈lineSites n e p from hq,
        and_self,f,if_neg dr]; rfl
  have k := CyclicProjection.free_factor_on_line (List.length_pos_of_mem pp) hh hm (List.idxOf_lt_length_of_mem pp)
  change let v:=1+mu*sumF (sites n p e) (fun q=>gridKernel n H p e q-1); v=_ ∧ _∧_
  rw [eqn]; exact k

private theorem scale_weights (n : Nat) (K : RootPair→GridPoint→GridPoint→Rat) (r : RootPair) (ds : List GridPoint) (mu : Rat) :
    sumF (tuples (ds.map (sites n r.1))) (fun w=>productFactors K r ds w*mu^w.length) =
      products (fun e=>mu*sumF (sites n r.1 e) (fun q=>K r e q-1)) ds := by
  induction ds with
  | nil => simp [tuples,productFactors,products,sumF,Rat.add_zero]
  | cons e ds ih =>
    simp only [List.map_cons,tuples,sum_over_flat,products]
    have single (q : GridPoint) :
        sumF ((tuples (ds.map (sites n r.1))).map (q::·)) (fun w=>productFactors K r (e::ds) w*mu^w.length)=
        (mu*(K r e q-1))*products (fun g=>mu*sumF (sites n r.1 g) (fun z=>K r g z-1)) ds := by
      rw [sum_over_map,←ih,←sumScale]; apply sumEq; intro w _
      simp only [productFactors,List.length_cons,Rat.pow_succ]; grind only
    rw [sumEq _ _ _ (fun q _=>single q)]
    let P := products (fun e=>mu*sumF (sites n r.1 e) (fun q=>K r e q-1)) ds
    have eqn := sumEq (sites n r.1 e) (fun q=>mu*(K r e q-1)*P) (fun q=>(P*mu)*(K r e q-1)) (by intro q _; grind only)
    change _=mu*_*P
    rw [eqn,sumScale]; grind only

theorem full_line_center (n : Nat) (base d : GridPoint) (D : List GridPoint) (K : GridPoint→GridPoint→GridPoint→Rat) (own : GridPoint→Rat) (mu : Rat) :
    proxy (linePolynomial n base d D K own (fun _=>true)) mu=
      sumF (lineSites n d base) (fun r=>own r*products (fun e=>1+mu*sumF (sites n r e) (fun q=>K r e q-1)) D) := by
  have branch (ds : List GridPoint) :
      sumF ((lineAssignments n base d ds).map (lineTerm K own (fun _=>true) ds)) (fun t=>t.coeff*reference mu t.support)=
        sumF (lineSites n d base) (fun r=>own r*products (fun e=>mu*sumF (sites n r e) (fun q=>K r e q-1)) ds) := by
    rw [sum_over_map]; unfold lineAssignments; rw [sum_over_flat]
    apply sumEq; intro r _; rw [sum_over_map]
    have fact := scale_weights n (liftK K) (r,r) ds mu
    change _ = own r*products (fun e=>mu*sumF (sites n r e) (fun q=>K r e q-1)) ds
    change _=products (fun e=>mu*sumF (sites n r e) (fun q=>K r e q-1)) ds at fact
    rw [←fact,←sumScale]; apply sumEq; intro w _; simp [lineTerm,reference]; grind only
  unfold proxy linePolynomial; rw [sum_over_flat,sumEq _ _ _ (fun ds _=>branch ds),exchange]
  apply sumEq; intro p _; rw [sumScale,full_product]

theorem full_axis_center (n : Nat) (d : GridPoint) (c : Int) (D : List GridPoint) (K : RootPair→GridPoint→GridPoint→Rat) (own : RootPair→Rat) (mu : Rat) :
    proxy (axisPolynomial n d c D K own (fun _=>true)) mu=
      sumF (pairs n d c) (fun r=>(mu*own r)*products (fun e=>1+mu*sumF (sites n r.1 e) (fun q=>K r e q-1)) D) := by
  have branch (ds : List GridPoint) :
      sumF ((axisAssignments n d c ds).map (axisTerm K own (fun _=>true) ds)) (fun t=>t.coeff*reference mu t.support)=
        sumF (pairs n d c) (fun r=>(mu*own r)*products (fun e=>mu*sumF (sites n r.1 e) (fun q=>K r e q-1)) ds) := by
    rw [sum_over_map]; unfold axisAssignments; rw [sum_over_flat]
    apply sumEq; intro r _; rw [sum_over_map,←scale_weights,←sumScale]
    apply sumEq; intro w _; simp [axisTerm,reference,Rat.pow_succ]; grind only
  unfold proxy axisPolynomial; rw [sum_over_flat,sumEq _ _ _ (fun ds _=>branch ds),exchange]
  apply sumEq; intro r _; rw [sumScale,full_product]

private theorem product_band (D : List GridPoint) (f : GridPoint→Rat) (a : Rat) (_ha : 0≤a)
    (hyp : ∀e∈D,0≤f e ∧ 1-a≤f e ∧ f e≤1) :
    0≤products f D ∧ 1-(D.length:Rat)*a≤products f D ∧ products f D≤1 := by
  induction D with
  | nil => simp [products]; grind only
  | cons e ds ih =>
    obtain ⟨xp,xl,xu⟩ := hyp e (by simp)
    obtain ⟨yp,yl,yu⟩ := ih (fun d hd=>hyp d (by simp [hd]))
    have decrease := Rat.mul_le_mul_of_nonneg_right xu yp
    have saved := Rat.mul_le_mul_of_nonneg_left yu (show 0≤1-f e by grind only)
    have nn := Rat.mul_nonneg xp yp
    simp only [products,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    grind only

private theorem weight_product_total {α : Type} (R : List α) (weight : α→Rat) (F : α→GridPoint→Rat)
    (D : List GridPoint) {W a : Rat} (ha : 0≤a) (cap : ∀r∈R,0≤weight r ∧ weight r≤W)
    (vf : ∀r∈R,∀e∈D,0≤F r e ∧ 1-a≤F r e ∧ F r e≤1) :
    absRat (sumF R (fun r=>weight r*products (F r) D)-sumF R weight)≤(R.length:Rat)*W*(D.length:Rat)*a := by
  let high := sumF R (fun r=>weight r*products (F r) D)
  let base := sumF R weight
  have up : high≤base := sumLe R _ _ (by
    intro r hr
    have p := product_band D (F r) a ha (vf r hr)
    have w := Rat.mul_le_mul_of_nonneg_left p.2.2 (cap r hr).1
    simpa only [Rat.mul_one] using w)
  let err := W*(D.length:Rat)*a
  have bound (r : α) (hr : r∈R) : weight r + (-1)*(weight r*products (F r) D)≤err := by
    have p := product_band D (F r) a ha (vf r hr)
    obtain ⟨wn,wc⟩ := cap r hr
    have k := Rat.mul_le_mul_of_nonneg_left p.2.1 wn
    have s := Rat.mul_le_mul_of_nonneg_right wc (Rat.mul_nonneg (show 0≤(D.length:Rat) from Rat.natCast_nonneg) ha)
    unfold err; grind only
  have k := sum_bound_card R (fun r=>weight r+(-1)*(weight r*products (F r) D)) (fun _=>true) err (fun r hr=>by simpa using bound r hr)
  rw [List.filter_eq_self.mpr (by simp),sumAdd,sumScale] at k
  change base+(-1)*high≤(R.length:Rat)*err at k
  change absRat (high-base)≤_
  unfold absRat err at *; split <;> grind only

private theorem abs_combine {x y z A B : Rat} (h₁ : absRat (x-y)≤A) (h₂ : absRat (y-z)≤B) :
    absRat (x-z)≤A+B := by have a := abs_brackets (x-y); have b := abs_brackets (y-z); unfold absRat; split <;> grind only

private theorem gridFactors (n : Nat) {H mu : Rat} (hh : 2<H) (hm : 0≤mu) (smallH : mu*H≤1)
    {p : GridPoint} (on : p∈squarePoints n) (e : GridPoint) :
    let f := 1+mu*sumF (sites n p e) (fun q=>gridKernel n H p e q-1)
    0≤f ∧ 1-mu*H≤f ∧ f≤1 := by
  have h := (grid_free_factor n hh hm on e).2
  exact ⟨by grind only,h⟩

/-- Deterministic center of the actual line test, before normalization.
The arbitrary admissible record is encoded in its nonnegative own factor;
the three or four other factors are the integer-square rank kernels. -/
theorem actual_line_center (n : Nat) (base d : GridPoint) (D heavy : List GridPoint)
    (own : GridPoint→Rat) {H mu : Rat} (hh : 2<H) (hm : 0≤mu) (small : (n:Rat)*mu≤1) (smallH : mu*H≤1)
    (dn : d.x≠0 ∨ d.y≠0) (dim : D.length≤4) (sep : D.Pairwise nonparallel) (nz : ∀e∈D,e.x≠0 ∨ e.y≠0)
    (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0) (hown : ∀p,0≤own p ∧ own p≤H) :
    absRat (proxy (linePolynomial n base d D (gridKernel n H) own (gridOK n heavy)) mu-sumF (lineSites n d base) own)≤
      256*(heavy.length:Rat)*H^5+4*H^2 := by
  have hh' : 1≤H := by grind only
  have hp : 0≤H := by grind only
  have restoration := restore_line_proxy n base d D heavy _ own hh' hm small dn dim sep nz hnz (grid_kernel_bounds n hh) hown
  have b := weight_product_total (lineSites n d base) own
    (fun p e=>1+mu*sumF (sites n p e) (fun q=>gridKernel n H p e q-1)) D (Rat.mul_nonneg hm hp)
    (fun p _=>hown p) (fun p h e _=>gridFactors n hh hm smallH (List.mem_filter.mp h).1 e)
  rw [←full_line_center] at b
  have count := Rat.natCast_le_natCast.mpr (line_choice_count base d dn (n:=n))
  have len := Rat.natCast_le_natCast.mpr dim
  have tm := Rat.mul_le_mul_of_nonneg_right count hm
  have first := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans tm small) (Rat.mul_nonneg hp hp)
  have second := Rat.mul_le_mul_of_nonneg_right len (Rat.mul_nonneg hp hp)
  have v := Rat.mul_le_mul_of_nonneg_left first (show 0≤(D.length:Rat) from Rat.natCast_nonneg)
  apply abs_combine restoration (Rat.le_trans b ?_)
  rw [Rat.pow_succ,Rat.pow_one]; grind only

/-- Deterministic center of every true square-grid axis test. Dividing by
n gives an error at most (320mH^5+4H^2)/n, directly with its compulsory
reflection still present in the leading sum. -/
theorem actual_axis_center (n : Nat) (d : GridPoint) (c : Int) (D heavy : List GridPoint)
    (own : RootPair→Rat) {H mu : Rat} (hh : 2<H) (hm : 0≤mu) (small : (n:Rat)*mu≤1) (smallH : mu*H≤1)
    (dn : d.x≠0 ∨ d.y≠0) (dim : D.length≤4) (sep : D.Pairwise nonparallel) (away : ∀e∈D,nonparallel d e)
    (nz : ∀e∈D,e.x≠0 ∨ e.y≠0) (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0) (hown : ∀r,0≤own r ∧ own r≤H) :
    absRat (proxy (axisPolynomial n d c D (fun r=>gridKernel n H r.1) own (gridOK n heavy)) mu-
       mu*sumF (pairs n d c) own) ≤ 320*(heavy.length:Rat)*H^5+4*H^2 := by
  have hh' : 1≤H := by grind only
  have hp : 0≤H := by grind only
  have restoration := restore_axis_proxy n d c D heavy _ own hh' hm small dn dim sep away nz hnz (fun r=>grid_kernel_bounds n hh r.1) hown
  have b := weight_product_total (pairs n d c) (fun r=>mu*own r)
    (fun r e=>1+mu*sumF (sites n r.1 e) (fun q=>gridKernel n H r.1 e q-1)) D (Rat.mul_nonneg hm hp)
    (fun r _=>⟨Rat.mul_nonneg hm (hown r).1,Rat.mul_le_mul_of_nonneg_left (hown r).2 hm⟩)
    (fun r h e _=>gridFactors n hh hm smallH (pair_spec h).1 e)
  have center := full_axis_center n d c D (fun r=>gridKernel n H r.1) own mu
  rw [←center,sumScale] at b
  have size := filtered_coord (n:=n) (c:=c) dn (pairs n d c) (.refl _) true (squarePoints n) (fun a ha=>(pair_spec ha).1)
  rw [squareLength] at size
  have count := Rat.natCast_le_natCast.mpr size
  rw [Rat.natCast_mul] at count
  have hn : 0≤(n:Rat) := Rat.natCast_nonneg
  have len := Rat.natCast_le_natCast.mpr dim
  have a := Rat.mul_le_mul_of_nonneg_right count (Rat.mul_nonneg hm hm)
  have s₁ := Rat.mul_le_mul_of_nonneg_right small (Rat.mul_nonneg hn hm)
  have sq : ((pairs n d c).length:Rat)*mu*mu≤1 := by grind only
  have s₂ := Rat.mul_le_mul_of_nonneg_right sq (Rat.mul_nonneg hp hp)
  have s₃ := Rat.mul_le_mul_of_nonneg_right len (Rat.mul_nonneg hp hp)
  have s₄ := Rat.mul_le_mul_of_nonneg_left s₂ (show 0≤(D.length:Rat) from Rat.natCast_nonneg)
  apply abs_combine restoration (Rat.le_trans b ?_)
  rw [Rat.pow_succ,Rat.pow_one]; grind only

private theorem same_line {n : Nat} {base d p : GridPoint} (hp : p∈lineSites n d base) :
    lineSites n d p=lineSites n d base := by
  have through : parallel d base p := of_decide_eq_true (List.mem_filter.mp hp).2
  unfold lineSites
  apply List.filter_congr; intro q _
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  unfold parallel at *; constructor <;> intro t <;> grind only

private theorem kernel_reversal {N i j : Nat} {H : Rat} (nn : 0<N) (hh : 2<H) (hi : i<N) (hj : j<N) :
    CyclicProjection.Kline N (CyclicProjection.halfBand N H) ((i:Int)-(j:Int)) =
      CyclicProjection.Kline N (CyclicProjection.halfBand N H) ((j:Int)-(i:Int)) := by
  unfold CyclicProjection.Kline CyclicProjection.atomNumerator CyclicProjection.residueIndicator
  rw [CyclicProjection.manuscript_kernel_indicator N nn H hh hi hj,CyclicProjection.manuscript_kernel_indicator N nn H hh hj hi]
  have a : ((i:Int)-(j:Int)).natAbs=((j:Int)-(i:Int)).natAbs := by omega
  rw [a]

/-- Completes the identification of the row's baseline, including every
possible specified old record, with the number of grid points on the line. -/
theorem sum_in_record (n : Nat) (base d u : GridPoint) {H : Rat} (hh : 2<H) (record : u∈lineSites n d base) :
    sumF (lineSites n d base) (fun p=>gridKernel n H p d u)=((lineSites n d base).length:Rat) := by
  let L := lineSites n d base
  let N := L.length
  let l := CyclicProjection.halfBand N H
  let u₀ := L.idxOf u
  have nn : 0<N := List.length_pos_of_mem record
  have ui : u₀<N := List.idxOf_lt_length_of_mem record
  have nd : L.Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
  have val {p} (hp : p∈L) : gridKernel n H p d u=CyclicProjection.Kline N l ((u₀:Int)-(L.idxOf p:Int)) := by
    have eqn : lineSites n d p=L := same_line hp
    have pi : L.idxOf p<N := List.idxOf_lt_length_of_mem hp
    unfold gridKernel; rw [eqn]; change (if p∈L ∧ u∈L then _ else _)=_
    rw [if_pos ⟨hp,record⟩]; exact kernel_reversal nn hh pi ui
  have row := CyclicProjection.kernel_row_sum nn l (u₀:Int)
  change sumF (List.range L.length) (fun i=>CyclicProjection.Kline N l ((u₀:Int)-(i:Int)))=(N:Rat) at row
  rw [←ranks L nd,sum_over_map] at row
  change sumF L _=(N:Rat)
  rw [sumEq _ _ _ (fun p hp=>val hp)]; exact row

theorem sum_in_empty_record (n : Nat) (base d : GridPoint) :
    sumF (lineSites n d base) (fun _=>(1:Rat))=((lineSites n d base).length:Rat) := by
  have go (xs : List GridPoint) : sumF xs (fun _=>(1:Rat))=(xs.length:Rat) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [sumF,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at *; grind only
  exact go _

/-- The manuscript's normalized leading term is |L|/n for the empty
record, or for any feasible specified mark on a special line. -/
theorem either_line_center (n : Nat) (base d : GridPoint) (D heavy : List GridPoint) (old : Option GridPoint)
    {H mu : Rat} (hh : 2<H) (hm : 0≤mu) (small : (n:Rat)*mu≤1) (smallH : mu*H≤1)
    (dn : d.x≠0 ∨ d.y≠0) (dim : D.length≤4) (sep : D.Pairwise nonparallel)
    (nz : ∀e∈D,e.x≠0 ∨ e.y≠0) (hnz : ∀g∈heavy,g.x≠0 ∨ g.y≠0)
    (record : ∀p,old=some p→p∈lineSites n d base) :
    let own := fun p=>match old with | none=>(1:Rat) | some u=>gridKernel n H p d u
    absRat (proxy (linePolynomial n base d D (gridKernel n H) own (gridOK n heavy)) mu-((lineSites n d base).length:Rat))≤
      256*(heavy.length:Rat)*H^5+4*H^2 := by
  cases old with
  | none =>
    have h := actual_line_center n base d D heavy (fun _=>1) hh hm small smallH dn dim sep nz hnz (fun _=>by grind only)
    rwa [sum_in_empty_record] at h
  | some u =>
    have h := actual_line_center n base d D heavy (fun p=>gridKernel n H p d u) hh hm small smallH dn dim sep nz hnz (fun p=>grid_kernel_bounds n hh p d u)
    rwa [sum_in_record n base d u hh (record u rfl)] at h

end AllLine
end AxisAssignments
end NoFourCircle


namespace NoFourCircle
namespace AffineIncidence

/-- Number of solutions of a single affine equation on a box of integer
parameters, with one coefficient per coordinate. No generic-position
hypothesis is imposed on the other coefficients. -/
def boxCount (n : Nat) : List Int → Int → Nat
  | [], s => if s=0 then 1 else 0
  | a::as, s => ((List.range n).map (fun (i : Nat) => boxCount n as (s-a*(i:Int)))).sum

private theorem sum_bounds {α : Type} (xs : List α) (f : α→Nat) (M : Nat)
    (h : ∀ x∈xs, f x≤M) : (xs.map f).sum ≤ xs.length*M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have q := ih (fun v hv => h v (List.mem_cons_of_mem x hv))
    have u := h x (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem swap_sums {α β : Type} (xs : List α) (ys : List β) (f : α→β→Nat) :
    (xs.map (fun x => (ys.map (f x)).sum)).sum =
    (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil =>
    change 0=(ys.map (fun _ => 0)).sum
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using ih
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons,List.sum_cons] at *; omega

private theorem linear_zero_one (xs : List Nat) (nd : xs.Nodup) (a s : Int) (ha : a ≠ 0) :
    (xs.map (fun (i : Nat) => if s-a*(i:Int)=0 then 1 else 0)).sum ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    by_cases hit : s-a*(x:Int)=0
    · have zero : ∀ y∈xs, (if s-a*(y:Int)=0 then 1 else 0 : Nat)=0 := by
        intro y hy
        split
        next he =>
          have h : a*(x:Int)=a*(y:Int) := by omega
          have hxy := Int.eq_of_mul_eq_mul_left ha h
          have e : x=y := by omega
          exact False.elim (hx (e ▸ hy))
        next => rfl
      have z := sum_bounds xs (fun (i : Nat) => if s-a*(i:Int)=0 then 1 else 0) 0
        (fun y hy => Nat.le_of_eq (zero y hy))
      simp only [List.map_cons,List.sum_cons,hit,if_true]; omega
    · simpa only [List.map_cons,List.sum_cons,hit,if_false,Nat.zero_add] using ih ht

private theorem sum_over_pivot (n : Nat) (as : List Int) (a s : Int) (ha : a ≠ 0) :
    ((List.range n).map (fun (i : Nat) => boxCount n as (s-a*(i:Int)))).sum ≤ n^as.length := by
  induction as generalizing s with
  | nil => simpa only [boxCount,List.length_nil,Nat.pow_zero] using
             linear_zero_one (List.range n) List.nodup_range a s ha
  | cons b bs ih =>
    simp only [boxCount]
    rw [swap_sums]
    have bound := sum_bounds (List.range n)
      (fun (j : Nat) => ((List.range n).map (fun (i : Nat) =>
        boxCount n bs (s-a*(i:Int)-b*(j:Int)))).sum) (n^bs.length) (by
        intro j _
        have h := ih (s-b*(j:Int))
        have eq : ∀ i : Nat, s-a*(i:Int)-b*(j:Int)=s-b*(j:Int)-a*(i:Int) := fun i => by omega
        simpa only [eq] using h)
    simp only [List.length_cons,List.length_range,Nat.pow_succ] at *
    simpa only [Nat.mul_comm] using bound

/-- A nonconstant affine incidence eliminates at least one choice. This
also bounds any masked subdomain by first extending to the entire box. -/
theorem nonconstant_box_bound (n : Nat) (as : List Int) (s : Int)
    (active : ∃ a ∈ as, a≠0) :
    boxCount n as s ≤ n^(as.length-1) := by
  induction as generalizing s with
  | nil => simp at active
  | cons a as ih =>
    by_cases ha : a=0
    · obtain ⟨b,hb,hb'⟩ := active
      have ht : b∈as := by rcases List.mem_cons.mp hb with h|h; exact False.elim (hb' (h.trans ha)); exact h
      have ne : 0<as.length := by cases as <;> simp_all
      have q := sum_bounds (List.range n) (fun (i : Nat) => boxCount n as (s-a*(i:Int))) (n^(as.length-1))
        (fun i _ => ih (s-a*(i:Int)) ⟨b,ht,hb'⟩)
      change ((List.range n).map _).sum ≤ n^((as.length+1)-1)
      rw [List.length_range] at q
      rw [show (as.length+1)-1=as.length-1+1 by omega,Nat.pow_succ]
      simpa only [Nat.mul_comm] using q
    · simpa only [boxCount,List.length_cons,Nat.add_sub_cancel] using sum_over_pivot n as a s ha

abbrev Vector := Int × Int
def det (a b : Vector) := a.1*b.2-a.2*b.1
def dot (a b : Vector) := a.1*b.1+a.2*b.2
def param (p v : Vector) (i : Int) : Vector := (p.1+i*v.1,p.2+i*v.2)
def diff (p q : Vector) : Vector := (p.1-q.1,p.2-q.2)

/-- Coefficients of the heavy-direction test on two parameter lines. -/
theorem alignment_equation (p q v w d : Vector) (i j : Int) :
    det (diff (param p v i) (param q w j)) d =
      det (diff p q) d + (det v d)*i - (det w d)*j := by
  unfold det diff param; grind only

/-- Coefficients in the bisector intercept when one endpoint moves on
a line in the retained chord direction. -/
theorem intercept_slope (p q d : Vector) (i : Int) :
    dot (param p d i) d+dot q d = dot p d+dot q d+(dot d d)*i := by
  unfold dot param; grind only
end AffineIncidence

end NoFourCircle



namespace NoFourCircle.Bonferroni

/-- Pascal's recursion for the unnormalised factorial moments of the count. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | b+1, k+1 => binom b (k+1) + binom b k

private def sign : Nat → Int
  | 0 => 1
  | k+1 => -sign k

/-- Sum through order k−1. -/
def truncatedSum (b : Nat) : Nat → Int
  | 0 => 0
  | k+1 => truncatedSum b k + sign k * (binom b k : Int)

private theorem signed_remainder (b k : Nat) :
    truncatedSum (b+1) (k+1) = sign k * (binom b k : Int) := by
  induction k with
  | zero => simp [truncatedSum,sign,binom]
  | succ k ih =>
    rw [truncatedSum,ih,binom,sign,Int.natCast_add]
    grind only

private theorem one_sign (k : Nat) : sign k = 1 ∨ sign k = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => rcases ih with h | h <;> simp [sign,h]

private theorem empty_count (k : Nat) : truncatedSum 0 (k+1) = 1 := by
  induction k with
  | zero => simp [truncatedSum,binom,sign]
  | succ k ih => rw [truncatedSum,ih]; simp [binom]

def vacant (b : Nat) : Int := if b = 0 then 1 else 0

/-- Pointwise Bonferroni bound, with exact binomial coefficient for the error. -/
theorem binomial_remainder (b k : Nat) :
    -(binom b k : Int) ≤ vacant b - truncatedSum b k ∧
     vacant b - truncatedSum b k ≤ (binom b k : Int) := by
  cases k with
  | zero => cases b <;> simp [binom,vacant,truncatedSum]
  | succ k =>
    cases b with
    | zero => rw [empty_count]; simp [vacant,binom]
    | succ b =>
      rw [signed_remainder]
      have h : vacant (b+1) = 0 := by simp [vacant]
      rw [h,binom,Int.natCast_add]
      rcases one_sign k with he | he <;> rw [he] <;> simp <;> omega

/-- Finite weighted sum; unnormalised masses also support a frozen line
record or a root sum. -/
def mass {Ω : Type} (outcomes : List Ω) (w v : Ω → Rat) : Rat :=
  (outcomes.map (fun o => w o * v o)).sum

theorem mass_sub {Ω : Type} (xs : List Ω) (w f g : Ω → Rat) :
    mass xs w (fun a => f a - g a) = mass xs w f - mass xs w g := by
  induction xs with
  | nil => simp [mass]; grind only
  | cons a xs ih => simp only [mass,List.map_cons,List.sum_cons] at *; grind only

theorem mass_mono {Ω : Type} (xs : List Ω) (w f g : Ω → Rat)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (h : ∀ a ∈ xs, f a ≤ g a) :
    mass xs w f ≤ mass xs w g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    have head := Rat.mul_le_mul_of_nonneg_left (h a (by simp)) (hw a (by simp))
    have tail := ih (fun a ha => hw a (by simp [ha])) (fun a ha => h a (by simp [ha]))
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind only

/-- Weighted comparison in (5.6). Incorporating the nonnegative test Y
in the atom weight makes the result apply to both rooted models. -/
theorem weighted_remainder {Ω : Type} (xs : List Ω) (w : Ω → Rat) (count : Ω → Nat)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (k : Nat) :
    let target := mass xs w (fun a => (vacant (count a) : Rat))
    let estimate := mass xs w (fun a => (truncatedSum (count a) k : Rat))
    let err := mass xs w (fun a => (binom (count a) k : Rat))
    (-err) ≤ target - estimate ∧ target - estimate ≤ err := by
  dsimp only
  rw [←mass_sub]
  have lower := mass_mono xs w (fun a => -((binom (count a) k : Nat) : Rat))
    (fun a => (vacant (count a) : Rat) - (truncatedSum (count a) k : Rat)) hw (by
      intro a ha
      have h := Rat.intCast_le_intCast.mpr (binomial_remainder (count a) k).1
      simpa only [Rat.intCast_sub,Rat.intCast_neg,Rat.intCast_natCast] using h)
  have upper := mass_mono xs w (fun a => (vacant (count a) : Rat) - (truncatedSum (count a) k : Rat))
    (fun a => (binom (count a) k : Rat)) hw (by
      intro a ha
      have h := Rat.intCast_le_intCast.mpr (binomial_remainder (count a) k).2
      simpa only [Rat.intCast_sub,Rat.intCast_natCast] using h)
  have hneg : mass xs w (fun a => -((binom (count a) k : Nat) : Rat)) =
      -mass xs w (fun a => (binom (count a) k : Rat)) := by
    clear lower upper hw
    induction xs with
    | nil => simp [mass]; grind only
    | cons a xs ih =>
      simp only [mass,List.map_cons,List.sum_cons] at *
      grind only
  rw [hneg] at lower
  exact ⟨lower,upper⟩

/-- Sum of products over the k-subsets of a list of nonnegative slot masses. -/
def elementary : List Rat → Nat → Rat
  | _, 0 => 1
  | [], _+1 => 0
  | x::xs, k+1 => elementary xs (k+1) + x*elementary xs k

private theorem elementary_nonneg (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) (k : Nat) :
    0 ≤ elementary xs k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [elementary] <;> grind only
  | cons x xs ih =>
    cases k with
    | zero => simp [elementary]; grind only
    | succ k =>
      have ht := fun k => ih (fun y hy => h y (by simp [hy])) k
      have hp := Rat.mul_nonneg (h x (by simp)) (ht k)
      have hq := ht (k+1)
      simp only [elementary]
      grind only

private theorem elementary_one (xs : List Rat) : elementary xs 1 = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [elementary,List.sum_cons] at *; grind only

private theorem adjacent (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) (k : Nat) :
    ((k : Rat)+1)*elementary xs (k+1) ≤ xs.sum*elementary xs k := by
  induction xs generalizing k with
  | nil => simp only [elementary,List.sum_nil]; grind only
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (by simp [hy])
    cases k with
    | zero => rw [elementary_one]; simp [elementary]; grind only
    | succ k =>
      have htop := ih ht (k+1)
      have hlow := Rat.mul_le_mul_of_nonneg_left (ih ht k) hx
      have hpos := Rat.mul_nonneg hx (Rat.mul_nonneg hx (elementary_nonneg xs ht k))
      simp only [elementary,List.sum_cons,Rat.natCast_add,Rat.natCast_ofNat] at *
      grind only

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => factorial k*(k+1)

/-- The factorial suppression in the order-k tail of §5. The constant C₁
may bound the sum of all slot masses, uniformly in their number. -/
theorem elementary_factorial_bound (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) (k : Nat) :
    (factorial k : Rat)*elementary xs k ≤ xs.sum^k := by
  have hs : 0 ≤ xs.sum := by simpa only [←elementary_one] using elementary_nonneg xs h 1
  induction k with
  | zero => simp [factorial,elementary]; grind only
  | succ k ih =>
    have hu := Rat.mul_le_mul_of_nonneg_left (adjacent xs h k) (Rat.natCast_nonneg (a := factorial k))
    have hv := Rat.mul_le_mul_of_nonneg_right ih hs
    simp only [factorial,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat,Rat.pow_succ]
    grind only

end NoFourCircle.Bonferroni


namespace NoFourCircle
namespace Bonferroni

/-- The two truncations bracket the vacancy pointwise with a common
orientation for all outcomes, including a count of zero. -/
private theorem directed_remainder (b k : Nat) :
    0 ≤ sign k*(vacant b-truncatedSum b k) := by
  cases k with
  | zero => cases b <;> simp [sign,truncatedSum,vacant]
  | succ k =>
    cases b with
    | zero => rw [empty_count]; simp [vacant]
    | succ b =>
      rw [signed_remainder,sign]
      have h : vacant (b+1)=0 := by simp [vacant]
      rcases one_sign k with hs|hs <;> simp [h,hs]

structure VacancyTest (Ω : Type) where
  atoms : List Ω
  weight : Ω → Rat
  count : Ω → Nat
  pos : ∀ o ∈ atoms, 0 ≤ weight o

def VacancyTest.target {Ω : Type} (A : VacancyTest Ω) :=
  mass A.atoms A.weight (fun o => (vacant (A.count o):Rat))

def VacancyTest.partialSum {Ω : Type} (A : VacancyTest Ω) (k : Nat) :=
  mass A.atoms A.weight (fun o => (truncatedSum (A.count o) k:Rat))

def VacancyTest.moment {Ω : Type} (A : VacancyTest Ω) (k : Nat) :=
  mass A.atoms A.weight (fun o => (binom (A.count o) k:Rat))

private theorem signed_integral {Ω : Type} (xs : List Ω) (w : Ω → Rat) (f g : Ω → Rat)
    (s : Rat) :
    mass xs w (fun o=>f o + s*g o)=mass xs w f + s*mass xs w g := by
  induction xs with
  | nil => simp [mass]; grind only
  | cons a xs ih => simp only [mass,List.map_cons,List.sum_cons] at *; grind only

private theorem partial_succ {Ω : Type} (A : VacancyTest Ω) (k : Nat) :
    A.partialSum (k+1) = A.partialSum k+(sign k : Rat)*A.moment k := by
  unfold VacancyTest.partialSum VacancyTest.moment
  simp only [truncatedSum,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast]
  exact signed_integral _ _ _ _ _

private theorem bracket {Ω : Type} (A : VacancyTest Ω) (k : Nat) :
    (sign k=1 → A.partialSum k≤A.target ∧ A.target≤A.partialSum k+A.moment k) ∧
    (sign k=(-1) → A.target≤A.partialSum k ∧ A.partialSum k-A.moment k≤A.target) := by
  have rem := weighted_remainder A.atoms A.weight A.count A.pos k
  change -A.moment k≤A.target-A.partialSum k ∧ A.target-A.partialSum k≤A.moment k at rem
  constructor
  · intro hs
    have h := mass_mono A.atoms A.weight (fun o=>(truncatedSum (A.count o) k:Rat))
      (fun o=>(vacant (A.count o):Rat)) A.pos (by
        intro o ho; apply Rat.intCast_le_intCast.mpr
        have t := directed_remainder (A.count o) k; rw [hs,Int.one_mul] at t; omega)
    change A.partialSum k≤A.target at h
    exact ⟨h,by grind only⟩
  · intro hs
    have h := mass_mono A.atoms A.weight (fun o=>(vacant (A.count o):Rat))
      (fun o=>(truncatedSum (A.count o) k:Rat)) A.pos (by
        intro o ho; apply Rat.intCast_le_intCast.mpr
        have t := directed_remainder (A.count o) k; rw [hs] at t; omega)
    change A.target≤A.partialSum k at h
    exact ⟨h,by grind only⟩

def discrepancySum (e : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k+1 => discrepancySum e k+e k

private theorem partial_comparison {Ω Ψ : Type} (A : VacancyTest Ω) (B : VacancyTest Ψ)
    (e : Nat → Rat) (k : Nat)
    (hm : ∀ j<k, -e j≤A.moment j-B.moment j ∧ A.moment j-B.moment j≤e j) :
    -discrepancySum e k≤A.partialSum k-B.partialSum k ∧
      A.partialSum k-B.partialSum k≤discrepancySum e k := by
  induction k with
  | zero =>
    have z {T : Type} (X : VacancyTest T) : X.partialSum 0=0 := by
      unfold VacancyTest.partialSum mass
      induction X.atoms with
      | nil => rfl
      | cons a xs ih => simpa [truncatedSum,Rat.mul_zero,Rat.zero_add] using ih
    rw [z,z]; unfold discrepancySum; grind only
  | succ k ih =>
    have a := ih (fun j hj=>hm j (by omega))
    have b := hm k (by omega)
    rw [partial_succ,partial_succ,discrepancySum]
    rcases one_sign k with h|h <;> rw [h] <;> simp only [Rat.intCast_neg,Rat.intCast_one] <;> grind only

/-- Comparison of actual and model vacancy moments, over different spaces.
The reference kth factorial moment enters only once. Errors through order
k include coincident probes and may be specified on any common root scale. -/
theorem vacancy_transfer {Ω Ψ : Type} (A : VacancyTest Ω) (B : VacancyTest Ψ)
    (e : Nat → Rat) (k : Nat)
    (hm : ∀ j≤k, -e j≤A.moment j-B.moment j ∧ A.moment j-B.moment j≤e j) :
    -(discrepancySum e (k+1)+B.moment k) ≤ A.target-B.target ∧
     A.target-B.target ≤ discrepancySum e (k+1)+B.moment k := by
  have p := partial_comparison A B e k (fun j hj => hm j (by omega))
  have m := hm k (by omega)
  rw [discrepancySum]
  rcases one_sign k with h|h
  · have a := (bracket A k).1 h
    have b := (bracket B k).1 h
    grind only
  · have a := (bracket A k).2 h
    have b := (bracket B k).2 h
    grind only
end Bonferroni

end NoFourCircle


namespace NoFourCircle

namespace MomentBandwidth

private theorem cubic_exp (t : Nat) : (12+t+1)^3 ≤ 2^(12+t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have he : 2*(12+t+1)^3 = (12+t+1+1)^3+(t^3+36*t^2+426*t+1650) := by grind
    have hs : (12+t+1+1)^3 ≤ 2*(12+t+1)^3 := he ▸ Nat.le_add_right _ _
    have hm := Nat.mul_le_mul_left 2 ih
    change (12+t+1+1)^3 ≤ 2^(12+t+1)
    rw [Nat.pow_succ 2 (12+t),Nat.mul_comm _ 2]
    exact Nat.le_trans hs hm

private theorem factorial_tail (t j : Nat) : t^j ≤ Bonferroni.factorial (t+j) := by
  have hpos (v : Nat) : 0 < Bonferroni.factorial v := by
    induction v with
    | zero => decide
    | succ v ih => exact Nat.mul_pos ih (by omega)
  induction j with
  | zero => simpa only [Nat.pow_zero,Nat.add_zero] using hpos t
  | succ j ih =>
    change t^j*t ≤ Bonferroni.factorial (t+j)*(t+j+1)
    exact Nat.mul_le_mul ih (by omega)

private theorem two_ge_index (t : Nat) : t+1 ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih => rw [Nat.pow_succ]; omega

/-- A smaller bandwidth suffices for the main O(n/log n) rate:
H=R² and k=2(⌊log₂ R⌋+1). For arbitrary absolute constants, each of the
two errors in (5.1) is at most H^(-M) eventually, after absorbing any fixed
prefactors by increasing M. The finite inequalities below clear all
denominators. The first uses n^(-1/4), a weaker saving than n^(-2/5). -/
theorem polynomial_bandwidth (C C₀ C₁ fixed M : Nat) :
    ∃ R₀ : Nat, ∀ R ≥ R₀, ∀ n : Nat, 2^R ≤ n →
      let H := R^2
      let k := 2*(R.log2+1)
      fixed+3*k ≤ R ∧
      (H^M*((H+2)*(k+2))^(C*(k+1)))^4 ≤ n ∧
      H^(C₀+M)*C₁^k ≤ Bonferroni.factorial k := by
  let big := 16+fixed+8*M+100*C+2^(2*(C₀+M))*(C₁^2)
  refine ⟨2^big,?_⟩
  intro R hR n hn
  have rp : 0<R := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hR
  let t := R.log2+1
  have ht0 : big ≤ R.log2 := (Nat.le_log2 (by omega)).mpr hR
  have ht : 0<t := by dsimp [t]; omega
  have hlt : R ≤ 2^t := by
    apply Nat.le_of_lt
    apply Nat.lt_of_not_ge
    intro h
    have ht' := (Nat.le_log2 (by omega : R ≠ 0)).mpr h
    dsimp [t] at ht'
    omega
  have c := cubic_exp (R.log2-12)
  have el : 12+(R.log2-12)=R.log2 := by unfold big at ht0; omega
  rw [el] at c
  have cube : t*t*t ≤ R := by
    simpa only [t,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using
      Nat.le_trans c (Nat.log2_self_le (by omega : R ≠ 0))
  have tSq : 1 ≤ t*t := Nat.mul_pos ht ht
  have tCube1 : t ≤ t*t*t := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right t tSq
  have hbase : R^2 ≤ 2^(2*t) := by
    calc
      _ ≤ (2^t)^2 := Nat.pow_le_pow_left hlt _
      _ = _ := by rw [←Nat.pow_mul,Nat.mul_comm t 2]
  have hplus : R^2+2 ≤ 2^(2*t+1) := by
    have q : 2 ≤ 2^(2*t) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤2*t)
    rw [Nat.pow_succ 2 (2*t)]; omega
  have hmore : 2*t+2 ≤ 2^(t+1) := by
    have := two_ge_index t; rw [Nat.pow_succ]; omega
  have hkernel : (R^2+2)*(2*t+2) ≤ 2^(3*t+2) := by
    have h := Nat.mul_le_mul hplus hmore
    rw [←Nat.pow_add] at h
    simpa only [show 2*t+1+(t+1)=3*t+2 by omega] using h
  have hpoly : (2*t*M+(3*t+2)*(C*(2*t+1)))*4 ≤ t*t*t := by
    have ht1 : 8*M+60*C ≤ t := by unfold big at ht0; dsimp [t]; omega
    have hm1 := Nat.mul_le_mul (show 3*t+2 ≤ 5*t by omega) (show 2*t+1 ≤ 3*t by omega)
    have hm2 := Nat.mul_le_mul_left (4*C) hm1
    have hm3 : (8*M)*t ≤ (8*M)*(t*t) := by
      apply Nat.mul_le_mul_left
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left t ht
    have hm4 := Nat.mul_le_mul_right (t*t) ht1
    grind only
  have hcut : fixed+3*(2*t) ≤ R := by
    have ha : fixed ≤ t := by unfold big at ht0; dsimp [t]; omega
    have hb : 7 ≤ t := by unfold big at ht0; dsimp [t]; omega
    have q := Nat.mul_le_mul_right t (show 7 ≤ t*t by
      have z := Nat.mul_le_mul hb hb; omega)
    omega
  refine ⟨hcut,?_,?_⟩
  · have hh := Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hbase M)
          (Nat.pow_le_pow_left hkernel (C*(2*t+1)))) 4
    simp only [←Nat.pow_mul,←Nat.pow_add] at hh
    change ((R^2)^M*((R^2+2)*(2*t+2))^(C*(2*t+1)))^4 ≤ n
    rw [←Nat.pow_mul R 2 M]
    exact Nat.le_trans hh (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans hpoly cube)) hn)
  · have ht1 : 2^(2*(C₀+M))*(C₁^2) ≤ t := by unfold big at ht0; dsimp [t]; omega
    have hfac := factorial_tail t t
    have hp := Nat.pow_le_pow_left ht1 t
    rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at hp
    have hg := Nat.pow_le_pow_left hbase (C₀+M)
    rw [←Nat.pow_mul 2 (2*t) (C₀+M)] at hg
    have ee : 2*t*(C₀+M) = 2*(C₀+M)*t := by ac_rfl
    rw [ee] at hg
    change (R^2)^(C₀+M)*C₁^(2*t) ≤ Bonferroni.factorial (2*t)
    have hh := Nat.le_trans (Nat.mul_le_mul_right (C₁^(2*t)) hg) (Nat.le_trans hp hfac)
    simpa only [Nat.two_mul] using hh

end MomentBandwidth

end NoFourCircle



namespace NoFourCircle.FractionalClipping

/-- A list sum with a specified summand, to keep the two incidence counts
at each end of an edge in the same representation. -/
def total {A : Type} (xs : List A) (f : A → Rat) := (xs.map f).sum

private theorem total_mono {A : Type} (xs : List A) (f g : A → Rat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (by simp)
    simp only [total,List.map_cons,List.sum_cons] at *
    grind only

private theorem total_add {A : Type} (xs : List A) (f g : A → Rat) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]; grind only
  | cons a as ih => simp only [total,List.map_cons,List.sum_cons] at *; grind only

private theorem total_factor {A : Type} (xs : List A) (f : A → Rat) (c : Rat) :
    total xs (fun a => c*f a) = c*total xs f := by
  induction xs with
  | nil => simp [total,Rat.mul_zero]
  | cons a as ih => simp only [total,List.map_cons,List.sum_cons] at *; grind only

private theorem total_zero {A : Type} (xs : List A) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => change 0+total xs (fun _ => 0) = 0; rw [ih,Rat.zero_add]

private theorem transpose {A B : Type} (xs : List A) (ys : List B) (f : A → B → Rat) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    change total ys (f x) + total xs (fun a => total ys (f a)) =
      total ys (fun b => f x b + total xs (fun a => f a b))
    rw [total_add,ih]

/-- A saturated vertex rescales by its capacity divided by its old degree. -/
def factor (capacity degree : Rat) : Rat := if capacity < degree then capacity/degree else 1

def excess (degree capacity : Rat) : Rat := max (degree-capacity) 0

private theorem factor_spec (c z : Rat) (hc : 0 ≤ c) :
    0 ≤ factor c z ∧ factor c z ≤ 1 ∧ factor c z*z ≤ c ∧
      (1-factor c z)*z = excess z c := by
  by_cases h : c<z
  · have hp : 0<z := by grind only
    have he : c/z*z=c := Rat.div_mul_cancel (by grind only)
    have hu : c/z ≤ 1 := by
      apply Rat.le_of_mul_le_mul_right _ hp
      grind only
    have hv : 0 ≤ c/z := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg hc (Rat.le_of_lt (Rat.inv_pos.mpr hp))
    simp only [factor,h,if_true,excess,Rat.max_def]
    split <;> grind only
  · simp only [factor,h,if_false,excess,Rat.max_def]
    split <;> grind only

/-- Minimum retention over all incident resources; the empty minimum is one. -/
def retain {V : Type} (vs : List V) (inc : V → Bool) (f : V → Rat) : Rat :=
  match vs with
  | [] => 1
  | v::us => if inc v then min (f v) (retain us inc f) else retain us inc f

private theorem retain_bounds {V : Type} (vs : List V) (inc : V → Bool) (f : V → Rat)
    (h : ∀ v ∈ vs, 0 ≤ f v ∧ f v ≤ 1) :
    0 ≤ retain vs inc f ∧ retain vs inc f ≤ 1 ∧
      (∀ v ∈ vs, inc v = true → retain vs inc f ≤ f v) ∧
      1-retain vs inc f ≤ total vs (fun v => if inc v then 1-f v else 0) := by
  induction vs with
  | nil => simp [retain,total]; grind only
  | cons a vs ih =>
    obtain ⟨h0,h1,mn,loss⟩ := ih (fun v hv => h v (List.mem_cons_of_mem a hv))
    obtain ⟨h2,h3⟩ := h a (by simp)
    have base : 0 ≤ total vs (fun v => if inc v then 1-f v else 0) := by grind only
    cases hh : inc a with
    | false =>
      simp only [retain,hh,Bool.false_eq_true,if_false,total,List.map_cons,List.sum_cons,Rat.zero_add]
      refine ⟨h0,h1,?_,loss⟩
      intro v hv hi
      rcases List.mem_cons.mp hv with rfl | hv
      · simp [hh] at hi
      · exact mn v hv hi
    | true =>
      simp only [retain,hh,if_true,total,List.map_cons,List.sum_cons,Rat.min_def]
      split <;> rename_i he
      · refine ⟨h2,h3,?_,?_⟩
        · intro v hv hi
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Rat.le_refl
          · have := mn v hv hi; grind only
        · unfold total at base; grind only
      · refine ⟨h0,h1,?_,?_⟩
        · intro v hv hi
          rcases List.mem_cons.mp hv with rfl | hv
          · grind only
          · exact mn v hv hi
        · unfold total at loss; grind only

def degree {A V : Type} (edges : List A) (inc : A → V → Bool) (w : A → Rat) (v : V) : Rat :=
  total edges (fun a => if inc a v then w a else 0)

def clipped {A V : Type} (edges : List A) (vs : List V) (inc : A → V → Bool)
    (w : A → Rat) (cap : V → Rat) (a : A) : Rat :=
  w a * retain vs (inc a) (fun v => factor (cap v) (degree edges inc w v))

/-- The deterministic clipping in Proposition 6.2. Both inequalities are for
the same set of new edge weights, simultaneously for every real resource. -/
theorem simultaneous_clipping {A V : Type} (edges : List A) (vs : List V)
    (inc : A → V → Bool) (w : A → Rat) (cap : V → Rat)
    (hw : ∀ a ∈ edges, 0 ≤ w a) (hc : ∀ v ∈ vs, 0 ≤ cap v) :
    let newWeight := clipped edges vs inc w cap
    (∀ a ∈ edges, 0 ≤ newWeight a ∧ newWeight a ≤ w a) ∧
    (∀ v ∈ vs, degree edges inc newWeight v ≤ cap v) ∧
    total edges (fun a => w a-newWeight a) ≤
       total vs (fun v => excess (degree edges inc w v) (cap v)) := by
  let z := degree edges inc w
  let f := fun v => factor (cap v) (z v)
  have facts := fun v hv => factor_spec (cap v) (z v) (hc v hv)
  have bounds := fun a => retain_bounds vs (inc a) f (fun v hv => ⟨(facts v hv).1,(facts v hv).2.1⟩)
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨lo,hi,_⟩ := bounds a
    exact ⟨Rat.mul_nonneg (hw a ha) lo, by
      have h := Rat.mul_le_mul_of_nonneg_left hi (hw a ha)
      simpa [clipped,z,f,Rat.mul_one] using h⟩
  · intro v hv
    have h1 := total_mono edges
      (fun a => if inc a v then clipped edges vs inc w cap a else 0)
      (fun a => f v*(if inc a v then w a else 0)) (by
        intro a ha
        dsimp only
        cases hinc : inc a v with
        | false => simp [Rat.mul_zero]; exact Rat.le_refl
        | true =>
          have h := Rat.mul_le_mul_of_nonneg_left ((bounds a).2.2.1 v hv hinc) (hw a ha)
          simpa [clipped,f,z,Rat.mul_comm] using h)
    rw [total_factor] at h1
    exact Rat.le_trans h1 (facts v hv).2.2.1
  · let cost := fun a v => (1-f v)*(if inc a v then w a else 0)
    have he a : total vs (cost a) = w a*total vs (fun v => if inc a v then 1-f v else 0) := by
      rw [←total_factor]
      unfold total
      congr 1
      apply List.map_congr_left
      intro v hv
      cases hinc : inc a v <;> simp [cost,hinc,Rat.mul_zero,Rat.mul_comm]
    have h1 := total_mono edges (fun a => w a-clipped edges vs inc w cap a)
      (fun a => total vs (cost a)) (by
        intro a ha
        change w a-clipped edges vs inc w cap a ≤ total vs (cost a)
        rw [he]
        have h := Rat.mul_le_mul_of_nonneg_left (bounds a).2.2.2 (hw a ha)
        change w a - w a * retain vs (inc a) f ≤ _
        grind only)
    rw [transpose] at h1
    have h2 : ∀ v ∈ vs, total edges (fun a => cost a v) = excess (z v) (cap v) := by
      intro v hv
      unfold cost
      rw [total_factor]
      exact (facts v hv).2.2.2
    exact Rat.le_trans h1 (total_mono vs _ _ (fun v hv => by rw [h2 v hv]; exact Rat.le_refl))

end NoFourCircle.FractionalClipping



namespace NoFourCircle.LightTrapezoid

/-- The four unoriented lines of height one. -/
inductive Special where | horizontal | vertical | rising | falling
  deriving DecidableEq, Repr

/-- det((a,b),e), with (-1,1) representing the falling direction. -/
def Special.A (e : Special) (a b : Int) : Int :=
  match e with
  | .horizontal => -b | .vertical => a | .rising => a-b | .falling => a+b

/-- det((-b,a),e). -/
def Special.B (e : Special) (a b : Int) : Int :=
  match e with
  | .horizontal => -a | .vertical => -b | .rising => -(a+b) | .falling => a-b

def height (a b : Int) : Nat := max a.natAbs b.natAbs

private theorem bezout_nat (m n : Nat) :
    ∃ x y : Int, x*(m : Int)+y*(n : Int) = (Nat.gcd m n : Int) := by
  induction m,n using Nat.gcd.induction with
  | H0 n => exact ⟨0,1,by simp⟩
  | H1 m n _ ih =>
    obtain ⟨x,y,h⟩ := ih
    refine ⟨y-x*(n/m : Nat),x,?_⟩
    have hdiv := congrArg Int.ofNat (Nat.div_add_mod n m)
    change ((m*(n/m)+n%m : Nat) : Int) = (n : Int) at hdiv
    simp only [Int.natCast_add,Int.natCast_mul] at hdiv
    rw [Nat.gcd_rec m n,← h]
    grind only

theorem coprime_bezout {a b : Int} (hp : Int.gcd a b=1) :
    ∃ x y : Int, x*a+y*b=1 := by
  obtain ⟨x,y,h⟩ := bezout_nat a.natAbs b.natAbs
  change Nat.gcd a.natAbs b.natAbs = 1 at hp
  rw [hp] at h
  rcases Int.natAbs_eq a with ha|ha <;> rcases Int.natAbs_eq b with hb|hb
  · exact ⟨x,y,by grind only⟩
  · exact ⟨x,-y,by grind only⟩
  · exact ⟨-x,y,by grind only⟩
  · exact ⟨-x,-y,by grind only⟩

theorem special_bezout (e : Special) {a b : Int} (hp : Int.gcd a b=1) :
    ∃ x y : Int, x*e.A a b+y*e.B a b=2 := by
  obtain ⟨x,y,h⟩ := coprime_bezout hp
  cases e with
  | horizontal => exact ⟨-2*y,-2*x,by simp only [Special.A,Special.B]; grind only⟩
  | vertical => exact ⟨2*x,-2*y,by simp only [Special.A,Special.B]; grind only⟩
  | rising => exact ⟨x-y,-(x+y),by simp only [Special.A,Special.B]; grind only⟩
  | falling => exact ⟨x+y,x-y,by simp only [Special.A,Special.B]; grind only⟩

private theorem height_diag (a b : Int) :
    height a b ≤ max (a+b).natAbs (a-b).natAbs := by
  unfold height
  rcases Int.natAbs_eq a with h1|h1 <;> rcases Int.natAbs_eq b with h2|h2 <;>
    rcases Int.natAbs_eq (a+b) with h3|h3 <;> rcases Int.natAbs_eq (a-b) with h4|h4 <;> omega

theorem special_coefficient_height (e : Special) (a b : Int) :
    height a b ≤ max (e.A a b).natAbs (e.B a b).natAbs := by
  have h := height_diag a b
  cases e <;> simp [Special.A, Special.B, height, Nat.max_comm] at * <;> omega

/-- For a special crossing, the primitive base direction determines a single
nonzero integer parameter. Using 2 in place of the gcd works for all four
directions and preserves injectivity, even when the gcd is one. -/
theorem encode_crossing (e : Special) {a b : Int} (hp : Int.gcd a b = 1) :
    ∃ encode : Int → Int → Int, ∀ t w : Int,
        e.A a b*t + e.B a b*w=0 →
        e.B a b*encode t w=2*t ∧ e.A a b*encode t w= -2*w := by
  obtain ⟨x,y,h⟩ := special_bezout e hp
  refine ⟨fun t w => y*t-x*w,?_⟩
  intro t w h0
  change _*(y*t-x*w)=2*t ∧ _*(y*t-x*w)= -2*w
  constructor
  · calc
      _ = (x*e.A a b+y*e.B a b)*t-x*(e.A a b*t+e.B a b*w) := by grind only
      _ = _ := by rw [h,h0]; grind only
  · calc
      _ = y*(e.A a b*t+e.B a b*w)-(x*e.A a b+y*e.B a b)*w := by grind only
      _ = _ := by rw [h,h0]; grind only

/-- The code k of a crossing has |k|h² ≤ 4n. Thus no such crossing can
occur at height h > 2√n. The step bounds include the doubled midpoint
displacement, so there is no implicit parity or integrality assumption. -/
theorem crossing_code_bound (e : Special) {a b t w k : Int} {n : Nat}
    (ht : t.natAbs*height a b ≤ 2*n) (hw : w.natAbs*height a b ≤ 2*n)
    (hB : e.B a b*k = 2*t) (hA : e.A a b*k = -2*w) :
    k.natAbs*(height a b*height a b) ≤ 4*n := by
  have sB := congrArg Int.natAbs hB
  have sA := congrArg Int.natAbs hA
  simp only [Int.natAbs_mul] at sA sB
  change (e.B a b).natAbs*k.natAbs=2*t.natAbs at sB
  change (e.A a b).natAbs*k.natAbs=2*w.natAbs at sA
  have base := special_coefficient_height e a b
  have big : height a b ≤ (e.A a b).natAbs ∨ height a b ≤ (e.B a b).natAbs := by omega
  rcases big with ha|hb
  · have h := Nat.mul_le_mul_right (height a b) (Nat.mul_le_mul_right k.natAbs ha)
    rw [sA] at h
    calc
      _ = height a b*k.natAbs*height a b := by ac_rfl
      _ ≤ 2*w.natAbs*height a b := h
      _ ≤ 4*n := by rw [Nat.mul_assoc]; omega
  · have h := Nat.mul_le_mul_right (height a b) (Nat.mul_le_mul_right k.natAbs hb)
    rw [sB] at h
    calc
      _ = height a b*k.natAbs*height a b := by ac_rfl
      _ ≤ 2*t.natAbs*height a b := h
      _ ≤ 4*n := by rw [Nat.mul_assoc]; omega


structure Parameters where
  u : Int
  t : Int
  w : Int
  deriving DecidableEq

def Valid (n : Nat) (a b : Int) (e : Special) (p : Parameters) : Prop :=
  p.u ≠ 0 ∧ p.w ≠ 0 ∧ p.u.natAbs*height a b ≤ n ∧
  p.t.natAbs*height a b ≤ 2*n ∧ p.w.natAbs*height a b ≤ 2*n ∧
  e.A a b*p.t+e.B a b*p.w=0

/-- The integers of absolute value at most m other than zero. -/
def signedInterval (m : Nat) : List Int :=
  let positive := (List.range m).map (fun i => ((i+1 : Nat) : Int))
  positive ++ positive.map Neg.neg

theorem signedInterval_length (m : Nat) : (signedInterval m).length = 2*m := by
  simp [signedInterval]; omega

theorem mem_signedInterval {z : Int} {m : Nat} (hz : z ≠ 0) (hm : z.natAbs ≤ m) :
    z ∈ signedInterval m := by
  have hp : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hi : z.natAbs-1 ∈ List.range m := List.mem_range.mpr (by omega)
  have hx : (z.natAbs : Int) ∈ (List.range m).map (fun i => ((i+1 : Nat) : Int)) :=
    List.mem_map.mpr ⟨z.natAbs-1,hi,by omega⟩
  rcases Int.natAbs_eq z with h|h
  · exact List.mem_append_left _ (h ▸ hx)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hx,h.symm⟩)

theorem pairwise_capacity {α : Type} [DecidableEq α] (xs ys : List α)
    (hd : xs.Nodup) (hc : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hx := List.nodup_cons.mp hd
    have ha : a ∈ ys := hc a (by simp)
    have ht := ih (ys.erase a) hx.2 (by
      intro b hb
      have hba : b ≠ a := by intro e; exact hx.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (hc _ (List.mem_cons_of_mem _ hb)))
    have he := List.length_erase_of_mem ha
    have hp := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem codeBox_length (xs ys : List Int) :
    (xs.flatMap (fun u => ys.map (fun k => (u,k)))).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons u xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

/-- For each fixed base direction, special direction, role of the endpoints
and starting site, every duplicate-free list of feasible parameter triples
has length at most 4 floor(n/h) floor(4n/h²). -/
theorem fixed_direction_count {n : Nat} {a b : Int} (hp : Int.gcd a b = 1)
    (hpos : 0 < height a b) (e : Special) (ps : List Parameters)
    (hd : ps.Nodup) (hv : ∀ p ∈ ps, Valid n a b e p) :
    ps.length ≤ 4*(n/height a b)*(4*n/(height a b*height a b)) := by
  let h := height a b
  obtain ⟨encode,henc⟩ := encode_crossing e hp
  let code := fun p : Parameters => (p.u,encode p.t p.w)
  let us := signedInterval (n/h)
  let ks := signedInterval (4*n/(h*h))
  let box := us.flatMap (fun u => ks.map (fun k => (u,k)))
  have inj : (ps.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := hd)
    intro p q hp' hq' hne heq
    obtain ⟨hBu,hAu⟩ := henc _ _ (hv p hp').2.2.2.2.2
    obtain ⟨hBv,hAv⟩ := henc _ _ (hv q hq').2.2.2.2.2
    have eu : p.u=q.u := congrArg Prod.fst heq
    have ek : encode p.t p.w=encode q.t q.w := congrArg Prod.snd heq
    rw [ek] at hBu hAu
    have et : p.t=q.t := by omega
    have ew : p.w=q.w := by omega
    apply hne
    cases p; cases q; simp_all
  have contains : ∀ c ∈ ps.map code, c ∈ box := by
    rintro _ hc
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hc
    obtain ⟨hu,hw,huH,htH,hwH,heq⟩ := hv p hp'
    obtain ⟨hB,hA⟩ := henc _ _ heq
    have hk := crossing_code_bound e htH hwH hB hA
    have hk0 : encode p.t p.w ≠ 0 := by intro hz; rw [hz,Int.mul_zero] at hA; omega
    have uin : p.u ∈ us := mem_signedInterval hu ((Nat.le_div_iff_mul_le hpos).mpr huH)
    have kin : encode p.t p.w ∈ ks := mem_signedInterval hk0
      ((Nat.le_div_iff_mul_le (Nat.mul_pos hpos hpos)).mpr hk)
    exact List.mem_flatMap.mpr ⟨p.u,uin,List.mem_map.mpr ⟨_,kin,rfl⟩⟩
  have bound := pairwise_capacity (ps.map code) box inj contains
  rw [List.length_map] at bound
  calc
    _ ≤ box.length := bound
    _ = (2*(n/h))*(2*(4*n/(h*h))) := by
      change (us.flatMap (fun u => ks.map (fun k => (u,k)))).length = _
      rw [codeBox_length,signedInterval_length,signedInterval_length]
    _ = _ := by dsimp only [h]; grind only


/-- Four lattice vertices, with the origin x₀ supplied separately. The first
base runs from x₀ to q; the other runs from r to s. -/
abbrev Site := Int × Int

structure Shape where
  q : Site
  r : Site
  s : Site
  deriving DecidableEq

def InSquare (n : Nat) (p : Site) : Prop :=
  0 ≤ p.1 ∧ p.1 < (n : Int) ∧ 0 ≤ p.2 ∧ p.2 < (n : Int)

def centerX (x : Site) (z : Shape) : Int := z.r.1+z.s.1-x.1-z.q.1

def centerY (x : Site) (z : Shape) : Int := z.r.2+z.s.2-x.2-z.q.2

/-- Both bases have primitive direction (a,b), their midpoint difference is
nonzero and perpendicular to (a,b), and the crossing from x to r is special.
The two signed integer steps describe the base displacements. Any of the
four choices of a crossing can occupy this role by reversing base endpoints. -/
def Exceptional (n : Nat) (a b : Int) (e : Special) (x : Site) (z : Shape) : Prop :=
  InSquare n x ∧ InSquare n z.q ∧ InSquare n z.r ∧ InSquare n z.s ∧
  (∃ u v : Int, u ≠ 0 ∧ z.q.1-x.1=u*a ∧ z.q.2-x.2=u*b ∧
       z.s.1-z.r.1=v*a ∧ z.s.2-z.r.2=v*b) ∧
  a*centerX x z+b*centerY x z=0 ∧ (centerX x z ≠ 0 ∨ centerY x z ≠ 0) ∧
  e.A (z.r.1-x.1) (z.r.2-x.2)=0

private def coords (coefX coefY : Int) (x : Site) (z : Shape) : Parameters :=
  let u := coefX*(z.q.1-x.1)+coefY*(z.q.2-x.2)
  let v := coefX*(z.s.1-z.r.1)+coefY*(z.s.2-z.r.2)
  ⟨u,u-v,coefX*centerY x z-coefY*centerX x z⟩

private def Realizes (a b : Int) (x : Site) (z : Shape) (p : Parameters) : Prop :=
  z.q.1-x.1=p.u*a ∧ z.q.2-x.2=p.u*b ∧
  2*(z.r.1-x.1)=p.t*a-p.w*b ∧ 2*(z.r.2-x.2)=p.t*b+p.w*a ∧
  z.s.1-z.r.1=(p.u-p.t)*a ∧ z.s.2-z.r.2=(p.u-p.t)*b

private theorem product_height (a b m : Int) (B : Nat)
    (h1 : (m*a).natAbs ≤ B) (h2 : (m*b).natAbs ≤ B) : m.natAbs*height a b ≤ B := by
  simp only [Int.natAbs_mul] at h1 h2
  cases Nat.le_total a.natAbs b.natAbs with
  | inl h => simpa [height,Nat.max_eq_right h] using h2
  | inr h => simpa [height,Nat.max_eq_left h] using h1



def Trapezoid (n : Nat) (a b : Int) (x : Site) (z : Shape) : Prop :=
  InSquare n x ∧ InSquare n z.q ∧ InSquare n z.r ∧ InSquare n z.s ∧
  (∃ u v : Int, u ≠ 0 ∧ z.q.1-x.1=u*a ∧ z.q.2-x.2=u*b ∧
       z.s.1-z.r.1=v*a ∧ z.s.2-z.r.2=v*b) ∧
  a*centerX x z+b*centerY x z=0 ∧ (centerX x z ≠ 0 ∨ centerY x z ≠ 0)

def GeneralValid (n : Nat) (a b : Int) (p : Parameters) : Prop :=
  p.u ≠ 0 ∧ p.w ≠ 0 ∧ p.u.natAbs*height a b ≤ n ∧
  p.t.natAbs*height a b ≤ 2*n ∧ p.w.natAbs*height a b ≤ 2*n

private theorem trapezoid_encodes {n : Nat} {a b c d : Int} (hc : c*a+d*b=1)
    (x : Site) (z : Shape) (hz : Trapezoid n a b x z) :
    Realizes a b x z (coords c d x z) ∧ GeneralValid n a b (coords c d x z) := by
  obtain ⟨hx,hq,hr,hs,⟨u,v,hu,hux,huy,hvx,hvy⟩,horth,hcent⟩ := hz
  obtain ⟨hx1,hx2,hx3,hx4⟩ := hx
  obtain ⟨hq1,hq2,hq3,hq4⟩ := hq
  obtain ⟨hr1,hr2,hr3,hr4⟩ := hr
  obtain ⟨hs1,hs2,hs3,hs4⟩ := hs
  let w := c*centerY x z-d*centerX x z
  have hW : -b*w=centerX x z ∧ a*w=centerY x z := by
    dsimp only [w]
    constructor
    · calc
        _ = (c*a+d*b)*centerX x z-c*(a*centerX x z+b*centerY x z) := by grind only
        _ = _ := by rw [horth,hc]; grind only
    · calc
        _ = (c*a+d*b)*centerY x z-d*(a*centerX x z+b*centerY x z) := by grind only
        _ = _ := by rw [horth,hc]; grind only
  have hw := hW.1
  have hh := hW.2
  have hco : coords c d x z = ⟨u,u-v,w⟩ := by
    simp only [coords,hux,huy,hvx,hvy]
    have h1 : c*(u*a)+d*(u*b)=u := by calc
      _=u*(c*a+d*b) := by grind only
      _=_ := by rw [hc]; simp
    have h2 : c*(v*a)+d*(v*b)=v := by calc
      _=v*(c*a+d*b) := by grind only
      _=_ := by rw [hc]; simp
    rw [h1,h2]
  rw [hco]
  have hwu : w ≠ 0 := by
    intro h
    rw [h,Int.mul_zero] at hw hh
    omega
  have hU := product_height a b u n (by
    rw [←hux]; rcases Int.natAbs_eq (z.q.1-x.1) with h|h <;> omega) (by
    rw [←huy]; rcases Int.natAbs_eq (z.q.2-x.2) with h|h <;> omega)
  have hV := product_height a b v n (by
    rw [←hvx]; rcases Int.natAbs_eq (z.s.1-z.r.1) with h|h <;> omega) (by
    rw [←hvy]; rcases Int.natAbs_eq (z.s.2-z.r.2) with h|h <;> omega)
  have hT := Nat.mul_le_mul_right (height a b) (Int.natAbs_sub_le u v)
  rw [Nat.add_mul] at hT
  have hca : (w*a).natAbs ≤ 2*n := by
    rw [Int.mul_comm,hh]; unfold centerY
    rcases Int.natAbs_eq (z.r.2+z.s.2-x.2-z.q.2) with h|h <;> omega
  have hcb : (w*b).natAbs ≤ 2*n := by
    have he : w*b = -(centerX x z) := by grind only
    rw [he,Int.natAbs_neg]; unfold centerX
    rcases Int.natAbs_eq (z.r.1+z.s.1-x.1-z.q.1) with h|h <;> omega
  have hWbound := product_height a b w (2*n) hca hcb
  have hrx : 2*(z.r.1-x.1)=(u-v)*a-w*b := by unfold centerX at hw; grind only
  have hry : 2*(z.r.2-x.2)=(u-v)*b+w*a := by unfold centerY at hh; grind only
  dsimp only [Realizes,GeneralValid]
  have cancel : u-(u-v)=v := by omega
  exact ⟨⟨hux,huy,hrx,hry,by simpa only [cancel] using hvx,by simpa only [cancel] using hvy⟩,hu,hwu,hU,by omega,hWbound⟩

private theorem exceptional_encodes {n : Nat} {a b c d : Int} (hc : c*a+d*b=1)
    (e : Special) (x : Site) (z : Shape) (hz : Exceptional n a b e x z) :
    Realizes a b x z (coords c d x z) ∧ Valid n a b e (coords c d x z) := by
  obtain ⟨hx,hq,hr,hs,bases,orth,dist,cross⟩ := hz
  obtain ⟨hrl,caps⟩ := trapezoid_encodes hc x z ⟨hx,hq,hr,hs,bases,orth,dist⟩
  refine ⟨hrl,caps.1,caps.2.1,caps.2.2.1,caps.2.2.2.1,caps.2.2.2.2,?_⟩
  have px := hrl.2.2.1
  have py := hrl.2.2.2.1
  cases e <;> simp only [Special.A,Special.B] at cross ⊢ <;> grind only

private theorem realizes_determine {a b : Int} {x : Site} {z z' : Shape} {p : Parameters}
    (hz : Realizes a b x z p) (hz' : Realizes a b x z' p) : z=z' := by
  rcases z with ⟨⟨q1,q2⟩,⟨r1,r2⟩,⟨s1,s2⟩⟩
  rcases z' with ⟨⟨q1',q2'⟩,⟨r1',r2'⟩,⟨s1',s2'⟩⟩
  simp only [Realizes, Shape.mk.injEq, Prod.mk.injEq] at *
  omega

/-- A count of actual four-site configurations, with fixed first vertex,
primitive base direction and specified special crossing. All lengths and
midpoint displacements are derived from the four grid sites. -/
theorem geometric_fixed_direction_count {n : Nat} {a b : Int} (hp : Int.gcd a b=1)
    (hpos : 0<height a b) (e : Special) (x : Site) (shapes : List Shape)
    (hd : shapes.Nodup) (hv : ∀ z ∈ shapes, Exceptional n a b e x z) :
    shapes.length ≤ 4*(n/height a b)*(4*n/(height a b*height a b)) := by
  obtain ⟨c,d,hc⟩ := coprime_bezout hp
  let f := coords c d x
  have hdata : ∀ z ∈ shapes, Realizes a b x z (f z) ∧ Valid n a b e (f z) :=
    fun z h => exceptional_encodes hc e x z (hv z h)
  have hi : (shapes.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := hd)
    intro z z' hz hz' hne heq
    apply hne
    exact realizes_determine ((heq ▸ (hdata z hz).1) : Realizes _ _ _ z (f z')) (hdata z' hz').1
  have hh := fixed_direction_count hp hpos e (shapes.map f) hi (by
    intro p hp'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp'
    exact (hdata z hz).2)
  simpa using hh


/-- Sum c(h) for R < h ≤ R+j. -/
def heightTail (c : Nat → Nat) (R : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => heightTail c R j+c (R+j+1)

private theorem telescoping_invariant (c : Nat → Nat) (R A : Nat) (hp : 0<R)
    (hstep : ∀ h ≥ R, c (h+1)*h*(h+1) ≤ A) (j : Nat) :
    R*(R+j)*heightTail c R j+A*R ≤ A*(R+j) := by
  induction j with
  | zero => simp [heightTail]
  | succ j ih =>
    let h := R+j
    let S := heightTail c R j
    change R*h*S+A*R ≤ A*h at ih
    have hs := hstep h (by dsimp [h];omega)
    have bound := Nat.add_le_add (Nat.mul_le_mul_right (h+1) ih) (Nat.mul_le_mul_right R hs)
    have target :
        (R*(h+1)*(S+c (h+1))+A*R)*h+A*R ≤ A*(h+1)*h+A*R := by
      calc
        _ = (R*h*S+A*R)*(h+1)+(c (h+1)*h*(h+1))*R := by grind only
        _ ≤ A*h*(h+1)+A*R := bound
        _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right target) (by dsimp [h];omega)

theorem tail_bound (c : Nat → Nat) (R A : Nat) (hp : 0<R)
    (hstep : ∀ h ≥ R, c (h+1)*h*(h+1) ≤ A) (j : Nat) :
    R*heightTail c R j ≤ A := by
  have hi := telescoping_invariant c R A hp hstep j
  have x : R*(R+j)*heightTail c R j ≤ A*(R+j) := by omega
  rw [Nat.mul_right_comm] at x
  exact Nat.le_of_mul_le_mul_right x (by omega)

/-- All signed base directions of height h occur in this list of the four
sides of the square [-h,h]². Before removing corners there are 8h+4 entries. -/
def boundary (h : Nat) : List (Int × Int) :=
  (List.range (2*h+1)).flatMap (fun (i : Nat) =>
    let k := (i : Int)-(h : Int)
    [((h : Int),k), (-(h : Int),k), (k,(h : Int)), (k,-(h : Int))])

private theorem boundary_len (h : Nat) : (boundary h).length = 4*(2*h+1) := by
  unfold boundary
  have allLengths (xs : List Nat) : (xs.flatMap (fun (i : Nat) =>
      let k := (i : Int)-(h : Int)
      [((h : Int),k), (-(h : Int),k), (k,(h : Int)), (k,-(h : Int))])).length = 4*xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [ih,Nat.mul_succ]
  rw [allLengths,List.length_range]

private theorem index_for_side {a : Int} {h : Nat} (ha : a.natAbs ≤ h) :
    ∃ i ∈ List.range (2*h+1), (i : Int)-(h : Int)=a := by
  rcases Int.natAbs_eq a with h1|h1 <;> refine ⟨(a+(h : Int)).toNat,List.mem_range.mpr (by omega),by omega⟩

theorem mem_boundary (a b : Int) :
    (a,b) ∈ boundary (height a b) := by
  let h := height a b
  have ha : a.natAbs ≤ h := Nat.le_max_left _ _
  have hb : b.natAbs ≤ h := Nat.le_max_right _ _
  cases Nat.le_total a.natAbs b.natAbs with
  | inl hl =>
    have eqh : h=b.natAbs := Nat.max_eq_right hl
    obtain ⟨i,hi,ei⟩ := index_for_side ha
    refine List.mem_flatMap.mpr ⟨i,hi,?_⟩
    change (a,b) ∈ [((h : Int),(i : Int)-h),(-(h : Int),(i : Int)-h),
      ((i : Int)-h,(h : Int)),((i : Int)-h,-(h : Int))]
    rw [ei,eqh]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases Int.natAbs_eq b with e|e
    · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl e)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl e)))
  | inr hl =>
    have eqh : h=a.natAbs := Nat.max_eq_left hl
    obtain ⟨i,hi,ei⟩ := index_for_side hb
    refine List.mem_flatMap.mpr ⟨i,hi,?_⟩
    change (a,b) ∈ [((h : Int),(i : Int)-h),(-(h : Int),(i : Int)-h),
      ((i : Int)-h,(h : Int)),((i : Int)-h,-(h : Int))]
    rw [ei,eqh]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases Int.natAbs_eq a with e|e
    · exact Or.inl (Prod.ext e rfl)
    · exact Or.inr (Or.inl (Prod.ext e rfl))

private theorem sum_le_uniform {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (hf : ∀ x ∈ xs, f x ≤ C) : (xs.map f).sum ≤ xs.length*C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => hf _ (List.mem_cons_of_mem _ hy))
    have hx := hf x (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

def shellEnvelope (n h : Nat) : Nat :=
  (4*(2*h+1))*4*(n*n)*(4*(n/h)*(4*n/(h*h)))

theorem shellEnvelope_bound (n h : Nat) (hh : 0<h) :
    shellEnvelope n h*h*h ≤ 768*(n*n)*(n*n) := by
  have hu : (n/h)*h≤n := Nat.div_mul_le_self n h
  have hk : (4*n/(h*h))*(h*h)≤4*n := Nat.div_mul_le_self _ _
  have hside : (4*(2*h+1))≤12*h := by omega
  let F := 4*(n*n)*(4*(n/h)*(4*n/(h*h)))*h*h
  calc
    _ = (4*(2*h+1))*F := by unfold shellEnvelope F; ac_rfl
    _ ≤ (12*h)*F := Nat.mul_le_mul_right F hside
    _ = (192*(n*n))*(((n/h)*h)*((4*n/(h*h))*(h*h))) := by dsimp [F]; grind only
    _ ≤ (192*(n*n))*(n*(4*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hk)
    _ = _ := by grind only

/-- An explicit majorant for all signed directions, four special crossings,
and all n² first vertices. The integer inequality is uniform for 1≤R and
any finite upper height cutoff R+j. -/
theorem exceptional_envelope_tail (n R j : Nat) (hR : 0<R) :
    R*heightTail (shellEnvelope n) R j ≤ 768*(n*n)*(n*n) := by
  apply tail_bound _ _ _ hR
  intro h _
  calc
    _ ≤ shellEnvelope n (h+1)*(h+1)*(h+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ _ := shellEnvelope_bound _ _ (by omega)


private def squareSites (n : Nat) : List Site :=
  (List.range n).flatMap (fun (i : Nat) =>
    (List.range n).map (fun (j : Nat) => ((i : Int),(j : Int))))

private theorem flat_length_bound {α β : Type} (xs : List α) (f : α → List β) (C : Nat)
    (hf : ∀ x ∈ xs, (f x).length ≤ C) : (xs.flatMap f).length ≤ xs.length*C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have hx := hf x (by simp)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

private theorem squareSites_bound (n : Nat) : (squareSites n).length ≤ n*n := by
  simpa [squareSites] using flat_length_bound (List.range n)
    (fun (i : Nat) => (List.range n).map (fun (j : Nat) => ((i : Int),(j : Int)))) n (by simp)

private theorem in_squareSites {n : Nat} {x : Site} (h : InSquare n x) : x ∈ squareSites n := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine List.mem_flatMap.mpr ⟨x.1.toNat,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨x.2.toNat,List.mem_range.mpr (by omega),Prod.ext (by omega) (by omega)⟩

private def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs => if x ∈ xs then unique xs else x::unique xs

private theorem mem_unique {α : Type} [DecidableEq α] (xs : List α) (z : α) :
    z ∈ unique xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp only [unique,hx,if_true,ih,List.mem_cons]; grind only
    · simp [unique,hx,ih]

private theorem nodup_unique {α : Type} [DecidableEq α] (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    by_cases hx : x ∈ xs <;> simp [unique,hx,ih,mem_unique]

private noncomputable def fiber (n h : Nat) (xs : List (Site × Shape)) (d : Int × Int)
    (e : Special) (x : Site) : List Shape := by
  classical
  exact if Int.gcd d.1 d.2=1 ∧ height d.1 d.2=h then
    unique ((xs.map Prod.snd).filter (fun z => decide (Exceptional n d.1 d.2 e x z)))
  else []

private theorem fiber_count {n h : Nat} (hh : 0<h) (xs : List (Site × Shape))
    (d : Int × Int) (e : Special) (x : Site) :
    (fiber n h xs d e x).length ≤ 4*(n/h)*(4*n/(h*h)) := by
  classical
  unfold fiber
  split
  next hd =>
    obtain ⟨hg,hh'⟩ := hd
    have hpos : 0<height d.1 d.2 := by omega
    rw [← hh']
    apply geometric_fixed_direction_count hg hpos e x _ (nodup_unique _) _
    intro z hz
    exact of_decide_eq_true (List.mem_filter.mp ((mem_unique _ _).mp hz)).2
  next => simp

private def four : List Special := [.horizontal,.vertical,.rising,.falling]

private noncomputable def shell (n h : Nat) (xs : List (Site × Shape)) : List (Site × Shape) :=
  (boundary h).flatMap (fun d => four.flatMap (fun e => (squareSites n).flatMap
    (fun x => (fiber n h xs d e x).map (fun z => (x,z)))))

private theorem shell_length {n h : Nat} (hh : 0<h) (xs : List (Site × Shape)) :
    (shell n h xs).length ≤ shellEnvelope n h := by
  let B := 4*(n/h)*(4*n/(h*h))
  have hb (d : Int × Int) (e : Special) : ((squareSites n).flatMap
      (fun x => (fiber n h xs d e x).map (fun z => (x,z)))).length ≤ (n*n)*B := by
    apply Nat.le_trans (flat_length_bound _ _ B ?_) (Nat.mul_le_mul_right B (squareSites_bound n))
    intro x _
    simpa [B] using fiber_count hh xs d e x
  have hc (d : Int × Int) : (four.flatMap (fun e => (squareSites n).flatMap
      (fun x => (fiber n h xs d e x).map (fun z => (x,z))))).length ≤ 4*((n*n)*B) :=
    flat_length_bound four _ _ (fun e _ => hb d e)
  have he := flat_length_bound (boundary h) _ _ (fun d _ => hc d)
  rw [boundary_len] at he
  exact Nat.le_trans he (by unfold shellEnvelope B; apply Nat.le_of_eq; ac_rfl)

private theorem mem_shell {n h : Nat} (xs : List (Site × Shape)) {x : Site} {z : Shape}
    (hx : (x,z) ∈ xs) {a b : Int} {e : Special} (hp : Int.gcd a b=1)
    (he : height a b=h) (hz : Exceptional n a b e x z) : (x,z) ∈ shell n h xs := by
  classical
  have he' : e ∈ four := by cases e <;> simp [four]
  have hf : z ∈ fiber n h xs (a,b) e x := by
    have hdata : Int.gcd (a,b).1 (a,b).2=1 ∧ height (a,b).1 (a,b).2=h := ⟨hp,he⟩
    unfold fiber
    rw [if_pos hdata]
    exact (mem_unique _ _).mpr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(x,z),hx,rfl⟩,decide_eq_true hz⟩)
  exact List.mem_flatMap.mpr ⟨(a,b),he ▸ mem_boundary a b,List.mem_flatMap.mpr ⟨e,he',
    List.mem_flatMap.mpr ⟨x,in_squareSites hz.1,List.mem_map.mpr ⟨z,hf,rfl⟩⟩⟩⟩

private noncomputable def shells (n R : Nat) (xs : List (Site × Shape)) : Nat → List (Site × Shape)
  | 0 => []
  | j+1 => shells n R xs j ++ shell n (R+j+1) xs

private theorem shells_len (n R j : Nat) (xs : List (Site × Shape)) :
    (shells n R xs j).length ≤ heightTail (shellEnvelope n) R j := by
  induction j with
  | zero => simp [shells,heightTail]
  | succ j ih =>
    exact List.length_append .. ▸ Nat.add_le_add ih (shell_length (n := n) (by omega) xs)

private theorem shell_in_shells (n R j h : Nat) (lo : R<h) (hi : h≤R+j)
    (xs : List (Site × Shape)) (v : Site × Shape) (hv : v ∈ shell n h xs) :
    v ∈ shells n R xs j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases last : h=R+j+1
    · exact List.mem_append_right _ (last ▸ hv)
    · exact List.mem_append_left _ (ih (by omega))

/-- Exceptional light isosceles trapezoids with a designated special crossing.
A trapezoid with an unspecified special pair can be oriented so the pair runs
from x to r. Thus every unordered trapezoid has a representative among these
ordered ones. The count includes all directed bases and all four special
directions. No probability estimates are used. -/
theorem exceptional_trapezoid_count {n R : Nat} (hR : 0<R) (xs : List (Site × Shape))
    (hd : xs.Nodup)
    (hex : ∀ v ∈ xs, ∃ a b : Int, ∃ e : Special,
      Int.gcd a b=1 ∧ R<height a b ∧ Exceptional n a b e v.1 v.2) :
    R*xs.length ≤ 768*(n*n)*(n*n) := by
  have covered : ∀ v ∈ xs, v ∈ shells n R xs n := by
    rintro ⟨x,z⟩ hm
    obtain ⟨a,b,e,hp,lo,hz⟩ := hex (x,z) hm
    obtain ⟨c,d,hc⟩ := coprime_bezout hp
    obtain ⟨hu,_,hU,_,_,_⟩ := (exceptional_encodes hc e x z hz).2
    have hn : 1 ≤ (coords c d x z).u.natAbs := Int.natAbs_pos.mpr hu
    have le : height a b ≤ n := Nat.le_trans (by simpa using Nat.mul_le_mul_right (height a b) hn) hU
    exact shell_in_shells _ _ _ _ lo (by omega) _ _ (mem_shell xs hm hp rfl hz)
  have le := Nat.le_trans (pairwise_capacity xs _ hd covered) (shells_len n R n xs)
  exact Nat.le_trans (Nat.mul_le_mul_left R le) (exceptional_envelope_tail n R n hR)

end NoFourCircle.LightTrapezoid


namespace NoFourCircle
namespace LightTrapezoid

/-- Decode any parameters. Parameters of actual integral trapezoids
have even doubled cross displacements, so integer division is exact. -/
def decode (d x : Site) (p : Parameters) : Shape :=
  let q := (x.1+p.u*d.1,x.2+p.u*d.2)
  let r := (x.1+(p.t*d.1-p.w*d.2)/2,x.2+(p.t*d.2+p.w*d.1)/2)
  ⟨q,r,(r.1+(p.u-p.t)*d.1,r.2+(p.u-p.t)*d.2)⟩

private theorem decode_real {x d : Site} {p : Parameters} {z : Shape}
    (h : Realizes d.1 d.2 x z p) : decode d x p=z := by
  rcases z with ⟨⟨qx,qy⟩,⟨rx,ry⟩,⟨sx,sy⟩⟩
  simp only [Realizes] at h
  simp only [decode,Shape.mk.injEq,Prod.mk.injEq]
  omega

private def box (n h : Nat) : List Parameters :=
  (signedInterval (n/h)).flatMap fun u=> (0::signedInterval (2*n/h)).flatMap fun t=>
    (signedInterval (2*n/h)).map fun w=>⟨u,t,w⟩

private def boxSize (n h : Nat) := (2*(n/h))*(1+2*(2*n/h))*(2*(2*n/h))

private theorem box_length (n h : Nat) : (box n h).length≤boxSize n h := by
  have a (u t : Int) : ((signedInterval (2*n/h)).map (fun w=>(⟨u,t,w⟩:Parameters))).length≤2*(2*n/h) := by
    simp [signedInterval_length]
  have b (u : Int) := flat_length_bound (0::signedInterval (2*n/h)) _ _ (fun t _=>a u t)
  have c := flat_length_bound (signedInterval (n/h)) _ _ (fun u _=>b u)
  simp only [List.length_cons,signedInterval_length] at c
  unfold box boxSize
  exact Nat.le_trans c (by apply Nat.le_of_eq; grind only)

private theorem box_member {n a b p} (nonzero : 0<height a b) (v : GeneralValid n a b p) :
    p∈box n (height a b) := by
  rcases p with ⟨u,t,w⟩
  obtain ⟨hu,hw,uu,tt,ww⟩ := v
  refine List.mem_flatMap.mpr ⟨u,mem_signedInterval hu ((Nat.le_div_iff_mul_le nonzero).mpr uu),?_⟩
  refine List.mem_flatMap.mpr ⟨t,?_,List.mem_map.mpr ⟨w,mem_signedInterval hw
    ((Nat.le_div_iff_mul_le nonzero).mpr ww),rfl⟩⟩
  by_cases z : t=0
  · exact List.mem_cons.mpr (Or.inl z)
  · exact List.mem_cons_of_mem _ (mem_signedInterval z ((Nat.le_div_iff_mul_le nonzero).mpr tt))

private def generalShell (n h : Nat) : List (Site×Shape) :=
  (boundary h).flatMap fun d=>(squareSites n).flatMap fun x=>
    (box n h).map fun t=>(x,decode d x t)

private theorem general_shell_bound (n h : Nat) (hp : 0<h) :
    (generalShell n h).length*h*h≤480*n^5 := by
  have hu := Nat.div_mul_le_self n h
  have hw := Nat.div_mul_le_self (2*n) h
  have per (d x : Site) : ((box n h).map (fun t=>(x,decode d x t))).length≤boxSize n h := by
    simpa using box_length n h
  have root (d : Site) := flat_length_bound (squareSites n) _ _ (fun x _=>per d x)
  have sum := flat_length_bound (boundary h) _ _ (fun d _=>root d)
  rw [boundary_len] at sum
  change (generalShell n h).length≤_ at sum
  have u := Nat.le_trans sum (Nat.mul_le_mul (by omega : 4*(2*h+1)≤12*h)
    (Nat.mul_le_mul_right (boxSize n h) (squareSites_bound n)))
  by_cases hn : h≤n
  · have m : (1+2*(2*n/h))*h≤5*n := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]; omega
    have k : (2*(n/h))*h≤2*n := by rw [Nat.mul_assoc]; omega
    have t : (2*(2*n/h))*h≤4*n := by rw [Nat.mul_assoc]; omega
    have top := Nat.mul_le_mul (Nat.mul_le_mul k m) t
    calc
      _ ≤ (12*h*((n*n)*boxSize n h))*h*h := Nat.mul_le_mul_right h (Nat.mul_le_mul_right h u)
      _ = (12*n*n)*(((2*(n/h))*h)*((1+2*(2*n/h))*h)*((2*(2*n/h))*h)) := by
        unfold boxSize; ac_rfl
      _ ≤ (12*n*n)*((2*n)*(5*n)*(4*n)) := Nat.mul_le_mul_left _ top
      _ = _ := by grind only
  · have z : n/h=0 := Nat.div_eq_of_lt (by omega)
    simp [boxSize,z] at u
    simp [u]

private def allShells (n R : Nat) : Nat→List (Site×Shape)
  | 0 => []
  | j+1 => allShells n R j++generalShell n (R+j+1)

private theorem all_len (n R j : Nat) :
    (allShells n R j).length=heightTail (fun h=>(generalShell n h).length) R j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [allShells,heightTail,ih]

private theorem enters_shells {n R h : Nat} (lo : R<h) (j : Nat) (hi : h≤R+j)
    {z : Site×Shape} (hz : z∈generalShell n h) : z∈allShells n R j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : h=R+j+1
    · exact List.mem_append_right _ (e ▸ hz)
    · exact List.mem_append_left _ (ih (by omega))

/-- All isosceles trapezoids with a light base direction, including
rectangles. Positions are genuine integer grid coordinates. -/
theorem all_light_trapezoids {n R : Nat} (hR : 0<R) (xs : List (Site×Shape)) (nd : xs.Nodup)
    (light : ∀ z∈xs, ∃ a b : Int, Int.gcd a b=1 ∧ R<height a b ∧ Trapezoid n a b z.1 z.2) :
    R*xs.length≤480*n^5 := by
  have cover : ∀ z∈xs,z∈allShells n R n := by
    rintro ⟨x,z⟩ hz
    obtain ⟨a,b,hp,lo,shape⟩ := light (x,z) hz
    obtain ⟨c,d,bez⟩ := coprime_bezout hp
    obtain ⟨real,valid⟩ := trapezoid_encodes bez x z shape
    have nz := valid.1
    have ub := valid.2.2.1
    have qu := Nat.mul_le_mul_right (height a b) (Int.natAbs_pos.mpr nz : 1≤_)
    have small : height a b≤n := by rw [Nat.one_mul] at qu; omega
    apply enters_shells lo n (by omega)
    refine List.mem_flatMap.mpr ⟨(a,b),mem_boundary a b,List.mem_flatMap.mpr
      ⟨x,in_squareSites shape.1,List.mem_map.mpr ⟨_,box_member (by omega) valid,?_⟩⟩⟩
    exact congrArg (fun t=>(x,t)) (decode_real (d:=(a,b)) real)
  have le := Nat.mul_le_mul_left R (pairwise_capacity xs _ nd cover)
  rw [all_len] at le
  apply Nat.le_trans le (tail_bound _ _ _ hR (fun h _=>?_) n)
  exact Nat.le_trans (Nat.mul_le_mul_right (h+1) (Nat.mul_le_mul_left _ (by omega : h≤h+1)))
    (general_shell_bound n (h+1) (by omega))
end LightTrapezoid

end NoFourCircle



namespace NoFourCircle.ProbeGraph

abbrev Site := Int × Int
/-- Test sites are doubled geometric coordinates. This includes every grid
chord's midpoint, even when the original bisector contains no grid site. -/
abbrev Axis := Site → Prop

def axisOf (p q : Site) : Axis := fun z =>
  (q.1-p.1)*(z.1-p.1-q.1)+(q.2-p.2)*(z.2-p.2-q.2)=0

def doubledMid (p q : Site) : Site := (p.1+q.1,p.2+q.2)

theorem midpoint_on_axis (p q : Site) : axisOf p q (doubledMid p q) := by
  simp only [axisOf,doubledMid]; grind only

theorem axis_symmetric (p q : Site) : axisOf p q = axisOf q p := by
  funext z; apply propext; simp only [axisOf]; constructor <;> intro h <;> grind only

private theorem squared_nonneg (x : Int) : 0≤x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- An endpoint and its geometric bisector determine the opposite endpoint. -/
theorem opposite_unique {p q r : Site} (h : axisOf p q=axisOf p r) : q=r := by
  have x : axisOf p q (doubledMid p r) := h ▸ midpoint_on_axis p r
  have y : axisOf p r (doubledMid p q) := h ▸ midpoint_on_axis p q
  simp only [axisOf,doubledMid] at x y
  have square : (q.1-r.1)*(q.1-r.1)+(q.2-r.2)*(q.2-r.2)=0 := by grind only
  have h1 := squared_nonneg (q.1-r.1)
  have h2 := squared_nonneg (q.2-r.2)
  have ex : (q.1-r.1)*(q.1-r.1)=0 := by omega
  have ey : (q.2-r.2)*(q.2-r.2)=0 := by omega
  have zx := Int.mul_eq_zero.mp ex
  have zy := Int.mul_eq_zero.mp ey
  exact Prod.ext (by omega) (by omega)

structure Probe (V : Type) where
  first : V
  second : V
  axis : Axis

/-- Reachability in the undirected query graph. A path need not be simple. -/
inductive Path {V : Type} (edges : List (Probe V)) : V → V → Prop
  | refl (v) : Path edges v v
  | forward {a u v} (p : Path edges a u) (e : Probe V) (he : e ∈ edges)
      (h₁ : e.first=u) (h₂ : e.second=v) : Path edges a v
  | backward {a u v} (p : Path edges a u) (e : Probe V) (he : e ∈ edges)
      (h₁ : e.second=u) (h₂ : e.first=v) : Path edges a v

def Realizes {V : Type} (edges : List (Probe V)) (f : V → Site) : Prop :=
  ∀ e ∈ edges, f e.first ≠ f e.second ∧ axisOf (f e.first) (f e.second)=e.axis

theorem path_determines {V : Type} {edges : List (Probe V)} {f g : V → Site}
    (hf : Realizes edges f) (hg : Realizes edges g)
    {a v : V} (p : Path edges a v) (ha : f a=g a) : f v=g v := by
  induction p with
  | refl => exact ha
  | forward p e he h₁ h₂ ih =>
    subst_vars
    have h := (hf e he).2.trans (hg e he).2.symm
    rw [ih] at h
    exact opposite_unique h
  | backward p e he h₁ h₂ ih =>
    subst_vars
    have h := (hf e he).2.trans (hg e he).2.symm
    rw [axis_symmetric (f e.first),axis_symmetric (g e.first),ih] at h
    exact opposite_unique h

theorem connected_determines {V : Type} {edges : List (Probe V)} (root : V)
    (connected : ∀ v, Path edges root v) {f g : V → Site}
    (hf : Realizes edges f) (hg : Realizes edges g) (he : f root=g root) : f=g := by
  funext v
  exact path_determines hf hg (connected v) he

/-- Distinct axes cannot probe the same unordered pair. -/
theorem distinct_queries_new_site {p q r s : Site} (hrs : r≠s)
    (hne : axisOf p q≠axisOf r s) : (r≠p ∧ r≠q) ∨ (s≠p ∧ s≠q) := by
  have swap := axis_symmetric p q
  by_cases h1 : r=p <;> by_cases h2 : r=q <;> by_cases h3 : s=p <;> by_cases h4 : s=q <;>
    grind only

/-- A component with two distinct query labels has at least three vertices
whenever it has a realization. No connectedness is needed for this step. -/
theorem three_vertices_of_two_queries {m : Nat} {edges : List (Probe (Fin m))}
    {e d : Probe (Fin m)} (he : e ∈ edges) (hd : d ∈ edges) (hneq : e.axis≠d.axis)
    {f : Fin m → Site} (hf : Realizes edges f) : 3≤m := by
  obtain ⟨ep,ea⟩ := hf e he
  obtain ⟨dp,da⟩ := hf d hd
  have h1 : e.first.val≠e.second.val := fun h => ep (congrArg f (Fin.ext h))
  have re := distinct_queries_new_site dp (by rw [ea,da];exact hneq)
  have triple {a b c : Fin m} (ab : a.val≠b.val) (ac : f c≠f a) (bc : f c≠f b) : 3≤m := by
    have x : c.val ≠ a.val := fun h => ac (congrArg f (Fin.ext h))
    have y : c.val ≠ b.val := fun h => bc (congrArg f (Fin.ext h))
    have := a.isLt; have := b.isLt; have := c.isLt
    omega
  rcases re with h|h <;> exact triple h1 h.1 h.2

private theorem length_subset {α : Type} [DecidableEq α] (xs ys : List α)
    (hn : xs.Nodup) (hs : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    have hm := hs a (by simp)
    have h := ih (ys.erase a) ht (by
      intro b hb
      have hba : b ≠ a := by intro e; exact hx (e ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (hs _ (List.mem_cons_of_mem _ hb)))
    have he := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    simp only [List.length_cons]; omega

theorem connected_count {V : Type} {edges : List (Probe V)} (root : V)
    (connected : ∀ v, Path edges root v) (configs : List (V → Site)) (hn : configs.Nodup)
    (real : ∀ f ∈ configs, Realizes edges f) (choices : List Site)
    (anchor : ∀ f ∈ configs, f root ∈ choices) : configs.length≤choices.length := by
  have hd : (configs.map (fun f => f root)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := hn)
    intro f g hf hg hneq he
    exact hneq (connected_determines root connected (real _ hf) (real _ hg) he)
  have h := length_subset _ choices hd (by
    intro p hp; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp; exact anchor _ hf)
  simpa using h

def inSquare (n : Nat) (p : Site) : Prop :=
  0≤p.1 ∧ p.1<(n : Int) ∧ 0≤p.2 ∧ p.2<(n : Int)

private def grid (n : Nat) : List Site :=
  (List.range n).flatMap (fun (i : Nat) => (List.range n).map (fun (j : Nat) => ((i : Int),(j : Int))))

private theorem grid_length (n : Nat) : (grid n).length=n*n := by
  have aux (xs : List Nat) : (xs.flatMap (fun (i : Nat) =>
      (List.range n).map (fun (j : Nat) => ((i : Int),(j : Int))))).length=xs.length*n := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simpa [grid] using aux (List.range n)

private theorem mem_grid {n : Nat} {p : Site} (h : inSquare n p) : p ∈ grid n := by
  obtain ⟨_,_,_,_⟩ := h
  refine List.mem_flatMap.mpr ⟨p.1.toNat,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨p.2.toNat,List.mem_range.mpr (by omega),Prod.ext (by omega) (by omega)⟩

theorem new_component_count {V : Type} {edges : List (Probe V)} (root : V)
    (connected : ∀ v, Path edges root v) (configs : List (V → Site)) (hn : configs.Nodup)
    (real : ∀ f ∈ configs, Realizes edges f) (n : Nat)
    (inside : ∀ f ∈ configs, inSquare n (f root)) : configs.length ≤ n*n := by
  simpa only [grid_length] using
    connected_count root connected configs hn real (grid n) (fun f h => mem_grid (inside f h))

theorem pinned_component_count {V : Type} {edges : List (Probe V)} (root : V)
    (connected : ∀ v, Path edges root v) (configs : List (V → Site)) (hn : configs.Nodup)
    (real : ∀ f ∈ configs, Realizes edges f) (anchor : Site)
    (fixed : ∀ f ∈ configs, f root=anchor) : configs.length≤1 := by
  exact connected_count root connected configs hn real [anchor] (fun f h => by simp [fixed f h])


private theorem scaled_mass_sum {α : Type} (xs : List α) (w : α → Rat) (P K : Rat)
    (hw : ∀ x ∈ xs, w x*P ≤ K) : (xs.map w).sum*P ≤ (xs.length : Rat)*K := by
  induction xs with
  | nil => simp [Rat.zero_mul]; exact Rat.le_refl
  | cons a xs ih =>
    have hx := hw a (by simp)
    have ht := ih (fun x h => hw x (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,Rat.add_mul,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    grind only

private theorem mass_saving {α : Type} (xs : List α) (w : α → Rat) (n a : Nat)
    (hn : 0<n) (K : Rat) (hK : 0≤K) (count : n*xs.length ≤ n^a)
    (hw : ∀ x ∈ xs, w x*(n : Rat)^a ≤ K) : (n : Rat)*(xs.map w).sum ≤ K := by
  have hs := scaled_mass_sum xs w ((n : Rat)^a) K hw
  have cast := Rat.natCast_le_natCast.mpr count
  rw [Rat.natCast_mul,Rat.natCast_pow] at cast
  have hp : (0 : Rat) < (n : Rat) := Rat.natCast_pos.mpr hn
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos hp (n := a))
  calc
    _ = (n : Rat)*((xs.map w).sum*(n : Rat)^a) := by rw [Rat.mul_assoc]
    _ ≤ (n : Rat)*((xs.length : Rat)*K) := Rat.mul_le_mul_of_nonneg_left hs (Rat.le_of_lt hp)
    _ = ((n : Rat)*(xs.length : Rat))*K := by rw [Rat.mul_assoc]
    _ ≤ (n : Rat)^a*K := Rat.mul_le_mul_of_nonneg_right cast hK
    _ = _ := Rat.mul_comm _ _

/-- New components with at least two query edges. Each realization has m
distinct new sites in the identification-pattern expansion. Given a bound
K/n^m for its mass, the entire component costs at most K/n. -/
theorem new_component_saving {n m : Nat} (hn : 0<n) {edges : List (Probe (Fin m))}
    (root : Fin m) (connected : ∀ v, Path edges root v)
    (configs : List (Fin m → Site)) (nodup : configs.Nodup)
    (real : ∀ f ∈ configs, Realizes edges f) (inside : ∀ f ∈ configs, inSquare n (f root))
    {e d : Probe (Fin m)} (he : e ∈ edges) (hd : d ∈ edges) (different : e.axis≠d.axis)
    (weight : (Fin m → Site) → Rat) (K : Rat) (hK : 0≤K)
    (spread : ∀ f ∈ configs, weight f*(n : Rat)^m ≤ K) :
    (n : Rat)*(configs.map weight).sum ≤ K := by
  have le := new_component_count root connected configs nodup real n inside
  apply mass_saving configs weight n m hn K hK _ spread
  cases configs with
  | nil => simp
  | cons f fs =>
    have hm := three_vertices_of_two_queries he hd different (real f (by simp))
    calc n*(f::fs).length ≤ n*(n*n) := Nat.mul_le_mul_left n le
         _ = n^3 := by simp [Nat.pow_succ,Nat.mul_assoc]
         _ ≤ n^m := Nat.pow_le_pow_right hn hm

/-- Once a component has touched a fixed site it has at most one realization.
Here a counts only newly charged sites. A single new site yields the same
K/n saving as an entirely new component with three vertices. -/
theorem pinned_component_saving {V : Type} {edges : List (Probe V)} (root : V)
    (connected : ∀ v, Path edges root v) (configs : List (V → Site)) (nd : configs.Nodup)
    (real : ∀ f ∈ configs, Realizes edges f) (anchor : Site)
    (fixed : ∀ f ∈ configs, f root=anchor) {n a : Nat} (hn : 0<n) (ha : 1≤a)
    (weight : (V → Site) → Rat) (K : Rat) (hK : 0≤K)
    (spread : ∀ f ∈ configs, weight f*(n : Rat)^a ≤ K) :
    (n : Rat)*(configs.map weight).sum ≤ K := by
  have le := pinned_component_count root connected configs nd real anchor fixed
  apply mass_saving configs weight n a hn K hK _ spread
  calc n*configs.length ≤ n*1 := Nat.mul_le_mul_left n le
       _ = n^1 := by simp
       _ ≤ n^a := Nat.pow_le_pow_right hn ha

end NoFourCircle.ProbeGraph


namespace NoFourCircle

namespace OrdinaryAxis

def normSq (a b : Int) := a*a+b*b

def index (a b : Int) : Nat :=
  let N := normSq a b
  (if N%2=0 then N/2 else N).toNat

/-- Given the doubled midpoint intercept c, integrality of a lattice
reflection implies the indicated congruence. k is the signed chord step. -/
def candidate (a b c : Int) (x y : Nat) : Prop :=
  normSq a b ∣ c-2*a*(x:Int)-2*b*(y:Int)

instance (a b c : Int) (x y : Nat) : Decidable (candidate a b c x y) := by
  unfold candidate; infer_instance

theorem reflection_candidate {a b c k : Int} {x y : Nat} {u v : Int}
    (hx : u=(x:Int)+k*a) (hy : v=(y:Int)+k*b)
    (axis : a*((x:Int)+u)+b*((y:Int)+v)=c) : candidate a b c x y := by
  exact ⟨k, by unfold normSq; grind only⟩

private theorem norm_nonneg (a b : Int) : 0 ≤ normSq a b := by
  unfold normSq
  rw [←Int.natAbs_mul_self (a := a), ←Int.natAbs_mul_self (a := b)]
  omega

private theorem x_bezout {a b : Int} (primitive : Int.gcd a b=1) :
    ∃ c d : Int, c*a+d*normSq a b=1 := by
  obtain ⟨x,y,h⟩ := LightTrapezoid.coprime_bezout primitive
  refine ⟨x*x*a+2*x*y*b-y*y*a,y*y,?_⟩
  unfold normSq
  have hh := congrArg (fun z : Int => z*z) h
  grind only

/-- Any two admissible horizontal coordinates on the same row belong
to the same residue class modulo ν = ||d||² / gcd(2,||d||²). -/
theorem same_row_congruence {a b c : Int} {x u y : Nat} (primitive : Int.gcd a b=1)
    (hx : candidate a b c x y) (hu : candidate a b c u y) :
    (index a b : Int) ∣ (u:Int)-(x:Int) := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨k,hk⟩ := hu
  obtain ⟨s,t,hst⟩ := x_bezout primitive
  let N := normSq a b
  let dx : Int := (u:Int)-(x:Int)
  have q : 2*a*dx=N*(j-k) := by dsimp [dx,N]; grind only
  let m := s*(j-k)+2*t*dx
  have e : 2*dx=N*m := by
    have s1 := congrArg (fun v : Int => s*v) q
    have s2 := congrArg (fun v : Int => (2*dx)*v) hst
    change s*a+t*N=1 at hst
    dsimp [m]
    grind only
  have hN : 0≤N := norm_nonneg a b
  change ((if N%2=0 then N/2 else N).toNat : Int) ∣ dx
  by_cases he : N%2=0
  · have h2 : N=2*(N/2) := by omega
    simp only [he,if_true,Int.toNat_of_nonneg (by omega : 0≤N/2)]
    refine ⟨m,?_⟩
    have q2 := congrArg (fun v : Int => v*m) h2
    grind only
  · have h2 : N=2*(N/2)+1 := by omega
    simp only [he,if_false,Int.toNat_of_nonneg hN]
    refine ⟨dx-(N/2)*m,?_⟩
    have q2 := congrArg (fun v : Int => dx*v) h2
    have q3 := congrArg (fun v : Int => (N/2)*v) e
    grind only

private theorem gap_count (xs : List Nat) (d lo len : Nat)
    (ord : xs.Pairwise (fun a b => a+d ≤ b))
    (hb : ∀ x ∈ xs, lo≤x ∧ x<lo+len) : d*xs.length ≤ len+d := by
  induction xs generalizing lo len with
  | nil => simp
  | cons a xs ih =>
    have ha := hb a (by simp)
    cases xs with
    | nil => simp
    | cons b bs =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp ord
      have hh := first b (by simp)
      have hbl := hb b (by simp)
      have sub : ∀ x ∈ b::bs, a+d ≤ x ∧ x < a+d+(lo+len-(a+d)) := by
        intro x hx
        have hx' := hb x (List.mem_cons_of_mem _ hx)
        exact ⟨first x hx,by omega⟩
      have hc := ih (a+d) (lo+len-(a+d)) tail sub
      change d*((b::bs).length+1) ≤ _
      rw [Nat.mul_succ]; omega

def rowSites (a b c : Int) (n y : Nat) : List Nat :=
  (List.range n).filter (fun x => decide (candidate a b c x y))

theorem row_index_bound (a b c : Int) (hp : Int.gcd a b=1) (n y : Nat) :
    index a b * (rowSites a b c n y).length ≤ n+index a b := by
  let xs := rowSites a b c n y
  have hsub : xs.Sublist (List.range n) := List.filter_sublist
  have hord := List.pairwise_lt_range.sublist hsub
  have cand {x : Nat} (hx : x∈xs) : candidate a b c x y :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  apply gap_count xs (index a b) 0 n _ (fun a ha => ⟨by omega, by simpa using List.mem_range.mp (hsub.subset ha)⟩)
  apply List.Pairwise.imp_of_mem (p := hord)
  intro x u hx hu hlt
  obtain ⟨m,hm⟩ := same_row_congruence hp (cand hx) (cand hu)
  have d0 : 0 ≤ (index a b : Int) := by omega
  have md : 0 < (index a b : Int)*m := by omega
  have hm1 : 1 ≤ m := by
    by_cases hup : m≤0
    · have h := Int.mul_nonpos_of_nonneg_of_nonpos d0 hup
      omega
    · omega
  have hh := Int.mul_le_mul_of_nonneg_left hm1 d0
  omega

/-- Number of sites surviving the necessary reflection congruence on the
n×m rectangle. A genuine reflected partner can only reduce this count. -/
def countRows (a b c : Int) (n : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => countRows a b c n m+(rowSites a b c n m).length

theorem rectangle_index_bound (a b c : Int) (hp : Int.gcd a b=1) (n m : Nat) :
    index a b*countRows a b c n m ≤ m*(n+index a b) := by
  induction m with
  | zero => simp [countRows]
  | succ m ih =>
    rw [countRows,Nat.mul_add,Nat.succ_mul]
    exact Nat.add_le_add ih (row_index_bound a b c hp n m)

private theorem norm_abs (a b : Int) :
    normSq a b = ((a.natAbs*a.natAbs+b.natAbs*b.natAbs : Nat) : Int) := by
  unfold normSq
  simp only [Int.natCast_add,Int.natAbs_mul_self]

theorem index_height (a b : Int) :
    (LightTrapezoid.height a b)^2 ≤ 2*index a b := by
  have normpos := norm_nonneg a b
  have ab : (LightTrapezoid.height a b)^2 ≤ a.natAbs*a.natAbs+b.natAbs*b.natAbs := by
    unfold LightTrapezoid.height
    cases Nat.le_total a.natAbs b.natAbs with
    | inl h => rw [Nat.max_eq_right h,Nat.pow_two]; omega
    | inr h => rw [Nat.max_eq_left h,Nat.pow_two]; omega
  have nrm := norm_abs a b
  by_cases he : normSq a b % 2=0 <;> simp only [index,he,if_true,if_false] <;> omega

theorem index_at_least_five (a b : Int) (hp : Int.gcd a b=1)
    (ordinary : 2≤LightTrapezoid.height a b) : 5≤index a b := by
  have h := index_height a b
  by_cases hh : 3≤LightTrapezoid.height a b
  · have hs := Nat.pow_le_pow_left hh 2
    omega
  · have ha : a.natAbs≤2 := by unfold LightTrapezoid.height at hh; omega
    have hb : b.natAbs≤2 := by unfold LightTrapezoid.height at hh; omega
    have va : a.natAbs=0 ∨ a.natAbs=1 ∨ a.natAbs=2 := by omega
    have vb : b.natAbs=0 ∨ b.natAbs=1 ∨ b.natAbs=2 := by omega
    have he : normSq a b=5 := by
      rw [norm_abs]
      change a.natAbs.gcd b.natAbs=1 at hp
      unfold LightTrapezoid.height at ordinary
      rcases va with ha|ha|ha <;> rcases vb with hb|hb|hb <;>
        simp only [ha,hb] at hp ordinary ⊢ <;> first | decide | exact absurd hp (by decide) | exact absurd ordinary (by decide)
    simp only [index,he]
    decide

end OrdinaryAxis

end NoFourCircle


namespace NoFourCircle
namespace LineRecords
open FractionalClipping

inductive Record (α : Type) where
  | empty
  | first (u : α)
  | second (v : α)
  | both (u v : α)

/-- Counting average on the N allowed ranks of one nonempty line. -/
def average {α : Type} (sites : List α) (f : α → Rat) : Rat :=
  total sites f / (sites.length : Rat)

private theorem average_const {α : Type} (xs : List α) (h : xs ≠ []) (v : Rat) :
    average xs (fun _ => v)=v := by
  have e : total xs (fun _ => v)=(xs.length : Rat)*v := by
    clear h
    induction xs with
    | nil => simp [total,Rat.zero_mul]
    | cons x xs ih =>
      simp only [total,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at *
      grind only
  have L : (xs.length : Rat) ≠ 0 := by
    have hl : 0<xs.length := List.length_pos_iff.mpr h
    have := Rat.natCast_lt_natCast.mpr hl
    grind only
  unfold average
  rw [e,Rat.mul_comm (xs.length : Rat) v]
  exact Rat.mul_div_cancel L

private theorem avg_add {α : Type} (xs : List α) (f g : α → Rat) :
    average xs (fun v => f v+g v)=average xs f+average xs g := by
  unfold average
  rw [total_add]
  simp only [Rat.div_def,Rat.add_mul]

private theorem avg_scale {α : Type} (xs : List α) (c : Rat) (f : α → Rat) :
    average xs (fun a => c*f a)=c*average xs f := by
  unfold average
  rw [total_factor]
  simp only [Rat.div_def,Rat.mul_assoc]

private theorem avg_eq {α : Type} (xs : List α) (f g : α → Rat) (h : ∀ a ∈ xs, f a=g a) :
    average xs f=average xs g := by unfold average total; rw [List.map_congr_left h]

private theorem swap {α : Type} (xs : List α) (f : α → α → Rat) :
    average xs (fun a => average xs (f a))=average xs (fun b => average xs (fun a => f a b)) := by
  unfold average
  simp only [Rat.div_def]
  have e := transpose xs xs f
  simp only [Rat.mul_comm _ (xs.length : Rat)⁻¹,total_factor]
  rw [e]

/-- p=αλ and q=βλ are occupancy probabilities on this line. A two-mark
record is weighted by exactly one copy of K, including the diagonal. -/
def expectation {α : Type} (xs : List α) (p q : Rat) (K : α → α → Rat)
    (f : Record α → Rat) : Rat :=
  (1-p)*(1-q)*f .empty +
  p*(1-q)*average xs (fun u => f (.first u)) +
  q*(1-p)*average xs (fun v => f (.second v)) +
  p*q*average xs (fun u => average xs (fun v => K u v*f (.both u v)))

theorem unit_mass {α : Type} (xs : List α) (nonempty : xs ≠ []) (p q : Rat) (K : α → α → Rat)
    (rows : ∀ u ∈ xs, average xs (K u)=1) :
    expectation xs p q K (fun _ => 1)=1 := by
  unfold expectation
  simp only [Rat.mul_one]
  have e := avg_eq xs (fun u => average xs (K u)) (fun _ => 1) rows
  rw [e,average_const xs nonempty]
  grind only

def response {α : Type} (k : α → Rat) : Record α → Rat
  | .empty => 1
  | .first u | .second u => k u
  | .both u v => (k u+k v)/2

/-- Averaging the shared two-mark record gives unit expected response
at the root. The proof uses the row and column sums separately. -/
theorem response_mean {α : Type} (xs : List α) (p q : Rat) (K : α → α → Rat)
    (k : α → Rat) (hk : average xs k=1)
    (row : ∀ u ∈ xs, average xs (K u)=1)
    (col : ∀ v ∈ xs, average xs (fun u => K u v)=1) :
    expectation xs p q K (response k)=1 := by
  have hfirst (u : α) : average xs (fun v => K u v*((k u+k v)/2)) =
       (1/2)*(k u*average xs (K u) + average xs (fun v => K u v*k v)) := by
    rw [←avg_scale,←avg_add,←avg_scale]
    apply avg_eq
    intro v _
    grind only
  have e1 : average xs (fun u => k u*average xs (K u))=1 := by
    rw [←hk]
    apply avg_eq
    intro u hu
    rw [row u hu,Rat.mul_one]
  have e2 : average xs (fun u => average xs (fun v => K u v*k v))=1 := by
    rw [swap xs (fun u v => K u v*k v),←hk]
    apply avg_eq
    intro v hv
    simp only [Rat.mul_comm _ (k v),avg_scale,col v hv,Rat.mul_one]
  unfold expectation
  simp only [response,hk,hfirst,avg_scale,avg_add,e1,e2]
  grind only

/-- Label-specific conditional law of the second mark after forcing u.
The term J below is the actual average of the product of the two kernels. -/
def forced {α : Type} (xs : List α) (prob : Rat) (K : α → α → Rat) (k : α → Rat) (u : α) :=
  (1-prob)*k u+prob*average xs (fun v => K u v*((k u+k v)/2))

theorem forced_partner {α : Type} (xs : List α) (a b lam : Rat) (K : α → α → Rat)
    (k : α → Rat) (u : α) (row : average xs (K u)=1) :
    a*forced xs (b*lam) K k u + b*forced xs (a*lam) K k u =
    (a+b-a*b*lam)*k u + a*b*lam*average xs (fun v => K u v*k v) := by
  have e : average xs (fun v => K u v*((k u+k v)/2)) =
    (1/2)*(k u*average xs (K u)+average xs (fun v => K u v*k v)) := by
    rw [←avg_scale,←avg_add,←avg_scale]
    apply avg_eq
    intro v _
    grind only
  unfold forced
  rw [e,row]
  grind only

end LineRecords

end NoFourCircle


namespace NoFourCircle

namespace LightTrapezoid

def asGridPoint (p : Site) : GridPoint := ⟨p.1,p.2⟩

def cornerSet (ob : Site × Shape) : List GridPoint :=
  [asGridPoint ob.1,asGridPoint ob.2.q,asGridPoint ob.2.r,asGridPoint ob.2.s]

/-- Existence of a choice of bases and a special crossing for this unordered
set. Subsequence enumeration below stores the four points in grid order. -/
def IsExceptionalSet (n R : Nat) (X : List GridPoint) : Prop :=
  ∃ ob : Site × Shape,
    (∀ p, p ∈ X ↔ p ∈ cornerSet ob) ∧
    ∃ a b : Int, ∃ e : Special, Int.gcd a b=1 ∧ R<height a b ∧ Exceptional n a b e ob.1 ob.2

private theorem canonical_subset {X B : List GridPoint} (hB : B.Nodup) (hX : X.Sublist B) :
    X = B.filter (fun p => decide (p ∈ X)) := by
  let keep := fun p => decide (p ∈ X)
  have hf : X.filter keep = X := List.filter_eq_self.mpr (by simp [keep])
  have hs := hX.filter keep
  rw [hf] at hs
  apply hs.eq_of_length_le
  apply row_capacity (B.filter keep) X (hB.sublist List.filter_sublist)
  intro p hp
  exact of_decide_eq_true (List.mem_filter.mp hp).2

private theorem canonical_eq {X Y B : List GridPoint} (hB : B.Nodup)
    (hX : X.Sublist B) (hY : Y.Sublist B) (same : ∀ p, p ∈ X ↔ p ∈ Y) : X=Y := by
  calc
    X = B.filter (fun p => decide (p ∈ X)) := canonical_subset hB hX
    _ = B.filter (fun p => decide (p ∈ Y)) := by
      congr 1
      funext p
      simp only [same p]
    _ = Y := (canonical_subset hB hY).symm

/-- Lemma 6.4 for arbitrary distinct unordered four-site sets, independently
of which admissible designation of the bases and the crossing is chosen. -/
theorem exceptional_unordered {n R : Nat} (hR : 0<R) (sets : List (List GridPoint))
    (distinct : sets.Nodup) (inGrid : ∀ X ∈ sets, X.Sublist (squarePoints n))
    (exc : ∀ X ∈ sets, IsExceptionalSet n R X) :
    R*sets.length ≤ 768*(n*n)*(n*n) := by
  classical
  let rep (X : List GridPoint) := if h : X ∈ sets then Classical.choose (exc X h)
    else ((0,0),⟨(0,0),(0,0),(0,0)⟩)
  have spec X (h : X ∈ sets) :
      (∀ p, p ∈ X ↔ p ∈ cornerSet (rep X)) ∧
      ∃ a b : Int, ∃ e : Special, Int.gcd a b=1 ∧ R<height a b ∧
          Exceptional n a b e (rep X).1 (rep X).2 := by
    simpa only [rep,dif_pos h] using Classical.choose_spec (exc X h)
  have hn : (sets.map rep).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := distinct)
    intro X Y hx hy hne hrep
    apply hne
    apply canonical_eq (gridRows_nodup n 0 n) (inGrid X hx) (inGrid Y hy)
    intro p
    exact ((spec X hx).1 p).trans (hrep ▸ ((spec Y hy).1 p).symm)
  have h := exceptional_trapezoid_count hR (sets.map rep) hn (by
    intro ob hob
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hob
    exact (spec X hX).2)
  simpa only [List.length_map] using h

end LightTrapezoid

end NoFourCircle



namespace NoFourCircle.CollinearShell

private theorem twice_interior (t : Nat) (ht : 1≤t) :
    2*(((t-1)*(t-2)/2 : Nat) : Int)=((t : Int)-1)*((t : Int)-2) := by
  cases t with
  | zero => omega
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      have parity : ((k+1)*k)%2=0 := by
        rw [Nat.mul_mod]
        have hm := Nat.mod_lt k (by decide : 0<2)
        rcases (show k%2=0 ∨ k%2=1 by omega) with h|h
        · simp [h]
        · have h' : (k+1)%2=0 := by omega
          simp [h']
      have hd := Nat.div_add_mod ((k+1)*k) 2
      rw [parity,Nat.add_zero] at hd
      have cast := congrArg Int.ofNat hd
      change ((2*((k+1)*k/2) : Nat) : Int) = (((k+1)*k : Nat) : Int) at cast
      simp only [Int.natCast_mul,Int.natCast_add] at cast
      change 2*(((k+1)*k/2 : Nat) : Int) = ((↑(k+2) : Int)-1)*((↑(k+2) : Int)-2)
      simp only [Int.natCast_add]
      grind only

/-- Sixty times the discrete primitive of
(t−1)(t−2)(n−ht)(2n−ht), at the integer upper endpoint m. -/
def primitive60 (n h m : Int) : Int :=
  2*h^2*m*(m+1)*(2*m+1)*(3*m^2+3*m-1) +
  15*(-3*n*h-3*h^2)*m^2*(m+1)^2 +
  10*(2*n^2+9*n*h+2*h^2)*m*(m+1)*(2*m+1) +
  30*(-6*n^2-6*n*h)*m*(m+1) + 240*n^2*m

private theorem primitive_step (n h m : Int) :
    primitive60 n h (m+1) = primitive60 n h m +
    60*m*(m-1)*(n-h*(m+1))*(2*n-h*(m+1)) := by
  unfold primitive60
  grind only

private theorem sum_append_int (xs ys : List Int) : (xs++ys).sum=xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.add_assoc]

private theorem span_sum (n h m : Nat) :
    120*((List.range' 1 m).map (fun t =>
      intervalWeight n h t*(2*(n : Int)-(h : Int)*(t : Int)))).sum =
    primitive60 n h m := by
  induction m with
  | zero => simp [primitive60]
  | succ m ih =>
    rw [List.range'_1_concat,List.map_append,sum_append_int]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    rw [Int.mul_add,ih,Int.natCast_succ,primitive_step]
    have h := twice_interior (1+m) (by omega)
    unfold intervalWeight
    simp only [Int.natCast_add] at h ⊢
    grind only

/-- Exact Faulhaber evaluation of the shell sum in the v3 source. -/
theorem exact_shell_polynomial {n h : Nat} (hh : 2≤h) :
    60*byDirection n h = ((reduced h).length : Int)*primitive60 n h (n/h : Nat) := by
  rw [exact_shell hh,←span_sum n h (n/h)]
  grind only

/-- Nonnegative coefficients for the two remainder polynomials. Put
m=j+1, h=r+s and n=mh+r. A homogeneous quintic in the nonnegative
variables r,s with coefficients in Nat[j] certifies a one-sided error. -/
private def form5 (r s c₀ c₁ c₂ c₃ c₄ c₅ : Nat) : Nat :=
  c₀*s^5+c₁*r*s^4+c₂*r^2*s^3+c₃*r^3*s^2+c₄*r^4*s+c₅*r^5

private def gapCertificate (j r s : Nat) : Nat :=
  form5 r s
    ((((45*j+85)*j+60)*j+27)*j+7)
    ((((225*j+575)*j+545)*j+265)*j+70)
    ((((450*j+1480)*j+1790)*j+1040)*j+280)
    ((((450*j+1840)*j+2770)*j+1940)*j+560)
    ((((225*j+1115)*j+2050)*j+1720)*j+560)
    ((((45*j+265)*j+585)*j+582)*j+224)

private def upperCertificate (j r s : Nat) : Nat :=
  form5 r s
    (((95*j+210)*j+153)*j+38)
    (((505*j+1345)*j+1175)*j+335)
    (((1040*j+3340)*j+3460)*j+1160)
    (((1040*j+3980)*j+4900)*j+1960)
    (((505*j+2270)*j+3320)*j+1600)
    (((95*j+495)*j+858)*j+496)

private theorem cone_certificate (j r s : Nat) :
    let M := (j : Int)+1
    let H := (r : Int)+(s : Int)
    let N := M*H+(r : Int)
    let D := 7*N^5-H^3*primitive60 N H M
    D = (gapCertificate j r s : Int) ∧ 45*H*N^4-D = (upperCertificate j r s : Int) := by
  simp only [gapCertificate,upperCertificate,form5,primitive60,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  constructor <;> grind only

/-- Explicit one-sided shell error:
0 ≤ (7/60)φ(h)n⁵/h³ − N_h ≤ (3/4)φ(h)n⁴/h² for 2≤h≤n.
The statement clears 60h³ from both sides. -/
theorem shell_error {n h : Nat} (hh : 2≤h) (hn : h≤n) :
    let φ := ((reduced h).length : Int)
    let gap := 7*φ*(n : Int)^5-60*(h : Int)^3*byDirection n h
    0 ≤ gap ∧ gap ≤ 45*φ*(h : Int)*(n : Int)^4 := by
  let m := n/h
  let r := n%h
  let j := m-1
  let s := h-r
  have hmpos : 1≤m := (Nat.le_div_iff_mul_le (by omega : 0<h)).2 (by simpa using hn)
  have hr : r<h := Nat.mod_lt n (by omega)
  have ej : (j : Int)+1=(m : Int) := by dsimp [j];omega
  have es : (r : Int)+(s : Int)=(h : Int) := by dsimp [s];omega
  have en := congrArg Int.ofNat (Nat.div_add_mod n h)
  change ((h*m+r : Nat) : Int)=(n : Int) at en
  simp only [Int.natCast_add,Int.natCast_mul] at en
  rw [Int.mul_comm (h : Int)] at en
  have cert := cone_certificate j r s
  dsimp only at cert
  rw [ej,es,en] at cert
  have shp := exact_shell_polynomial (n := n) hh
  change 60*byDirection n h = ((reduced h).length : Int)*primitive60 n h m at shp
  let φ := ((reduced h).length : Int)
  let gap := 7*(n : Int)^5-(h : Int)^3*primitive60 n h m
  have glo : (0:Int)≤gap := by dsimp [gap];rw [cert.1];omega
  have ghi : gap ≤ 45*(h : Int)*(n : Int)^4 := by
    have hu : 0≤(upperCertificate j r s : Int) := by omega
    dsimp only [gap];omega
  have nonneg : 0≤φ := Int.natCast_nonneg _
  have error_id : 7*φ*(n : Int)^5-60*(h : Int)^3*byDirection n h=φ*gap := by
    dsimp only [gap,φ]
    calc
      _ = 7*((reduced h).length : Int)*(n : Int)^5-(h : Int)^3*(60*byDirection n h) := by grind only
      _ = _ := by rw [shp];grind only
  dsimp only
  change 0 ≤ 7*φ*(n : Int)^5-60*(h : Int)^3*byDirection n h ∧ _
  rw [error_id]
  exact ⟨Int.mul_nonneg nonneg glo,Int.le_trans (Int.mul_le_mul_of_nonneg_left ghi nonneg) (by grind only)⟩


/-- Sixty times the nonnegative difference between the shell main term and
its exact count. Extended by zero above n for the dyadic summation. -/
def shellGap60 (n h : Nat) : Rat :=
  if h≤n then
    ((7*((reduced h).length : Int)*(n : Int)^5-60*(h : Int)^3*byDirection n h : Int) : Rat)/(h : Rat)^3
  else 0

theorem shell_gap_reciprocal (n h : Nat) (hh : 2≤h) :
    0≤shellGap60 n h ∧ (h : Rat)*shellGap60 n h ≤ 45*(n : Rat)^4 := by
  by_cases hn : h≤n
  · obtain ⟨lo,hi⟩ := shell_error hh hn
    have φbound : (reduced h).length ≤ h := by
      have x := List.length_filter_le (fun k => Nat.gcd k h == 1) (List.range' 1 (h-1))
      simp only [List.length_range'] at x
      change ((List.range' 1 (h-1)).filter (fun k => Nat.gcd k h == 1)).length ≤ h
      omega
    let G := 7*((reduced h).length : Int)*(n : Int)^5-60*(h : Int)^3*byDirection n h
    change 0≤G at lo
    change G≤45*((reduced h).length : Int)*(h : Int)*(n : Int)^4 at hi
    have bound₀ := Rat.intCast_le_intCast.mpr hi
    simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_natCast,Rat.intCast_pow] at bound₀
    have hφ := Rat.natCast_le_natCast.mpr φbound
    have hp : 0 < (h : Rat) := Rat.natCast_pos.mpr (by omega)
    have npos : 0 ≤ (n : Rat)^4 := Rat.pow_nonneg Rat.natCast_nonneg
    have branch := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right hφ
      (Rat.le_of_lt hp)) npos
    have upper : (G : Rat) ≤ 45*(h : Rat)^2*(n : Rat)^4 := by grind only
    have denPos := Rat.pow_pos (n := 3) hp
    unfold shellGap60
    rw [if_pos hn]
    change 0≤(G : Rat)/(h : Rat)^3 ∧ _
    refine ⟨?_,?_⟩
    · rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr lo) (Rat.le_of_lt (Rat.inv_pos.mpr denPos))
    · apply Rat.le_of_mul_le_mul_right _ denPos
      have e : (G : Rat)/(h : Rat)^3*(h : Rat)^3=(G : Rat) := Rat.div_mul_cancel (Rat.ne_of_gt denPos)
      change ((h : Rat)*((G : Rat)/(h : Rat)^3))*(h : Rat)^3 ≤ _
      rw [Rat.mul_assoc,e]
      have up := Rat.mul_le_mul_of_nonneg_left upper (Rat.le_of_lt hp)
      grind only
  · rw [shellGap60,if_neg hn,Rat.mul_zero]
    exact ⟨Rat.le_refl,Rat.mul_nonneg (by grind only) (Rat.pow_nonneg Rat.natCast_nonneg)⟩

/-- Consecutive sum over R<h≤R+m. -/
def overHeights (f : Nat → Rat) (R : Nat) : Nat → Rat
  | 0 => 0
  | m+1 => overHeights f R m+f (R+m+1)

theorem split_heights (f : Nat → Rat) (R j k : Nat) :
    overHeights f R (j+k) = overHeights f R j+overHeights f (R+j) k := by
  induction k with
  | zero => simp [overHeights,Rat.add_zero]
  | succ k ih => rw [Nat.add_succ,overHeights,ih,overHeights,Rat.add_assoc];simp only [Nat.add_assoc]

private theorem height_nonnegative (f : Nat → Rat) (R j : Nat)
    (hf : ∀ h>R, 0≤f h) : 0≤overHeights f R j := by
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih => exact Rat.add_nonneg ih (hf _ (by omega))

private theorem block_mass (f : Nat → Rat) (R j : Nat) (C : Rat)
    (hf : ∀ h>R, 0 ≤ f h ∧ (h : Rat)*f h ≤ C) :
    (R : Rat)*overHeights f R j ≤ (j : Rat)*C := by
  induction j with
  | zero => simp [overHeights,Rat.mul_zero,Rat.zero_mul]; exact Rat.le_refl
  | succ j ih =>
    obtain ⟨hpos,hm⟩ := hf (R+j+1) (by omega)
    have hh := Rat.natCast_le_natCast.mpr (show R≤R+j+1 by omega)
    have x := Rat.mul_le_mul_of_nonneg_right hh hpos
    rw [overHeights,Rat.mul_add,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]
    grind only

private theorem dyadic_mass (f : Nat → Rat) (R k : Nat) (hr : 0<R) (C : Rat)
    (hf : ∀ h>R, 0 ≤ f h ∧ (h : Rat)*f h ≤ C) :
    overHeights f R (R*2^k-R) ≤ (k : Rat)*C := by
  induction k with
  | zero => simp [overHeights,Rat.zero_mul]; exact Rat.le_refl
  | succ k ih =>
    let s := R*2^k
    have hpow := Nat.one_le_pow k 2 (by decide)
    have hRs : R≤s := by simpa [s] using Nat.mul_le_mul_left R hpow
    have hsize : R*2^(k+1)-R=(s-R)+s := by
      rw [Nat.pow_succ,←Nat.mul_assoc]
      change s*2-R=(s-R)+s;omega
    rw [hsize,split_heights]
    have e : R+(s-R)=s := by omega
    rw [e]
    have hm := block_mass f s s C (fun h hh => hf h (by omega))
    have hspos : 0<(s : Rat) := Rat.natCast_pos.mpr (by omega)
    have block := Rat.le_of_mul_le_mul_left hm hspos
    rw [Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]
    change overHeights f R (s-R) ≤ _ at ih
    grind only

/-- Explicit summed error for the lattice shell counts, with an absolute
constant uniform in R. Dividing by sixty gives at most
(3/4)n⁴(1+floor(log₂(n/R))) for the actual counting error. -/
theorem summed_shell_error (n R : Nat) (hr : 0<R) (hn : R≤n) :
    0 ≤ overHeights (shellGap60 n) R (n-R) ∧
    overHeights (shellGap60 n) R (n-R) ≤
      (((n/R).log2+1 : Nat) : Rat)*(45*(n : Rat)^4) := by
  let K := (n/R).log2+1
  have base (h : Nat) (hh : h>R) := shell_gap_reciprocal n h (by omega)
  have d := dyadic_mass (shellGap60 n) R K hr (45*(n : Rat)^4) base
  have hpos : 1≤n/R := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hn)
  have big : n/R<2^K := Nat.lt_of_not_ge (fun h => by
    have z := (Nat.le_log2 (by omega : n/R≠0)).mpr h
    dsimp [K] at z;omega)
  have hmax := (Nat.div_lt_iff_lt_mul hr).mp big
  rw [Nat.mul_comm] at hmax
  have e : R*2^K-R = (n-R)+(R*2^K-n) := by omega
  rw [e,split_heights] at d
  have tail := height_nonnegative (shellGap60 n) (R+(n-R)) (R*2^K-n)
      (fun h hh => (base h (by omega)).1)
  refine ⟨height_nonnegative _ _ _ (fun h hh => (base h hh).1),?_⟩
  change _ ≤ (K : Rat)*(45*(n : Rat)^4)
  grind only

end NoFourCircle.CollinearShell



namespace NoFourCircle.CollinearEnumeration

abbrev Site := Int × Int

structure Quad where
  p : Site
  q : Site
  r : Site
  s : Site
  deriving DecidableEq

def inside (n : Nat) (p : Site) : Prop :=
  0≤p.1 ∧ p.1<(n : Int) ∧ 0≤p.2 ∧ p.2<(n : Int)

def move (p d : Site) (t : Int) : Site := (p.1+t*d.1,p.2+t*d.2)

def aligned (p s z : Site) : Prop :=
  (s.1-p.1)*(z.2-p.2)-(s.2-p.2)*(z.1-p.1)=0

def reducedDirection (p s : Site) : Site :=
  let a := s.1-p.1
  let b := s.2-p.2
  let g : Int := Int.gcd a b
  (a/g,b/g)

/-- Sorting by abscissa gives one tuple per set on every line of height ≥2. -/
def InShell (n h : Nat) (z : Quad) : Prop :=
  inside n z.p ∧ inside n z.q ∧ inside n z.r ∧ inside n z.s ∧
  z.p.1<z.q.1 ∧ z.q.1<z.r.1 ∧ z.r.1<z.s.1 ∧
  aligned z.p z.s z.q ∧ aligned z.p z.s z.r ∧
  LightTrapezoid.height (reducedDirection z.p z.s).1 (reducedDirection z.p z.s).2=h

inductive Orientation where | xUp | xDown | yUp | yDown
  deriving DecidableEq

def dirs : List Orientation := [.xUp,.xDown,.yUp,.yDown]

def direction (h k : Nat) : Orientation → Site
  | .xUp => ((h : Int),(k : Int))
  | .xDown => ((h : Int),-(k : Int))
  | .yUp => ((k : Int),(h : Int))
  | .yDown => ((k : Int),-(h : Int))

def joinPairs {α β : Type} (xs : List α) (f : α → List β) : List (α × β) :=
  xs.flatMap fun x => (f x).map fun y => (x,y)

@[simp] theorem mem_join {α β : Type} {xs : List α} {f : α → List β} {x : α} {y : β} :
    (x,y) ∈ joinPairs xs f ↔ x ∈ xs ∧ y ∈ f x := by
  simp [joinPairs]

theorem nodup_join {α β : Type} {xs : List α} {f : α→List β}
    (hd : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup) : (joinPairs xs f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro x hx;apply List.pairwise_map.mpr
    exact (hf x hx).imp (fun neq he => neq (congrArg Prod.snd he))
  · apply hd.imp
    intro a b hab z hz w hw he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    exact hab (congrArg Prod.fst he)

theorem len_join {α β : Type} (xs : List α) (f : α→List β) :
    (joinPairs xs f).length = (xs.map (fun x => (f x).length)).sum := by
  induction xs with
  | nil => simp [joinPairs]
  | cons x xs ih => change ((f x).map _ ++ joinPairs xs f).length = _;simp [ih]

/-- All choices 0<i<j<t. -/
def inner (t : Nat) : List (Nat × Nat) :=
  joinPairs (List.range' 1 (t-1)) (fun i => List.range' (i+1) (t-(i+1)))

private theorem inner_spec (i j t : Nat) : (i,j) ∈ inner t ↔ 0<i ∧ i<j ∧ j<t := by
  simp [inner]; omega

private theorem inner_len (t : Nat) : (inner t).length=(t-1)*(t-2)/2 := by
  have sumlen (lo m : Nat) : 2*((List.range' lo m).map (fun i => (lo+m)-(i+1))).sum=m*(m-1) := by
    induction m generalizing lo with
    | zero => simp
    | succ m ih =>
      rw [List.range'_succ,List.map_cons,List.sum_cons]
      have h : lo+(m+1)=lo+1+m := by omega
      rw [h]
      simp only [Nat.mul_add]
      have E := ih (lo+1)
      change 2*(lo+1+m-(lo+1))+2*((List.range' (lo+1) m).map _).sum=(m+1)*((m+1)-1)
      rw [E]
      rw [show lo+1+m-(lo+1)=m by omega]
      cases m with
      | zero => simp
      | succ m => simp only [Nat.succ_sub_one];grind only
  rw [inner,len_join]
  simp only [List.length_range']
  cases t with
  | zero => simp
  | succ t =>
    simp only [Nat.add_sub_cancel]
    have H := sumlen 1 t
    rw [Nat.add_comm 1 t] at H
    have e : t+1-2=t-1 := by omega
    rw [e];omega

def starts (n : Nat) (shift : Int) : List Int :=
  (List.range (n-shift.natAbs)).map (fun (j : Nat) => (j : Int)+max 0 (-shift))

private theorem starts_spec (n : Nat) (s x : Int) :
    x ∈ starts n s ↔ 0≤x ∧ x<(n : Int) ∧ 0≤x+s ∧ x+s<(n : Int) := by
  simp only [starts,List.mem_map,List.mem_range]
  rcases Int.natAbs_eq s with es|es <;> constructor
  all_goals first
    | rintro ⟨i,hi,rfl⟩;omega
    | intro hi;refine ⟨(x-max 0 (-s)).toNat,by omega,by omega⟩

private theorem starts_nodup (n : Nat) (s : Int) : (starts n s).Nodup := by
  apply List.pairwise_map.mpr
  exact List.nodup_range.imp (fun h e => h (by omega))

private theorem starts_len (n : Nat) (shift : Int) : (starts n shift).length=n-shift.natAbs := by simp [starts]

abbrev Key := Nat × Nat × Orientation × (Nat × Nat) × Site

def origins (n t : Nat) (d : Site) : List Site :=
  joinPairs (starts n ((t : Int)*d.1)) (fun _ => starts n ((t : Int)*d.2))

def keys (n h : Nat) : List Key :=
  joinPairs (List.range' 1 (n/h)) fun t => joinPairs (CollinearShell.reduced h) fun k =>
    joinPairs dirs fun o => joinPairs (inner t) fun _ => origins n t (direction h k o)

def decode (h : Nat) : Key → Quad
  | (t,k,o,(i,j),p) =>
    let d := direction h k o
    ⟨p,move p d i,move p d j,move p d t⟩

def enumeration (n h : Nat) : List Quad := (keys n h).map (decode h)

private theorem reduced_spec {h k : Nat} :
    k∈CollinearShell.reduced h ↔ 0<k ∧ k<h ∧ Nat.gcd k h=1 := by
  simp [CollinearShell.reduced];omega

private theorem dir_props {h k : Nat} (hk : k∈CollinearShell.reduced h) (o : Orientation) :
    let d := direction h k o
    0<d.1 ∧ Int.gcd d.1 d.2=1 ∧ LightTrapezoid.height d.1 d.2=h := by
  obtain ⟨hk₀,hk₁,hk₂⟩ := reduced_spec.mp hk
  have hrev : Nat.gcd h k=1 := by rw [Nat.gcd_comm];exact hk₂
  cases o <;> simp [direction,Int.gcd_eq_natAbs_gcd_natAbs,hrev,hk₂,LightTrapezoid.height] <;> omega

private theorem keys_nodup (n h : Nat) : (keys n h).Nodup := by
  apply nodup_join (List.nodup_range' _)
  intro t _
  apply nodup_join (show (CollinearShell.reduced h).Nodup from (List.nodup_range' 1).filter _)
  intro k _
  apply nodup_join (show dirs.Nodup by decide)
  intro o _
  apply nodup_join (nodup_join (List.nodup_range' _) (fun _ _ => List.nodup_range' _))
  intro pair _
  exact nodup_join (starts_nodup ..) (fun _ _ => starts_nodup ..)

private theorem key_spec {n h t k i j : Nat} {o : Orientation} {p : Site} :
    (t,k,o,(i,j),p) ∈ keys n h ↔
    0<t ∧ t≤n/h ∧ k∈CollinearShell.reduced h ∧
    0<i ∧ i<j ∧ j<t ∧ inside n p ∧ inside n (move p (direction h k o) t) := by
  have ho : o∈dirs := by cases o <;> simp [dirs]
  rcases p with ⟨x,y⟩
  simp only [keys,mem_join,ho,true_and,inner_spec,origins,starts_spec]
  simp only [List.mem_range'_1,inside,move]
  grind only

private theorem len_join_int {α β : Type} (xs : List α) (f : α→List β) :
    ((joinPairs xs f).length : Int) = (xs.map (fun x => ((f x).length : Int))).sum := by
  induction xs with
  | nil => simp [joinPairs]
  | cons x xs ih =>
    change (((f x).map _ ++ joinPairs xs f).length : Int) = _
    simp [ih]

private theorem const_sum {α : Type} (xs : List α) (v : Int) :
    (xs.map (fun _ => v)).sum = (xs.length : Int)*v := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Int.add_mul,Int.add_comm]

private theorem origins_length {n h k t : Nat} (hkh : k≤h) (ht : t*h≤n) (o : Orientation) :
    ((origins n t (direction h k o)).length : Int) =
      ((n : Int)-(h : Int)*(t : Int))*((n : Int)-(k : Int)*(t : Int)) := by
  rw [origins,len_join_int,const_sum,starts_len,starts_len]
  have ht' := Nat.le_trans (Nat.mul_le_mul_left t hkh) ht
  cases o <;> simp only [direction,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,
      Int.natCast_sub ht,Int.natCast_sub ht',Int.natCast_mul] <;> grind only

/-- The catalogue has exactly the height-shell placement sum of Section 7. -/
theorem enumeration_length {n h : Nat} (hh : 2≤h) :
    ((enumeration n h).length : Int) = CollinearShell.byDirection n h := by
  rw [enumeration,List.length_map,keys,len_join_int,CollinearShell.byDirection]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [len_join_int]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have hkh := (reduced_spec.mp hk).2.1
  have htr : t≤n/h := by simp at ht;omega
  have hprod := (Nat.le_div_iff_mul_le (by omega : 0<h)).mp htr
  have per (o : Orientation) :
      ((joinPairs (inner t) (fun _ => origins n t (direction h k o))).length : Int) =
        CollinearShell.intervalWeight n h t*((n : Int)-(k : Int)*(t : Int)) := by
    rw [len_join_int,const_sum,inner_len,origins_length (by omega) hprod]
    unfold CollinearShell.intervalWeight;grind only
  rw [len_join_int]
  simp only [dirs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,per]
  grind only
private theorem dir_injective {h k k' : Nat} {o o' : Orientation}
    (hk : k∈CollinearShell.reduced h) (hk' : k'∈CollinearShell.reduced h)
    (he : direction h k o=direction h k' o') : k=k' ∧ o=o' := by
  obtain ⟨_,_,_⟩ := reduced_spec.mp hk
  obtain ⟨_,_,_⟩ := reduced_spec.mp hk'
  cases o <;> cases o' <;> simp only [direction,Prod.mk.injEq] at he <;> simp <;> omega

private theorem direction_class {a b : Int} {h : Nat} (hh : 2≤h) (ha : 0<a)
    (hg : Int.gcd a b=1) (H : LightTrapezoid.height a b=h) :
    ∃ k ∈ CollinearShell.reduced h, ∃ o, direction h k o=(a,b) := by
  have ea : (a.natAbs : Int)=a := Int.natAbs_of_nonneg (by omega)
  change Nat.gcd a.natAbs b.natAbs=1 at hg
  change max a.natAbs b.natAbs=h at H
  have ab : a.natAbs≠b.natAbs := by
    intro eq; rw [eq,Nat.gcd_self] at hg;omega
  have hb : 0<b.natAbs := by
    by_cases hz : b.natAbs=0
    · rw [hz,Nat.gcd_zero_right] at hg;omega
    · omega
  by_cases big : b.natAbs<a.natAbs
  · have eh : a.natAbs=h := by omega
    have cop : Nat.gcd b.natAbs h=1 := by rw [←eh,Nat.gcd_comm];exact hg
    refine ⟨b.natAbs,reduced_spec.mpr ⟨hb,by omega,cop⟩,?_⟩
    rcases Int.natAbs_eq b with eb|eb
    · exact ⟨.xUp,Prod.ext (by dsimp [direction];omega) (by dsimp [direction];omega)⟩
    · exact ⟨.xDown,Prod.ext (by dsimp [direction];omega) (by dsimp [direction];omega)⟩
  · have eh : b.natAbs=h := by omega
    have cop : Nat.gcd a.natAbs h=1 := eh ▸ hg
    refine ⟨a.natAbs,reduced_spec.mpr ⟨by omega,by omega,cop⟩,?_⟩
    rcases Int.natAbs_eq b with eb|eb
    · exact ⟨.yUp,Prod.ext ea (by dsimp [direction];omega)⟩
    · exact ⟨.yDown,Prod.ext ea (by dsimp [direction];omega)⟩

private def span (p s : Site) : Nat := Int.gcd (s.1-p.1) (s.2-p.2)

private theorem move_span {d : Site} (hd : Int.gcd d.1 d.2=1) (p : Site) (t : Nat) :
    span p (move p d t)=t := by
  simp only [span,move]
  rw [show p.1+(t : Int)*d.1-p.1=(t : Int)*d.1 by omega,
      show p.2+(t : Int)*d.2-p.2=(t : Int)*d.2 by omega,Int.gcd_mul_left,hd,Int.natAbs_natCast,Nat.mul_one]

private theorem move_direction {d : Site} (hd : Int.gcd d.1 d.2=1) (p : Site) {t : Nat} (ht : 0<t) :
    reducedDirection p (move p d t)=d := by
  have hs := move_span hd p t
  change (_,_) = _
  have h₁ : (move p d t).1-p.1=(t : Int)*d.1 := by dsimp [move];omega
  have h₂ : (move p d t).2-p.2=(t : Int)*d.2 := by dsimp [move];omega
  change (((move p d t).1-p.1)/(span p (move p d t) : Int),
    ((move p d t).2-p.2)/(span p (move p d t) : Int))=d
  rw [hs,h₁,h₂,Int.mul_ediv_cancel_left _ (by omega),Int.mul_ediv_cancel_left _ (by omega)]

private theorem inside_middle {n t i : Nat} {p d : Site} (hp : inside n p)
    (hq : inside n (move p d t)) (hi : i≤t) : inside n (move p d i) := by
  have mid (x a : Int) (h : 0≤x ∧ x<(n : Int)) (h' : 0≤x+(t : Int)*a ∧ x+(t : Int)*a<(n : Int)) :
       0≤x+(i : Int)*a ∧ x+(i : Int)*a<(n : Int) := by
    rcases Int.le_total 0 a with h₁|h₁
    · have z := Int.mul_le_mul_of_nonneg_right (show (i : Int)≤t by omega) h₁
      have z' := Int.mul_nonneg (Int.natCast_nonneg i) h₁;omega
    · have z := Int.mul_le_mul_of_nonpos_right (show (i : Int)≤t by omega) h₁
      have z' := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg i) h₁;omega
  exact ⟨(mid _ _ ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩).1,(mid _ _ ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩).2,
      mid _ _ hp.2.2 hq.2.2⟩

private theorem valid_decode {n h : Nat} {key : Key} (hk : key∈keys n h) : InShell n h (decode h key) := by
  rcases key with ⟨t,k,o,⟨i,j⟩,p⟩
  obtain ⟨ht,_,hd,hi,hij,hjt,hp,hq⟩ := key_spec.mp hk
  obtain ⟨hpos,hprim,hH⟩ := dir_props hd o
  let d := direction h k o
  change _ at hpos
  have ix := Int.mul_pos (show 0<(i : Int) by omega) hpos
  have jx := Int.mul_lt_mul_of_pos_right (show (i : Int)<j by omega) hpos
  have tx := Int.mul_lt_mul_of_pos_right (show (j : Int)<t by omega) hpos
  change InShell n h ⟨p,move p d i,move p d j,move p d t⟩
  refine ⟨hp,inside_middle hp hq (by omega : i≤t),inside_middle hp hq (by omega : j≤t),hq,
    ?_,?_,?_,?_,?_,?_⟩
  · change p.1<p.1+(i : Int)*d.1;dsimp [d];omega
  · change p.1+(i : Int)*d.1<p.1+(j : Int)*d.1;dsimp [d];omega
  · change p.1+(j : Int)*d.1<p.1+(t : Int)*d.1;dsimp [d];omega
  · dsimp [aligned,move];grind only
  · dsimp [aligned,move];grind only
  · change LightTrapezoid.height (reducedDirection p (move p d t)).1
        (reducedDirection p (move p d t)).2=h
    rw [move_direction hprim p ht];exact hH

private theorem decode_unique {n h : Nat} {key key' : Key} (hv : key∈keys n h) (hv' : key'∈keys n h)
    (he : decode h key=decode h key') : key=key' := by
  rcases key with ⟨t,k,o,⟨i,j⟩,p⟩
  rcases key' with ⟨t',k',o',⟨i',j'⟩,p'⟩
  obtain ⟨ht,_,hk,_⟩ := key_spec.mp hv
  obtain ⟨ht',_,hk',_⟩ := key_spec.mp hv'
  have first := congrArg Quad.p he
  change p=p' at first
  subst p'
  have last := congrArg Quad.s he
  change move p (direction h k o) t=move p (direction h k' o') t' at last
  obtain ⟨hpos,hcop,_⟩ := dir_props hk o
  obtain ⟨_,hcop',_⟩ := dir_props hk' o'
  have ts := congrArg (span p) last
  rw [move_span hcop p t,move_span hcop' p t'] at ts
  subst t'
  have ds := congrArg (reducedDirection p) last
  rw [move_direction hcop p ht,move_direction hcop' p ht] at ds
  obtain ⟨rfl,rfl⟩ := dir_injective hk hk' ds
  have stepEq (z z' : Nat) (hz : move p (direction h k o) z=move p (direction h k o) z') : z=z' := by
    have heq := congrArg Prod.fst hz
    change p.1+(z : Int)*(direction h k o).1=p.1+(z' : Int)*(direction h k o).1 at heq
    have eq := Int.eq_of_mul_eq_mul_right (by omega : (direction h k o).1≠0) (show
        (z : Int)*(direction h k o).1=(z' : Int)*(direction h k o).1 by omega)
    omega
  have ei := stepEq i i' (congrArg Quad.q he)
  have ej := stepEq j j' (congrArg Quad.r he)
  rw [ei,ej]

theorem enumeration_nodup (n h : Nat) : (enumeration n h).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p := keys_nodup n h)
  intro x y hx hy neq eq
  exact neq (decode_unique hx hy eq)
private theorem produces_key {n h : Nat} (hh : 2≤h) {z : Quad} (hz : InShell n h z) :
    ∃ key ∈ keys n h, decode h key=z := by
  obtain ⟨hp,_,_,hs,op,oq,or',aq,ar,ht⟩ := hz
  let X := z.s.1-z.p.1
  let Y := z.s.2-z.p.2
  let t := Int.gcd X Y
  let a := X/(t : Int)
  let b := Y/(t : Int)
  have xPos : 0<X := by dsimp [X];omega
  have tPos : 0<t := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have tcp : (0 : Int)<t := by omega
  have ta : (t : Int)*a = X := Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
  have tb : (t : Int)*b = Y := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have aPos : 0<a := Int.pos_of_mul_pos_right (by rw [ta];exact xPos) (by omega)
  have cop : Int.gcd a b=1 := Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left (by omega : X≠0)
  have H : LightTrapezoid.height a b=h := ht
  obtain ⟨k,hk,o,ho⟩ := direction_class hh aPos cop H
  obtain ⟨c,d,cd⟩ := LightTrapezoid.coprime_bezout cop
  have step (v : Site) (col : aligned z.p z.s v) : ∃ u : Int, move z.p (a,b) u=v := by
    let A := v.1-z.p.1
    let B := v.2-z.p.2
    change X*B-Y*A=0 at col
    have det : a*B=b*A := by
      apply Int.eq_of_mul_eq_mul_left (by omega : (t : Int)≠0)
      calc
        _ = ((t : Int)*a)*B := by grind only
        _ = ((t : Int)*b)*A := by rw [ta,tb];omega
        _ = _ := by grind only
    let u := c*A+d*B
    have eqx : u*a=A := by
      calc
        _ = (c*a+d*b)*A+d*(a*B-b*A) := by dsimp [u];grind only
        _ = _ := by rw [det,cd];grind only
    have eqy : u*b=B := by
      calc
        _ = (c*a+d*b)*B-c*(a*B-b*A) := by dsimp [u];grind only
        _ = _ := by rw [det,cd];grind only
    exact ⟨u,Prod.ext (by change z.p.1+u*a=v.1;dsimp [A] at eqx;omega)
                          (by change z.p.2+u*b=v.2;dsimp [B] at eqy;omega)⟩
  obtain ⟨i,ei⟩ := step z.q aq
  obtain ⟨j,ej⟩ := step z.r ar
  have et : move z.p (a,b) t=z.s := Prod.ext
    (by change z.p.1+(t : Int)*a=z.s.1;dsimp [X] at ta;omega)
    (by change z.p.2+(t : Int)*b=z.s.2;dsimp [Y] at tb;omega)
  have q1 := congrArg Prod.fst ei
  have r1 := congrArg Prod.fst ej
  have s1 := congrArg Prod.fst et
  change z.p.1+i*a=z.q.1 at q1
  change z.p.1+j*a=z.r.1 at r1
  change z.p.1+(t : Int)*a=z.s.1 at s1
  have ipos : 0<i := Int.pos_of_mul_pos_left (by omega : 0<i*a) (by omega)
  have ij : i<j := Int.lt_of_mul_lt_mul_right (by omega : i*a<j*a) (by omega)
  have jt : j<(t : Int) := Int.lt_of_mul_lt_mul_right (by omega : j*a<(t : Int)*a) (by omega)
  have hxa := congrArg Int.natAbs ta
  have hya := congrArg Int.natAbs tb
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hxa hya
  have boundX : X.natAbs≤n := by
    obtain ⟨_,_,_,_⟩ := hp;obtain ⟨_,_,_,_⟩ := hs
    rcases Int.natAbs_eq X with hx|hx <;> dsimp [X] at * <;> omega
  have boundY : Y.natAbs≤n := by
    obtain ⟨_,_,_,_⟩ := hp;obtain ⟨_,_,_,_⟩ := hs
    rcases Int.natAbs_eq Y with hy|hy <;> dsimp [Y] at * <;> omega
  have hc : t*h≤n := by
    change max a.natAbs b.natAbs=h at H
    rcases (show h=a.natAbs ∨ h=b.natAbs by omega) with H1|H2
    · rw [H1,hxa];exact boundX
    · rw [H2,hya];exact boundY
  refine ⟨(t,k,o,(i.toNat,j.toNat),z.p),key_spec.mpr ⟨tPos,(Nat.le_div_iff_mul_le (by omega)).mpr hc,
    hk,by omega,by omega,by omega,hp,?_⟩,?_⟩
  · rw [ho,et];exact hs
  · simp only [decode,ho,Int.toNat_of_nonneg (by omega : 0≤i),Int.toNat_of_nonneg (by omega : 0≤j),ei,ej,et]

/-- Membership is stated using two zero area determinants with the extremes
and the gcd-normalized direction. The enumeration is duplicate-free. -/
theorem mem_enumeration_iff {n h : Nat} (hh : 2≤h) (z : Quad) :
    z ∈ enumeration n h ↔ InShell n h z := by
  constructor
  · intro ht;obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht;exact valid_decode hk
  · intro ht;exact List.mem_map.mpr (produces_key hh ht)

/-- The explicit uniform error for the actual list of collinear four-point
sets in canonical order. -/
theorem geometric_shell_error {n h : Nat} (hh : 2≤h) (hn : h≤n) :
    let φ := ((CollinearShell.reduced h).length : Int)
    let gap := 7*φ*(n : Int)^5-60*(h : Int)^3*((enumeration n h).length : Int)
    0≤gap ∧ gap≤45*φ*(h : Int)*(n : Int)^4 := by
  rw [enumeration_length hh]
  exact CollinearShell.shell_error hh hn


def latticePoint (p : Site) : GridPoint := ⟨p.1,p.2⟩

def points (z : Quad) : List GridPoint :=
  [latticePoint z.p,latticePoint z.q,latticePoint z.r,latticePoint z.s]

theorem aligned_iff_collinear {p q r s : Site} (hps : p.1≠s.1) :
    aligned p s q ∧ aligned p s r ↔
    Collinear (latticePoint p) (latticePoint q) (latticePoint r) (latticePoint s) := by
  constructor
  · rintro ⟨hq,hr⟩
    refine ⟨⟨-(s.2-p.2),s.1-p.1,0⟩,rfl,Or.inr (by dsimp;omega),?_⟩
    simp only [OnLiftedPlane,liftDot,liftDifference,latticePoint]
    simp only [aligned] at hq hr
    constructor <;> first | constructor <;> grind only | grind only
  · rintro ⟨v,vz,hv,hq,hr,hs⟩
    simp only [liftDot,liftDifference,latticePoint,vz,Int.zero_mul,Int.add_zero] at hq hr hs
    have hy : v.y ≠ 0 := by
      intro h
      rw [h,Int.zero_mul,Int.add_zero] at hs
      rcases Int.mul_eq_zero.mp hs with hz|hz <;> omega
    have det (u : Site) (hu : v.x*(u.1-p.1)+v.y*(u.2-p.2)=0) : aligned p s u := by
      have zero : v.y*((s.1-p.1)*(u.2-p.2)-(s.2-p.2)*(u.1-p.1))=0 := by
        calc
          _ = (s.1-p.1)*(v.x*(u.1-p.1)+v.y*(u.2-p.2))-
              (u.1-p.1)*(v.x*(s.1-p.1)+v.y*(s.2-p.2)) := by grind only
          _ = 0 := by rw [hu,hs];grind only
      exact (Int.mul_eq_zero.mp zero).resolve_left hy
    exact ⟨det _ hq,det _ hr⟩

/-- On a strictly ordered tuple the determinant test defining the shell
agrees with the collinear-block predicate used by the random packing statistic. -/
theorem packing_block_iff {z : Quad} (pq : z.p.1<z.q.1) (qr : z.q.1<z.r.1)
    (rs : z.r.1<z.s.1) :
    PackingLaw.CollinearBlock (points z) ↔ aligned z.p z.s z.q ∧ aligned z.p z.s z.r := by
  have h := aligned_iff_collinear (p := z.p) (q := z.q) (r := z.r) (s := z.s) (by omega)
  change (_ ∧ _) ↔ _
  rw [h]
  refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
  have ne {a b : Site} (lt : a.1<b.1) : latticePoint a≠latticePoint b := by
    intro eq
    have fe := congrArg GridPoint.x eq
    change a.1=b.1 at fe;omega
  exact ⟨ne (by omega),ne (by omega),ne (by omega),ne (by omega),ne (by omega),ne (by omega)⟩

end NoFourCircle.CollinearEnumeration



namespace NoFourCircle.LightIncidence
open CollinearEnumeration

def sites (z : Quad) : List Site := [z.p,z.q,z.r,z.s]

def Light (n R : Nat) (z : Quad) : Prop := ∃ h, R<h ∧ h≤n ∧ InShell n h z

def cross {α β : Type} (xs : List α) (ys : List β) := joinPairs xs (fun _ => ys)

@[simp] theorem mem_cross {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y)∈cross xs ys ↔ x∈xs ∧ y∈ys := mem_join

@[simp] theorem len_cross {α β : Type} (xs : List α) (ys : List β) :
    (cross xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [cross,joinPairs]
  | cons x xs ih =>
    change ((ys.map (fun y => (x,y)))++cross xs ys).length=_
    simp [ih,Nat.succ_mul,Nat.add_comm]

private def positive (m : Nat) : List Nat := List.range' 1 m

@[simp] private theorem mem_positive {m i : Nat} : i∈positive m ↔ 0<i ∧ i≤m := by
  simp [positive];omega

private def rooted (x : Site) (h : Nat) :
    Nat × Orientation × Nat × Nat × Nat × Orientation → Quad
  | (k,o,i,j,t,r) =>
    let d := direction h k o
    let u : Int := match r with | .xUp => 0 | .xDown => i | .yUp => j | .yDown => t
    let p := move x d (-u)
    ⟨p,move p d i,move p d j,move p d t⟩

def oneShell (n h : Nat) (x : Site) : List Quad :=
  let pos := positive (n/h)
  (cross (List.range h) (cross dirs (cross pos (cross pos (cross pos dirs))))).map (rooted x h)

theorem size_oneShell (n h : Nat) (x : Site) :
    (oneShell n h x).length = 16*h*(n/h)^3 := by
  simp only [oneShell,List.length_map,len_cross,List.length_range,positive,List.length_range']
  have e : dirs.length=4 := by decide
  rw [e];grind only

theorem root_mem {n h : Nat} {x : Site} {z : Quad}
    (hz : z∈enumeration n h) (hx : x∈sites z) : z∈oneShell n h x := by
  obtain ⟨⟨t,k,o,⟨i,j⟩,p⟩,key,rfl⟩ := List.mem_map.mp hz
  simp only [keys,mem_join] at key
  obtain ⟨ht,hk,ho,hij,_⟩ := key
  have ks : k<h := by simp [CollinearShell.reduced] at hk;omega
  have ij : 0<i ∧ i<j ∧ j<t := by simp [inner] at hij;omega
  have ts : 0<t ∧ t≤n/h := by simp only [List.mem_range'_1] at ht;omega
  let d := direction h k o
  have inv (w : Nat) : move (move p d w) d (-(w : Int))=p := by
    rcases p with ⟨a,b⟩;rcases d with ⟨c,f⟩;simp [move];grind only
  have offer (role : Orientation) : (k,o,i,j,t,role)∈
      cross (List.range h) (cross dirs (cross (positive (n/h))
        (cross (positive (n/h)) (cross (positive (n/h)) dirs)))) := by
    have rolemem : role∈dirs := by cases role <;> simp [dirs]
    simp only [mem_cross,List.mem_range,mem_positive]
    exact ⟨ks,ho,⟨by omega,by omega⟩,⟨by omega,by omega⟩,ts,rolemem⟩
  change x∈[p,move p d i,move p d j,move p d t] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e|e|e|e
  · subst x;exact List.mem_map.mpr ⟨_,offer .xUp,by simp [rooted,decode,move]⟩
  · subst x;exact List.mem_map.mpr ⟨_,offer .xDown,by simp only [rooted,decode];rw [show direction h k o=d from rfl,inv]⟩
  · subst x;exact List.mem_map.mpr ⟨_,offer .yUp,by simp only [rooted,decode];rw [show direction h k o=d from rfl,inv]⟩
  · subst x;exact List.mem_map.mpr ⟨_,offer .yDown,by simp only [rooted,decode];rw [show direction h k o=d from rfl,inv]⟩

private def covers (n R : Nat) (x : Site) : Nat → List Quad
  | 0 => []
  | j+1 => covers n R x j ++ oneShell n (R+j+1) x

private theorem covers_length (n R j : Nat) (x : Site) :
    (covers n R x j).length=LightTrapezoid.heightTail (fun h => 16*h*(n/h)^3) R j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [covers,LightTrapezoid.heightTail,List.length_append,ih,size_oneShell]

private theorem in_covers {n R h j : Nat} {x : Site} {z : Quad}
    (hz : z∈oneShell n h x) (hl : R<h) (hu : h≤R+j) : z∈covers n R x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : h=R+j+1
    · exact List.mem_append_right _ (e ▸ hz)
    · exact List.mem_append_left _ (ih (by omega))

private theorem size_covers (n R j : Nat) (x : Site) (hr : 0<R) :
    R*(covers n R x j).length ≤ 16*n^3 := by
  rw [covers_length]
  apply LightTrapezoid.tail_bound _ _ _ hr
  intro h _
  have q := Nat.div_mul_le_self n (h+1)
  have m := Nat.mul_le_mul_right (16*(h+1)*(n/(h+1))^3*(h+1)) (show h≤h+1 by omega)
  have p := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left q 3)
  calc
    _ = h*(16*(h+1)*(n/(h+1))^3*(h+1)) := by ac_rfl
    _ ≤ _ := m
    _ = 16*((n/(h+1))*(h+1))^3 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl
    _ ≤ _ := p

/-- Every repetition-free list of actual light four-sets containing x
has at most 16 n³/R members, uniformly even for boundary points. -/
theorem quadruples_through_point {n R : Nat} (hr : 0<R) (x : Site) (qs : List Quad)
    (hd : qs.Nodup) (h : ∀ z∈qs, Light n R z ∧ x∈sites z) :
    R*qs.length ≤ 16*n^3 := by
  have incl : ∀ z∈qs, z∈covers n R x (n-R) := by
    intro z hz
    obtain ⟨⟨v,lo,hi,shell⟩,mem⟩ := h z hz
    exact in_covers (root_mem ((mem_enumeration_iff (by omega : 2≤v) z).mpr shell) mem) lo (by omega)
  exact Nat.le_trans (Nat.mul_le_mul_left R
    (LightTrapezoid.pairwise_capacity _ _ hd incl)) (size_covers n R (n-R) x hr)

def grid (n : Nat) : List Site :=
  (cross (List.range n) (List.range n)).map (fun v => ((v.1 : Int),(v.2 : Int)))

theorem mem_grid {n : Nat} {x : Site} (hx : inside n x) : x∈grid n := by
  rcases x with ⟨a,b⟩
  obtain ⟨a0,a1,b0,b1⟩ := hx
  refine List.mem_map.mpr ⟨(a.toNat,b.toNat),mem_cross.mpr ⟨List.mem_range.mpr (by omega),
    List.mem_range.mpr (by omega)⟩,Prod.ext (by dsimp;omega) (by dsimp;omega)⟩

theorem bound_flat {α β : Type} (xs : List α) (f : α → List β) (C : Nat)
    (hf : ∀ x∈xs, (f x).length≤C) : (xs.flatMap f).length≤xs.length*C := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have H := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have X := hf x (by simp)
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

private theorem light_cover {n R : Nat} (hr : 0<R) {x : Site} {z : Quad}
    (hz : Light n R z) (hx : x∈sites z) : z∈covers n R x (n-R) := by
  obtain ⟨v,lo,hi,sh⟩ := hz
  exact in_covers (root_mem ((mem_enumeration_iff (by omega : 2≤v) z).mpr sh) hx) lo (by omega)

theorem grid_site {n R : Nat} {z : Quad} (hz : Light n R z) {x : Site} (hx : x∈sites z) :
    inside n x := by
  obtain ⟨_,_,_,h⟩ := hz
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at hx
  exact hx.elim (fun e => e ▸ h.1) (fun hx => hx.elim
    (fun e => e ▸ h.2.1) (fun hx => hx.elim (fun e => e ▸ h.2.2.1) (fun e => e ▸ h.2.2.2.1)))

/-- Applies to ordered pairs with *any* common point and therefore also to
distinct unordered pairs meeting at exactly one point, upon choosing an order. -/
theorem intersecting_pair_count {n R : Nat} (hr : 0<R) (pairs : List (Quad×Quad))
    (hd : pairs.Nodup) (hf : ∀ v∈pairs, Light n R v.1 ∧ Light n R v.2 ∧
      ∃ x, x∈sites v.1 ∧ x∈sites v.2) : R^2*pairs.length ≤ 256*n^8 := by
  let cov (x : Site) := covers n R x (n-R)
  let both (x : Site) := cross (cov x) (cov x)
  let B := 16*n^3/R
  have cb (x : Site) : (cov x).length≤B := (Nat.le_div_iff_mul_le hr).mpr (by
    rw [Nat.mul_comm];exact size_covers n R (n-R) x hr)
  have cap := bound_flat (grid n) both (B*B) (by
    intro x _;simp only [both,len_cross];exact Nat.mul_le_mul (cb x) (cb x))
  have cover := LightTrapezoid.pairwise_capacity pairs ((grid n).flatMap both) hd (by
    rintro ⟨p,q⟩ hp
    obtain ⟨lp,lq,x,hxp,hxq⟩ := hf _ hp
    exact List.mem_flatMap.mpr ⟨x,mem_grid (grid_site lp hxp),
      mem_cross.mpr ⟨light_cover hr lp hxp,light_cover hr lq hxq⟩⟩)
  have gg : (grid n).length=n*n := by simp [grid]
  rw [gg] at cap
  have bb : B*R≤16*n^3 := Nat.div_mul_le_self _ _
  have sq := Nat.mul_le_mul bb bb
  calc
    _ ≤ R^2*((n*n)*(B*B)) := Nat.mul_le_mul_left _ (Nat.le_trans cover cap)
    _ = (n*n)*((B*R)*(B*R)) := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl
    _ ≤ (n*n)*((16*n^3)*(16*n^3)) := Nat.mul_le_mul_left _ sq
    _ = 256*n^8 := by grind only


/-- Horizontal, vertical, or a diagonal of slope ±1. -/
def special (x y : Site) : Prop := x.1=y.1 ∨ x.2=y.2 ∨
  x.1-x.2=y.1-y.2 ∨ x.1+x.2=y.1+y.2

private def lineTargets (n : Nat) (x : Site) : List Site :=
  (List.range n).flatMap (fun j : Nat =>
    [((j : Int),x.2),(x.1,(j : Int)),((j : Int),x.2+(j : Int)-x.1),
      ((j : Int),x.1+x.2-(j : Int))])

private theorem target_mem {n : Nat} {x y : Site} (hy : inside n y) (e : special x y) :
    y∈lineTargets n x := by
  rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩
  obtain ⟨c0,c1,d0,d1⟩ := hy
  have C : c.toNat∈List.range n := List.mem_range.mpr (by omega)
  have D : d.toNat∈List.range n := List.mem_range.mpr (by omega)
  have ce : (c.toNat : Int)=c := by omega
  have de : (d.toNat : Int)=d := by omega
  change a=c ∨ b=d ∨ a-b=c-d ∨ a+b=c+d at e
  rcases e with e|e|e|e
  · exact List.mem_flatMap.mpr ⟨d.toNat,D,by simp [e,de]⟩
  · exact List.mem_flatMap.mpr ⟨c.toNat,C,by simp [e,ce]⟩
  · have E : b+c-a=d := by omega
    exact List.mem_flatMap.mpr ⟨c.toNat,C,by simp [ce,E]⟩
  · have E : a+b-c=d := by omega
    exact List.mem_flatMap.mpr ⟨c.toNat,C,by simp [ce,E]⟩

private theorem targets_size (n : Nat) (x : Site) : (lineTargets n x).length≤4*n := by
  have H := bound_flat (List.range n) (fun j : Nat =>
    [((j : Int),x.2),(x.1,(j : Int)),((j : Int),x.2+(j : Int)-x.1),
      ((j : Int),x.1+x.2-(j : Int))]) 4 (by intros;exact Nat.le_refl _)
  simpa only [lineTargets,List.length_range,Nat.mul_comm n 4] using H

/-- Applies in particular to disjoint light four-sets with a special chord
between them: at most 256 |Q| n⁴/R ordered pairs have their first four-set
in the supplied list Q. -/
theorem special_cross_pair_count {n R : Nat} (hr : 0<R) (qs : List Quad) (pairs : List (Quad×Quad))
    (hd : pairs.Nodup) (hf : ∀ v∈pairs, v.1∈qs ∧ Light n R v.2 ∧
      ∃ x∈sites v.1, ∃ y∈sites v.2, special x y) : R*pairs.length≤256*qs.length*n^4 := by
  let B := 16*n^3/R
  let M (x : Site) := (lineTargets n x).flatMap (fun y => covers n R y (n-R))
  let options (z : Quad) := (sites z).flatMap M
  have root_size (y : Site) : (covers n R y (n-R)).length≤B := (Nat.le_div_iff_mul_le hr).mpr
    (by rw [Nat.mul_comm];exact size_covers n R (n-R) y hr)
  have side (x : Site) : (M x).length≤4*n*B := Nat.le_trans (bound_flat _ _ B
    (fun y _ => root_size y)) (Nat.mul_le_mul_right _ (targets_size n x))
  have opts (z : Quad) : (options z).length≤4*(4*n*B) := bound_flat (sites z) M _ (fun x _ => side x)
  have join := bound_flat qs (fun z => (options z).map (fun w => (z,w))) (4*(4*n*B)) (by
    intro z _;simpa only [List.length_map] using opts z)
  have incl := LightTrapezoid.pairwise_capacity pairs (joinPairs qs options) hd (by
    rintro ⟨p,q⟩ hw
    obtain ⟨pQ,lq,x,px,y,qy,sy⟩ := hf _ hw
    exact mem_join.mpr ⟨pQ,List.mem_flatMap.mpr ⟨x,px,List.mem_flatMap.mpr
      ⟨y,target_mem (grid_site lq qy) sy,light_cover hr lq qy⟩⟩⟩)
  have b : B*R≤16*n^3 := Nat.div_mul_le_self _ _
  have m := Nat.mul_le_mul_left (16*qs.length*n) b
  calc
    _ ≤ R*(qs.length*(4*(4*n*B))) := Nat.mul_le_mul_left _ (Nat.le_trans incl join)
    _ = (16*qs.length*n)*(B*R) := by grind only
    _ ≤ _ := m
    _ = 256*qs.length*n^4 := by grind only

end NoFourCircle.LightIncidence



namespace NoFourCircle.LightIncidence
open CollinearEnumeration

private def value (P D y : Site) := D.1*(y.2-P.2)-D.2*(y.1-P.1)

private theorem value_move (P D x d : Site) (t : Int) :
    value P D (move x d t)=value P D x+t*(D.1*d.2-D.2*d.1) := by
  simp only [value,move];grind only

private theorem site_aligned {n h : Nat} {z : Quad} (hz : InShell n h z) {y : Site}
    (hy : y∈sites z) : aligned z.p z.s y := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with e|e|e|e
  · subst y;unfold aligned;grind only
  · exact e ▸ hz.2.2.2.2.2.2.2.1
  · exact e ▸ hz.2.2.2.2.2.2.2.2.1
  · subst y;unfold aligned;grind only

private theorem carrier {n R : Nat} (hr : 0<R) {z : Quad} (hz : Light n R z) :
    ∃ P d : Site, ∀ y∈sites z, ∃ t : Int, y=move P d t := by
  obtain ⟨h,lo,_,sh⟩ := hz
  have H := (mem_enumeration_iff (by omega : 2≤h) z).mpr sh
  obtain ⟨⟨t,k,o,⟨i,j⟩,p⟩,_,rfl⟩ := List.mem_map.mp H
  let d := direction h k o
  refine ⟨p,d,?_⟩
  intro y hy;change y∈[p,move p d i,move p d j,move p d t] at hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with e|e|e|e
  · exact ⟨0,by rw [e];simp [move]⟩
  · exact ⟨i,e⟩
  · exact ⟨j,e⟩
  · exact ⟨t,e⟩

/-- Sharing two different sites puts the whole of the second canonical
four-set on the line through the first four-set's endpoints. -/
theorem multioverlap_aligned {n R h : Nat} (hr : 0<R) {p q : Quad}
    (hp : InShell n h p) (hq : Light n R q)
    (common : ∃ v∈sites p, v∈sites q ∧ ∃ w∈sites p, w∈sites q ∧ v≠w) :
    ∀ y∈sites q, aligned p.p p.s y := by
  obtain ⟨v,vp,vq,w,wp,wq,ne⟩ := common
  obtain ⟨P,d,fd⟩ := carrier hr hq
  obtain ⟨a,ea⟩ := fd v vq
  obtain ⟨b,eb⟩ := fd w wq
  let D : Site := (p.s.1-p.p.1,p.s.2-p.p.2)
  have A : value p.p D v=0 := site_aligned hp vp
  have B : value p.p D w=0 := site_aligned hp wp
  rw [ea,value_move] at A
  rw [eb,value_move] at B
  have ab : a-b≠0 := by
    intro E
    have E' : a=b := by omega
    apply ne;rw [ea,eb,E']
  have zero : D.1*d.2-D.2*d.1=0 := by
    apply Int.eq_of_mul_eq_mul_left ab
    calc (a-b)*(D.1*d.2-D.2*d.1)=a*(D.1*d.2-D.2*d.1)-b*(D.1*d.2-D.2*d.1) := by grind only
         _ = (a-b)*0 := by omega
  intro y hy
  obtain ⟨t,E⟩ := fd y hy
  change value p.p D y=0
  rw [E,value_move,zero];rw [zero] at A;omega

private def outsideSites (p q : Quad) := (sites q).filter (fun y => !(sites p).contains y)

private def axisMoves (n h : Nat) (p : Quad) :=
  (LightTrapezoid.signedInterval (n/h)).map (move p.p (reducedDirection p.p p.s))

private theorem axis_mem {n h : Nat} (hh : 0<h) {p : Quad} (hp : InShell n h p) {y : Site}
    (hy : inside n y) (al : aligned p.p p.s y) (ne : y≠p.p) : y∈axisMoves n h p := by
  obtain ⟨px,_,_,_,ox,oy,oz,_,_,ht⟩ := hp
  let X := p.s.1-p.p.1
  let Y := p.s.2-p.p.2
  let g := Int.gcd X Y
  let a := X/(g : Int)
  let b := Y/(g : Int)
  have xP : 0<X := by dsimp [X];omega
  have gP : 0<g := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have ga : (g : Int)*a=X := Int.mul_ediv_cancel' (Int.gcd_dvd_left ..)
  have gb : (g : Int)*b=Y := Int.mul_ediv_cancel' (Int.gcd_dvd_right ..)
  have cop : Int.gcd a b=1 := Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left (by omega : X≠0)
  obtain ⟨c,d,bez⟩ := LightTrapezoid.coprime_bezout cop
  let A := y.1-p.p.1
  let B := y.2-p.p.2
  have det : a*B=b*A := by
    apply Int.eq_of_mul_eq_mul_left (by omega : (g : Int)≠0)
    calc _ = ((g : Int)*a)*B := by grind only
         _ = ((g : Int)*b)*A := by rw [ga,gb];change X*B-Y*A=0 at al;omega
         _ = _ := by grind only
  let t := c*A+d*B
  have ax : t*a=A := by
    calc _ = (c*a+d*b)*A+d*(a*B-b*A) := by dsimp [t];grind only
         _ = _ := by rw [bez,det];grind only
  have ay : t*b=B := by
    calc _ = (c*a+d*b)*B-c*(a*B-b*A) := by dsimp [t];grind only
         _ = _ := by rw [bez,det];grind only
  have eq : move p.p (reducedDirection p.p p.s) t=y := Prod.ext
    (by change p.p.1+t*a=y.1;dsimp [A] at ax;omega) (by change p.p.2+t*b=y.2;dsimp [B] at ay;omega)
  have tn : t≠0 := by intro E;rw [E] at eq;simp [move] at eq;exact ne eq.symm
  have hmax : max a.natAbs b.natAbs=h := ht
  have ax' := congrArg Int.natAbs ax;have ay' := congrArg Int.natAbs ay
  simp only [Int.natAbs_mul] at ax' ay'
  obtain ⟨p1,p2,p3,p4⟩ := px
  obtain ⟨y1,y2,y3,y4⟩ := hy
  have AA : A.natAbs ≤ n := by rcases Int.natAbs_eq A with e|e <;> dsimp [A] at * <;> omega
  have BB : B.natAbs ≤ n := by rcases Int.natAbs_eq B with e|e <;> dsimp [B] at * <;> omega
  have bound : t.natAbs*h≤n := by
    rcases (show h=a.natAbs ∨ h=b.natAbs by omega) with e|e
    · rw [e,ax'];exact AA
    · rw [e,ay'];exact BB
  exact List.mem_map.mpr ⟨t,LightTrapezoid.mem_signedInterval tn
    ((Nat.le_div_iff_mul_le hh).mpr bound),eq⟩

def words {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | t+1 => (cross xs (words xs t)).map (fun v => v.1::v.2)

theorem word_size {α : Type} (xs : List α) (t : Nat) :
    (words xs t).length=xs.length^t := by
  induction t with
  | zero => simp [words]
  | succ t ih => simp [words,ih,Nat.pow_succ,Nat.mul_comm]

theorem words_mem {α : Type} {xs ys : List α} (h : ∀ y∈ys, y∈xs) :
    ys∈words xs ys.length := by
  induction ys with
  | nil => simp [words]
  | cons x ys ih => exact List.mem_map.mpr ⟨(x,ys),mem_cross.mpr
      ⟨h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩,rfl⟩

theorem word_len {α : Type} {xs ys : List α} {t : Nat} (hy : ys∈words xs t) :
    ys.length=t := by
  induction t generalizing ys with
  | zero => simp [words] at hy;subst ys;rfl
  | succ t ih =>
    obtain ⟨⟨x,z⟩,hx,rfl⟩ := List.mem_map.mp hy
    simp [ih (mem_cross.mp hx).2]

def quadsOn (ys : List Site) := (cross ys (cross ys (cross ys ys))).map
  (fun v => Quad.mk v.1 v.2.1 v.2.2.1 v.2.2.2)

theorem quads_len (ys : List Site) : (quadsOn ys).length=ys.length^4 := by
  simp only [quadsOn,List.length_map,len_cross];grind only

theorem quad_on {ys : List Site} {z : Quad} (h : ∀ y∈sites z, y∈ys) : z∈quadsOn ys :=
  List.mem_map.mpr ⟨(z.p,z.q,z.r,z.s),mem_cross.mpr ⟨h _ (by simp [sites]),
    mem_cross.mpr ⟨h _ (by simp [sites]),mem_cross.mpr ⟨h _ (by simp [sites]),h _ (by simp [sites])⟩⟩⟩,rfl⟩

private def seconds (n h t : Nat) (p : Quad) :=
  (words (axisMoves n h p) t).flatMap (fun ys => quadsOn (sites p++ys))

private theorem seconds_bound (n h t : Nat) (p : Quad) :
    (seconds n h t p).length ≤ (2*(n/h))^t*(4+t)^4 := by
  have A := bound_flat (words (axisMoves n h p) t) (fun ys => quadsOn (sites p++ys)) ((4+t)^4) (by
    intro ys hy;rw [quads_len,List.length_append,word_len hy];exact Nat.le_refl _)
  simpa only [seconds,word_size,axisMoves,List.length_map,LightTrapezoid.signedInterval_length] using A

def outsideCount (p q : Quad) : Nat := (outsideSites p q).length

private theorem seconds_mem {n h R : Nat} (hr : 0<R) (hh : 0<h) {p q : Quad} (hp : InShell n h p)
    (hq : Light n R q) (common : ∃ v∈sites p, v∈sites q ∧ ∃ w∈sites p, w∈sites q ∧ v≠w) :
    q∈seconds n h (outsideCount p q) p := by
  have al := multioverlap_aligned hr hp hq common
  have W : ∀ y∈outsideSites p q, y∈axisMoves n h p := by
    intro y hy
    change y∈(sites q).filter (fun v => !(sites p).contains v) at hy
    have ⟨isc,off⟩ := List.mem_filter.mp hy
    have miss : y∉sites p := by simpa using off
    apply axis_mem hh hp (grid_site hq isc) (al y isc)
    intro e;apply miss;rw [e];simp [sites]
  apply List.mem_flatMap.mpr;refine ⟨outsideSites p q,words_mem W,quad_on ?_⟩
  intro y hy
  by_cases e : y∈sites p
  · exact List.mem_append_left _ e
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hy,by simpa using e⟩)

private theorem shell_enum_bound (n h : Nat) (hh : 2≤h) :
    (enumeration n h).length ≤ n^2*(16*h*(n/h)^3) := by
  have B := bound_flat (grid n) (oneShell n h) (16*h*(n/h)^3)
    (fun x _ => Nat.le_of_eq (size_oneShell n h x))
  have C := LightTrapezoid.pairwise_capacity (enumeration n h) ((grid n).flatMap (oneShell n h))
    (enumeration_nodup ..) (by
    intro z hz
    refine List.mem_flatMap.mpr ⟨z.p,mem_grid ((mem_enumeration_iff hh z).mp hz).1,root_mem hz ?_⟩
    simp [sites])
  have G : (grid n).length=n^2 := by simp [grid,Nat.pow_succ]
  rw [G] at B;exact Nat.le_trans C B

private def pairShell (n h t : Nat) := joinPairs (enumeration n h) (seconds n h t)

private theorem shell_mass (n h t : Nat) (hh : 2≤h) :
    (pairShell n h t).length ≤ n^2*(16*h*(n/h)^3)*((2*(n/h))^t*(4+t)^4) := by
  have B := bound_flat (enumeration n h) (fun p => (seconds n h t p).map (fun q => (p,q)))
    ((2*(n/h))^t*(4+t)^4) (fun p _ => by simp only [List.length_map];exact seconds_bound n h t p)
  exact Nat.le_trans B (Nat.mul_le_mul_right _ (shell_enum_bound n h hh))

private def pairCovers (n R t : Nat) : Nat → List (Quad×Quad)
  | 0 => []
  | j+1 => pairCovers n R t j++pairShell n (R+j+1) t

private theorem pair_covers_mem {n R h t j : Nat} {v : Quad×Quad}
    (hz : v∈pairShell n h t) (hl : R<h) (hu : h≤R+j) : v∈pairCovers n R t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : h=R+j+1
    · exact List.mem_append_right _ (e ▸ hz)
    · exact List.mem_append_left _ (ih (by omega))

private theorem scaled_mass (n R t j : Nat) :
    R^t*(pairCovers n R t j).length =
      LightTrapezoid.heightTail (fun h => R^t*(pairShell n h t).length) R j := by
  induction j with
  | zero => simp [pairCovers,LightTrapezoid.heightTail]
  | succ j ih => simp only [pairCovers,LightTrapezoid.heightTail,List.length_append,Nat.mul_add,ih]

/-- The two-point-and-larger intersection estimate. For t=1 or t=2 new
vertices, the union has m=4+t sites; the asserted order is n^(m+1)/R^(m-3). -/
theorem multioverlap_pair_count {n R : Nat} (hr : 0<R) (t : Nat) (pairs : List (Quad×Quad))
    (hd : pairs.Nodup) (hf : ∀ v∈pairs, Light n R v.1 ∧ Light n R v.2 ∧ outsideCount v.1 v.2=t ∧
      ∃ x∈sites v.1, x∈sites v.2 ∧ ∃ y∈sites v.1, y∈sites v.2 ∧ x≠y) :
    R^(t+1)*pairs.length ≤ 16*2^t*(4+t)^4*n^(5+t) := by
  have I := LightTrapezoid.pairwise_capacity pairs (pairCovers n R t (n-R)) hd (by
    rintro ⟨p,q⟩ hp
    obtain ⟨⟨h,lo,hi,sh⟩,hq,ot,com⟩ := hf _ hp
    have sec := seconds_mem hr (by omega : 0<h) sh hq com
    change outsideCount p q=t at ot;rw [ot] at sec
    apply pair_covers_mem (h := h) _ lo (by omega)
    exact mem_join.mpr ⟨(mem_enumeration_iff (by omega : 2≤h) p).mpr sh,sec⟩)
  have T := LightTrapezoid.tail_bound (fun h => R^t*(pairShell n h t).length) R
    (16*2^t*(4+t)^4*n^(5+t)) hr (by
      intro j jr
      let h := j+1
      let x := n/h
      have xh : x*h≤n := Nat.div_mul_le_self _ _
      have a := Nat.mul_le_mul_right (j*(j+1)) (Nat.mul_le_mul_left (R^t)
        (shell_mass n h t (by dsimp [h];omega)))
      have b := Nat.mul_le_mul_left x (show R≤h by dsimp [h];omega)
      have bx := Nat.pow_le_pow_left (Nat.le_trans b xh) t
      have sq := Nat.pow_le_pow_left xh 3
      have sj := Nat.mul_le_mul_left (R^t*(n^2*(16*h*x^3)*((2*x)^t*(4+t)^4))*h) (show j≤h by dsimp [h];omega)
      have final := Nat.mul_le_mul_left (16*2^t*(4+t)^4*n^2) (Nat.mul_le_mul sq bx)
      calc
        _ = (R^t*(pairShell n h t).length)*(j*h) := by ac_rfl
        _ ≤ _ := a
        _ = (R^t*(n^2*(16*h*x^3)*((2*x)^t*(4+t)^4))*h)*j := by dsimp only [h,x];ac_rfl
        _ ≤ _ := sj
        _ = (16*2^t*(4+t)^4*n^2)*((x*h)^3*(x*R)^t) := by
          simp only [Nat.mul_pow,Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl
        _ ≤ _ := final
        _ = 16*2^t*(4+t)^4*n^(5+t) := by
          rw [Nat.pow_add];simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl) (n-R)
  rw [←scaled_mass] at T
  have fin := Nat.le_trans (Nat.mul_le_mul_left (R^(t+1)) I)
    (show R^(t+1)*(pairCovers n R t (n-R)).length ≤ _ by
      rw [Nat.pow_succ,Nat.mul_comm (R^t) R,Nat.mul_assoc];exact T)
  exact fin

end NoFourCircle.LightIncidence



namespace NoFourCircle.LightIncidence
open CollinearEnumeration

private theorem root_basis {n h : Nat} (hh : 2≤h) {z : Quad} (hz : InShell n h z)
    {v : Site} (hv : v∈sites z) :
    ∃ k, 0<k ∧ k<h ∧ ∃ o : Orientation, ∀ y∈sites z, ∃ m : Int,
      m.natAbs≤n/h ∧ y=move v (direction h k o) m := by
  have H := (mem_enumeration_iff hh z).mpr hz
  obtain ⟨⟨t,k,o,⟨i,j⟩,p⟩,key,rfl⟩ := List.mem_map.mp H
  simp only [keys,mem_join] at key
  obtain ⟨ht,hk,_,hij,_⟩ := key
  have km : 0<k ∧ k<h := by simp [CollinearShell.reduced] at hk;omega
  have ij : 0<i ∧ i<j ∧ j<t := by simp [inner] at hij;omega
  have tm : t≤n/h := by simp only [List.mem_range'_1] at ht;omega
  let d := direction h k o
  have first (y : Site) (hy : y∈sites (decode h (t,k,o,(i,j),p))) :
      ∃ m : Nat, m≤n/h ∧ y=move p d m := by
    change y∈[p,move p d i,move p d j,move p d t] at hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with e|e|e|e
    · exact ⟨0,by omega,by rw [e];simp [move]⟩
    · exact ⟨i,by omega,e⟩
    · exact ⟨j,by omega,e⟩
    · exact ⟨t,by omega,e⟩
  obtain ⟨a,aM,ea⟩ := first v hv
  refine ⟨k,km.1,km.2,o,?_⟩
  intro y hy
  obtain ⟨b,bM,eb⟩ := first y hy
  refine ⟨(b : Int)-a,?_,?_⟩
  · have T := Int.natAbs_eq ((b : Int)-a);omega
  · rw [ea,eb];change move p d b=move (move p d a) d ((b : Int)-a)
    apply Prod.ext <;> simp [move] <;> grind only

private def axisProj : Orientation → Site → Int
  | .xUp,y => y.1
  | .xDown,y => y.2
  | .yUp,y => y.1-y.2
  | .yDown,y => y.1+y.2

private theorem proj_move (e : Orientation) (v d : Site) (m : Int) :
    axisProj e (move v d m)=axisProj e v+m*axisProj e d := by
  cases e <;> simp [axisProj,move] <;> grind only

private theorem proj_dir {k h : Nat} (k0 : 0<k) (kh : k<h) (o e : Orientation) :
    axisProj e (direction h k o)≠0 := by
  cases o <;> cases e <;> simp [axisProj,direction] <;> omega

private def hit (v x d : Site) (e : Orientation) : Site :=
  move v d ((axisProj e x-axisProj e v)/axisProj e d)

private theorem hit_eq {v x y : Site} {k h : Nat} (o : Orientation) (k0 : 0<k) (kh : k<h)
    {m : Int} (ey : y=move v (direction h k o) m) (crossing : special x y) :
    ∃ e : Orientation, y=hit v x (direction h k o) e := by
  have E : ∃ e : Orientation, axisProj e x=axisProj e y := by
    rcases crossing with q|q|q|q
    · exact ⟨.xUp,q⟩
    · exact ⟨.xDown,q⟩
    · exact ⟨.yUp,q⟩
    · exact ⟨.yDown,q⟩
  obtain ⟨e,z⟩ := E
  rw [ey,proj_move] at z
  have p := proj_dir k0 kh o e
  have det : axisProj e x-axisProj e v=m*axisProj e (direction h k o) := by omega
  exact ⟨e,by rw [ey,hit,det,Int.mul_ediv_cancel _ p]⟩

private def candidates (n h : Nat) (v x : Site) (k : Nat) (o e : Orientation) :=
  let d := direction h k o
  let ys := (LightTrapezoid.signedInterval (n/h)).map (move v d)
  (words ys 2).flatMap (fun t => quadsOn ([v,hit v x d e]++t))

private theorem candidates_limit (n h : Nat) (v x : Site) (k : Nat) (o e : Orientation) :
    (candidates n h v x k o e).length≤(2*(n/h))^2*256 := by
  let ys := (LightTrapezoid.signedInterval (n/h)).map (move v (direction h k o))
  have b := bound_flat (words ys 2) (fun t => quadsOn ([v,hit v x (direction h k o) e]++t)) 256 (by
    intro t ht;rw [quads_len,List.length_append,word_len ht];change (2+2)^4≤(256:Nat);decide)
  simpa only [candidates,word_size,ys,List.length_map,LightTrapezoid.signedInterval_length] using b

private def fixedShell (n h : Nat) (v x : Site) :=
  (cross (List.range h) (cross dirs dirs)).flatMap (fun p => candidates n h v x p.1 p.2.1 p.2.2)

private theorem fixed_length (n h : Nat) (v x : Site) :
    (fixedShell n h v x).length ≤ 16384*h*(n/h)^2 := by
  have b := bound_flat (cross (List.range h) (cross dirs dirs))
    (fun p => candidates n h v x p.1 p.2.1 p.2.2) ((2*(n/h))^2*256)
    (fun p _ => candidates_limit ..)
  rw [len_cross,len_cross,List.length_range,show dirs.length=4 by decide] at b
  unfold fixedShell;grind only

private theorem sites_distinct {n h : Nat} {z : Quad} (hz : InShell n h z) : (sites z).Nodup := by
  obtain ⟨_,_,_,_,a,b,c,_⟩ := hz
  simp only [sites,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true]
  grind only [Prod.mk.injEq]

private theorem fixed_mem {n h : Nat} (hh : 2≤h) (v x y : Site) {q : Quad} (hq : InShell n h q)
    (hv : v∈sites q) (hy : y∈sites q) (ne : y≠v) (sp : special x y) : q∈fixedShell n h v x := by
  obtain ⟨k,k0,kh,o,bas⟩ := root_basis hh hq hv
  obtain ⟨m,_,em⟩ := bas y hy
  obtain ⟨e,eq⟩ := hit_eq o k0 kh em sp
  let rest := ((sites q).erase v).erase y
  have nd := sites_distinct hq
  have ym := (List.mem_erase_of_ne ne).mpr hy
  have len : rest.length=2 := by
    unfold rest
    have a := List.length_erase_of_mem hv
    have b := List.length_erase_of_mem ym
    have size : (sites q).length=4 := rfl
    omega
  have restT (z : Site) (hz : z∈rest) : z∈(LightTrapezoid.signedInterval (n/h)).map
      (move v (direction h k o)) := by
    have zS := List.mem_of_mem_erase (List.mem_of_mem_erase hz)
    obtain ⟨m,mb,em⟩ := bas z zS
    have nev := ((List.Nodup.mem_erase_iff nd).mp (List.mem_of_mem_erase hz)).1
    have mn : m≠0 := by intro E;rw [E] at em;simp [move] at em;exact nev em
    exact List.mem_map.mpr ⟨m,LightTrapezoid.mem_signedInterval mn mb,em.symm⟩
  have rwrd := words_mem restT;rw [len] at rwrd
  have all (o : Orientation) : o∈dirs := by cases o <;> simp [dirs]
  refine List.mem_flatMap.mpr ⟨(k,o,e),mem_cross.mpr
    ⟨List.mem_range.mpr kh,mem_cross.mpr ⟨all o,all e⟩⟩,?_⟩
  apply List.mem_flatMap.mpr;refine ⟨rest,rwrd,quad_on ?_⟩
  intro z hz;rw [←eq]
  by_cases zv : z=v
  · simp [zv]
  by_cases zy : z=y
  · simp [zy]
  exact List.mem_append_right _ ((List.mem_erase_of_ne zy).mpr ((List.mem_erase_of_ne zv).mpr hz))

private theorem split_nat (f : Nat→Nat) (R i j : Nat) :
    LightTrapezoid.heightTail f R (i+j) =
      LightTrapezoid.heightTail f R i+LightTrapezoid.heightTail f (R+i) j := by
  induction j with
  | zero => simp [LightTrapezoid.heightTail]
  | succ j ih => rw [Nat.add_succ,LightTrapezoid.heightTail,ih,LightTrapezoid.heightTail];simp [Nat.add_assoc]

private theorem harmonic_block (f : Nat→Nat) (K R j : Nat)
    (hf : ∀ h>R, h*f h≤K) : R*LightTrapezoid.heightTail f R j≤j*K := by
  induction j with
  | zero => simp [LightTrapezoid.heightTail]
  | succ j ih =>
    have H := hf (R+j+1) (by omega)
    have k := Nat.le_trans (Nat.mul_le_mul_right (f (R+j+1)) (by omega : R≤R+j+1)) H
    rw [LightTrapezoid.heightTail,Nat.mul_add,Nat.succ_mul];omega

private theorem harmonic_dyadic (f : Nat→Nat) (K R j : Nat) (hr : 0<R)
    (hf : ∀ h>R, h*f h≤K) : LightTrapezoid.heightTail f R (R*2^j-R)≤j*K := by
  induction j with
  | zero => simp [LightTrapezoid.heightTail]
  | succ j ih =>
    let s := R*2^j
    have Rs : R≤s := by simpa [s] using Nat.mul_le_mul_left R (Nat.one_le_pow j 2 (by decide))
    have e : R*2^(j+1)-R=(s-R)+s := by rw [Nat.pow_succ,←Nat.mul_assoc];change s*2-R=_;omega
    rw [e,split_nat,show R+(s-R)=s by omega]
    have B := harmonic_block f K s s (fun h hh => hf h (by omega))
    have C := Nat.le_of_mul_le_mul_left B (by omega : 0<s)
    change LightTrapezoid.heightTail f R (s-R)≤j*K at ih
    rw [Nat.succ_mul];omega

private def fixedCovers (n R : Nat) (v x : Site) : Nat → List Quad
  | 0 => []
  | j+1 => fixedCovers n R v x j++fixedShell n (R+j+1) v x

private theorem in_fixedCovers {n R h j : Nat} {v x : Site} {q : Quad}
    (hq : q∈fixedShell n h v x) (lo : R<h) (hi : h≤R+j) : q∈fixedCovers n R v x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : h=R+j+1
    · exact List.mem_append_right _ (e ▸ hq)
    · exact List.mem_append_left _ (ih (by omega))

private theorem fixedCovers_len (n R j : Nat) (v x : Site) :
    (fixedCovers n R v x j).length = LightTrapezoid.heightTail
      (fun h => (fixedShell n h v x).length) R j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [fixedCovers,LightTrapezoid.heightTail,List.length_append,ih]

private theorem covers_log (n R : Nat) (hr : 0<R) (v x : Site) :
    (fixedCovers n R v x (n-R)).length ≤ (n.log2+1)*(16384*n^2) := by
  let j := n.log2+1
  let f (h : Nat) := (fixedShell n h v x).length
  have D := harmonic_dyadic f (16384*n^2) R j hr (by
    intro h _
    have F := Nat.mul_le_mul_left h (fixed_length n h v x)
    have G := Nat.mul_le_mul_left 16384 (Nat.pow_le_pow_left (Nat.div_mul_le_self n h) 2)
    calc
      h*f h ≤ _ := F
      _ = 16384*((n/h)*h)^2 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl
      _ ≤ _ := G)
  have big : n≤2^j := by
    by_cases e : n=0
    · rw [e];exact Nat.zero_le _
    · apply Nat.le_of_lt;apply Nat.lt_of_not_ge;intro bad
      have T := (Nat.le_log2 e).mpr bad
      dsimp [j] at T;omega
  have bigger : n≤R*2^j := Nat.le_trans big (by simpa using Nat.mul_le_mul_right (2^j) hr)
  have nn : n-R≤R*2^j-R := by omega
  have p := split_nat f R (n-R) (R*2^j-R-(n-R))
  rw [show n-R+(R*2^j-R-(n-R))=R*2^j-R by omega] at p
  rw [fixedCovers_len]
  change LightTrapezoid.heightTail f R (n-R)≤j*(16384*n^2);omega

/-- A fixed common site and a fixed endpoint in the first quadruple cost
one free step: the second light four-set has at most 16384 n²(1+log₂ n)
possibilities. The special chord uses a second site different from v. -/
theorem rooted_special_pair_count {n R : Nat} (hr : 0<R) (v x : Site) (qs : List Quad)
    (hd : qs.Nodup) (hf : ∀ q∈qs, Light n R q ∧ v∈sites q ∧
      ∃ y∈sites q, y≠v ∧ special x y) :
    qs.length ≤ (n.log2+1)*(16384*n^2) := by
  have H := LightTrapezoid.pairwise_capacity qs (fixedCovers n R v x (n-R)) hd (by
    intro q hq
    obtain ⟨⟨h,lo,hi,sh⟩,hv,y,hy,ne,sp⟩ := hf q hq
    exact in_fixedCovers (fixed_mem (by omega : 2≤h) v x y sh hv hy ne sp) lo (by omega))
  exact Nat.le_trans H (covers_log n R hr v x)

/-- With a specified list of first four-sets, all the intersecting abnormal
ordered pairs together satisfy the exceptional O(|Q| n² log n) bound. -/
theorem one_overlap_special_pair_count {n R : Nat} (hr : 0<R) (qs : List Quad)
    (pairs : List (Quad×Quad)) (hd : pairs.Nodup) (hf : ∀ w∈pairs, w.1∈qs ∧ Light n R w.2 ∧
      ∃ v∈sites w.1, v∈sites w.2 ∧ ∃ x∈sites w.1, ∃ y∈sites w.2, y≠v ∧ special x y) :
    pairs.length≤262144*qs.length*n^2*(n.log2+1) := by
  let opts (p : Quad) := (cross (sites p) (sites p)).flatMap (fun t => fixedCovers n R t.1 t.2 (n-R))
  let B := (n.log2+1)*(16384*n^2)
  have opt (p : Quad) : (opts p).length ≤ 16*B := by
    have H := bound_flat (cross (sites p) (sites p)) (fun t => fixedCovers n R t.1 t.2 (n-R))
      B (fun t _ => covers_log n R hr t.1 t.2)
    rw [len_cross] at H;exact H
  have carrier := bound_flat qs (fun p => (opts p).map (fun q => (p,q))) (16*B)
    (fun p _ => by simpa only [List.length_map] using opt p)
  have H := LightTrapezoid.pairwise_capacity pairs (joinPairs qs opts) hd (by
    rintro ⟨p,q⟩ hq
    obtain ⟨pQ,⟨h,lo,hi,sh⟩,v,pv,qv,x,px,y,qy,ne,sp⟩ := hf _ hq
    refine mem_join.mpr ⟨pQ,List.mem_flatMap.mpr ⟨(v,x),mem_cross.mpr ⟨pv,px⟩,?_⟩⟩
    exact in_fixedCovers (fixed_mem (by omega : 2≤h) v x y sh qv qy ne sp) lo (by omega))
  have top := Nat.le_trans H carrier
  calc _ ≤ qs.length*(16*B) := top
       _ = _ := by dsimp only [B];grind only

end NoFourCircle.LightIncidence



namespace NoFourCircle.TotientTail

def recip (n : Nat) : Rat := 1/(n : Rat)

theorem inv_times (h : Nat) (hh : 0<h) : recip h*(h : Rat)=1 :=
  Rat.div_mul_cancel (by exact Rat.ne_of_gt (Rat.natCast_pos.mpr hh))

theorem inv_positive (h : Nat) (hh : 0<h) : 0<recip h := by
  unfold recip
  rw [Rat.div_def,Rat.one_mul]
  exact Rat.inv_pos.mpr (Rat.natCast_pos.mpr hh)

theorem inv_step (h : Nat) (hh : 0<h) :
    recip h-recip (h+1)=recip h*recip (h+1) := by
  have a := inv_times h hh
  have b := inv_times (h+1) (by omega)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at b
  calc
    _ = recip h*(recip (h+1)*((h : Rat)+1))-recip (h+1)*(recip h*(h : Rat)) := by rw [a,b];grind only
    _ = _ := by grind only

theorem inv_mono {a b : Nat} (ha : 0<a) (hab : a≤b) : recip b≤recip a := by
  have hb := inv_positive b (by omega)
  have ha' := inv_positive a ha
  have hm := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hab)
    (Rat.mul_nonneg (Rat.le_of_lt ha') (Rat.le_of_lt hb))
  calc
    _ = (a : Rat)*(recip a*recip b) := by
        calc
          _ = (recip a*(a : Rat))*recip b := by rw [inv_times a ha,Rat.one_mul]
          _ = _ := by grind only
    _ ≤ (b : Rat)*(recip a*recip b) := hm
    _ = _ := by
       calc
         _ = (recip b*(b : Rat))*recip a := by grind only
         _ = _ := by rw [inv_times b (by omega),Rat.one_mul]

/-- The rational weight sum over R < h ≤ R+j. The same interface applies
to the totient and to other nonnegative arithmetic weights. -/
def weighted (f : Nat → Rat) (R j : Nat) : Rat :=
  CollinearShell.overHeights (fun h => f h*(recip h)^3) R j

def summatory (f : Nat → Rat) (h : Nat) : Rat := CollinearShell.overHeights f 0 h

private def remainder (f : Nat → Rat) (c : Rat) (h : Nat) : Rat := summatory f h-c*(h : Rat)^2

private def centered (f : Nat → Rat) (c : Rat) (R j : Nat) : Rat :=
  let h := R+j
  weighted f R j-2*c*(recip R-recip h)-
    remainder f c h*(recip h)^3+remainder f c R*(recip R)^3

private theorem advance (f : Nat → Rat) (c : Rat) (R j : Nat) (hp : 0<R) :
    let h := R+j
    let v := recip h
    let w := recip (h+1)
    centered f c R (j+1)-centered f c R j =
      remainder f c h*(v^3-w^3)+c*(2*w^2-w^3-2*(v-w)) := by
  let h := R+j
  have hn : 0<h+1 := by omega
  have inv := inv_times (h+1) hn
  rw [Rat.natCast_add,Rat.natCast_ofNat] at inv
  have fact : (((h : Rat)+1)^2-(h : Rat)^2)*(recip (h+1))^3=2*(recip (h+1))^2-(recip (h+1))^3 := by
    calc
      _ = (2*(recip (h+1)*((h : Rat)+1))-recip (h+1))*(recip (h+1))^2 := by grind only
      _ = _ := by rw [inv];grind only
  have rem : remainder f c (h+1)=remainder f c h+f (h+1)-c*(((h : Rat)+1)^2-(h : Rat)^2) := by
    simp only [remainder,summatory,CollinearShell.overHeights,Nat.zero_add,Rat.natCast_add,Rat.natCast_ofNat]
    grind only
  dsimp only; unfold centered
  change (weighted f R (j+1)-2*c*(recip R-recip (h+1))-remainder f c (h+1)*(recip (h+1))^3+_)-
    (weighted f R j-2*c*(recip R-recip h)-remainder f c h*(recip h)^3+_) = _
  have wstep : weighted f R (j+1)=weighted f R j+f (h+1)*(recip (h+1))^3 := rfl
  rw [rem,wstep]
  change _=remainder f c h*(recip h^3-recip (h+1)^3)+c*(2*recip (h+1)^2-recip (h+1)^3-2*(recip h-recip (h+1)))
  grind only

private theorem one_step_bounds (f : Nat→Rat) (c δ : Rat) (R h : Nat)
    (hc : 0≤c) (hd : 0≤δ) (hp : 0<R) (hr : R≤h)
    (lo : -δ*(h : Rat)^2≤remainder f c h) (hi : remainder f c h≤δ*(h : Rat)^2) :
    let v := recip h
    let w := recip (h+1)
    let B := 3*δ+3*c*recip R
    let inc := remainder f c h*(v^3-w^3)+c*(2*w^2-w^3-2*(v-w))
    (-B*(v-w)≤inc ∧ inc≤B*(v-w)) := by
  let v := recip h
  let w := recip (h+1)
  let d := v-w
  have hpH : 0<h := by omega
  have vpos : 0<v := inv_positive h hpH
  have wpos : 0<w := inv_positive (h+1) (by omega)
  have hvw : w≤v := inv_mono hpH (by omega)
  have hvR : v≤recip R := inv_mono hp hr
  have hwR : w≤recip R := Rat.le_trans hvw hvR
  have dp : 0≤d := by dsimp [d];grind only
  have deq : d=v*w := inv_step h hpH
  have wv := Rat.mul_le_mul_of_nonneg_right hvw (Rat.le_of_lt wpos)
  have vv := Rat.mul_le_mul_of_nonneg_left hvw (Rat.le_of_lt vpos)
  have w2 : w^2≤d := by rw [deq];grind only
  have w3 := Rat.mul_le_mul_of_nonneg_left w2 (Rat.le_of_lt wpos)
  have w3pos : 0≤w^3 := Rat.pow_nonneg (Rat.le_of_lt wpos)
  have wd := Rat.mul_nonneg (Rat.le_of_lt wpos) dp
  have mainEq : 2*w^2-w^3-2*d = -(2*w*d+w^3) := by dsimp only [d];grind only
  have upperW := Rat.mul_le_mul_of_nonneg_right hwR dp
  have mainlo : -3*recip R*d ≤ 2*w^2-w^3-2*d := by rw [mainEq];grind only
  have mainhi : 2*w^2-w^3-2*d ≤ 0 := by rw [mainEq];grind only
  let P := v^2+v*w+w^2
  have ppos : 0≤P := Rat.add_nonneg (Rat.add_nonneg
    (Rat.pow_nonneg (Rat.le_of_lt vpos)) (Rat.mul_nonneg (Rat.le_of_lt vpos) (Rat.le_of_lt wpos)))
    (Rat.pow_nonneg (Rat.le_of_lt wpos))
  have pbound : P≤3*v^2 := by dsimp only [P];grind only
  have epsP := Rat.mul_nonneg hd (Rat.pow_nonneg (Rat.natCast_nonneg (a := h)) (n := 2))
  have pm := Rat.mul_le_mul_of_nonneg_left pbound epsP
  have remhi := Rat.mul_le_mul_of_nonneg_right hi ppos
  have remlo := Rat.mul_le_mul_of_nonneg_right lo ppos
  have e1 : (δ*(h : Rat)^2)*(3*v^2)=3*δ := by
    calc
      _ = 3*δ*(v*(h : Rat))^2 := by grind only
      _ = _ := by rw [show v*(h : Rat)=1 from inv_times h hpH];grind only
  rw [e1] at pm
  have bu : remainder f c h*P≤3*δ := by grind only
  have bl : -(3*δ)≤remainder f c h*P := by grind only
  have up := Rat.mul_le_mul_of_nonneg_right bu dp
  have low := Rat.mul_le_mul_of_nonneg_right bl dp
  have ml := Rat.mul_le_mul_of_nonneg_left mainlo hc
  have mu := Rat.mul_le_mul_of_nonneg_left mainhi hc
  have cb := Rat.mul_nonneg (Rat.mul_nonneg hc (Rat.le_of_lt (inv_positive R hp))) dp
  have diff : v^3-w^3=P*d := by dsimp only [P,d];grind only
  change -(3*δ+3*c*recip R)*d ≤ remainder f c h*(v^3-w^3)+c*(2*w^2-w^3-2*d) ∧
    remainder f c h*(v^3-w^3)+c*(2*w^2-w^3-2*d) ≤ (3*δ+3*c*recip R)*d
  rw [diff];grind only

private theorem centered_bounds (f : Nat→Rat) (R j : Nat) (c δ : Rat)
    (hr : 0<R) (hc : 0≤c) (hd : 0≤δ)
    (model : ∀ h, R≤h → h≤R+j → -δ*(h : Rat)^2≤remainder f c h ∧ remainder f c h≤δ*(h : Rat)^2) :
    let B := 3*δ+3*c*recip R
    let D := recip R-recip (R+j)
    (-B*D ≤ centered f c R j ∧ centered f c R j ≤ B*D) := by
  induction j with
  | zero =>
    simp only [Nat.add_zero,centered,weighted,CollinearShell.overHeights]
    constructor <;> grind only
  | succ j ih =>
    obtain ⟨il,iu⟩ := ih (fun h ha hb => model h ha (by omega))
    obtain ⟨mh,mu⟩ := model (R+j) (by omega) (by omega)
    obtain ⟨sl,su⟩ := one_step_bounds f c δ R (R+j) hc hd hr (by omega) mh mu
    have diff := advance f c R j hr
    dsimp only at *
    grind only

private theorem scaled_endpoint_bound (f : Nat → Rat) (h : Nat) (c δ : Rat) (hh : 0<h)
    (lo : -δ*(h : Rat)^2≤remainder f c h) (hi : remainder f c h≤δ*(h : Rat)^2) :
    -δ*recip h ≤ remainder f c h*(recip h)^3 ∧ remainder f c h*(recip h)^3 ≤ δ*recip h := by
  have hp := Rat.pow_nonneg (n := 3) (Rat.le_of_lt (inv_positive h hh))
  have l := Rat.mul_le_mul_of_nonneg_right lo hp
  have u := Rat.mul_le_mul_of_nonneg_right hi hp
  have eq : (h : Rat)^2*(recip h)^3=recip h := by
    calc
      _ = (recip h*(h : Rat))^2*recip h := by grind only
      _ = _ := by rw [inv_times h hh];grind only
  rw [Rat.mul_assoc,eq] at l
  rw [Rat.mul_assoc,eq] at u
  exact ⟨l,u⟩

/-- Finite weighted partial summation, using only a relative error δ for
the ordinary summatory function on [R,n]. In particular, a summatory main
term c x² yields a weighted tail with leading coefficient 2c. -/
theorem weighted_partial_summation (f : Nat → Rat) (R n : Nat) (c δ : Rat)
    (hr : 0<R) (hn : R≤n) (hc : 0≤c) (hd : 0≤δ)
    (model : ∀ h, R≤h → h≤n →
      -δ*(h : Rat)^2≤summatory f h-c*(h : Rat)^2 ∧ summatory f h-c*(h : Rat)^2≤δ*(h : Rat)^2) :
    let diff := (R : Rat)*weighted f R (n-R)-2*c
    let err := 5*δ+3*c*recip R+2*c*(R : Rat)*recip n
    (-err≤diff ∧ diff≤err) := by
  let j := n-R
  have eq : R+j=n := by dsimp [j];omega
  have hrp := inv_positive R hr
  have nr := inv_mono hr hn
  have np := inv_positive n (by omega)
  let B := 3*δ+3*c*recip R
  have bnn : 0≤B := by
    have := Rat.mul_nonneg hc (Rat.le_of_lt hrp)
    dsimp only [B];grind only
  obtain ⟨cl,cu⟩ := centered_bounds f R j c δ hr hc hd (fun h a b => model h a (by omega))
  dsimp only [centered] at cl cu
  rw [eq] at cl cu
  obtain ⟨lr,ur⟩ := model R (by omega) hn
  obtain ⟨ln,un⟩ := model n hn (by omega)
  obtain ⟨er,ER⟩ := scaled_endpoint_bound f R c δ hr lr ur
  obtain ⟨en,EN⟩ := scaled_endpoint_bound f n c δ (by omega) ln un
  have d0 := Rat.mul_le_mul_of_nonneg_left nr hd
  have diag := Rat.mul_nonneg bnn (Rat.le_of_lt np)
  have pre :
     -(B+2*δ)*recip R ≤ weighted f R j-2*c*(recip R-recip n) ∧
      weighted f R j-2*c*(recip R-recip n) ≤ (B+2*δ)*recip R := by
    dsimp only [B] at *;grind only
  have rNN := Rat.natCast_nonneg (a := R)
  have lower := Rat.mul_le_mul_of_nonneg_left pre.1 rNN
  have upper := Rat.mul_le_mul_of_nonneg_left pre.2 rNN
  have inv := inv_times R hr
  have nonneg := Rat.mul_nonneg (Rat.mul_nonneg hc rNN) (Rat.le_of_lt np)
  have simplifyRight (z : Rat) : (R : Rat)*(z*recip R)=z := by
    calc
      _ = z*(recip R*(R : Rat)) := by grind only
      _ = z := by rw [inv,Rat.mul_one]
  rw [simplifyRight] at lower upper
  have centerEq : (R : Rat)*(weighted f R j-2*c*(recip R-recip n)) =
      (R : Rat)*weighted f R j-2*c+2*c*(R : Rat)*recip n := by
    calc
      _ = (R : Rat)*weighted f R j-(R : Rat)*((2*c)*recip R)+2*c*(R : Rat)*recip n := by grind only
      _ = _ := by rw [simplifyRight]
  rw [centerEq] at lower upper
  dsimp only [B,j] at lower upper
  dsimp only;clear model;grind only

/-- The ordinary totient at h≥2 is the number of reduced residues below h.
Setting φ(1)=1 gives the usual summatory totient function. -/
def totient (h : Nat) : Nat := if h=1 then 1 else (CollinearShell.reduced h).length

def coefficient (n : Nat) : Rat := 3/(PackingLaw.piPartial (n+1))^2

/-- Classical arithmetic input in rational two-index form. The usual
summatory totient asymptotic and the convergence of the pi partial sums
give this statement uniformly for n,h above N. -/
def SummatoryDensity (γ : Nat → Rat) : Prop :=
  ∀ δ : Rat, 0<δ → ∃ N : Nat, ∀ n ≥ N, ∀ h ≥ N,
    -δ*(h : Rat)^2 ≤ summatory (fun t => (totient t : Rat)) h-γ n*(h : Rat)^2 ∧
    summatory (fun t => (totient t : Rat)) h-γ n*(h : Rat)^2 ≤ δ*(h : Rat)^2

def SummatoryTotientInput := SummatoryDensity coefficient

private theorem pi_lower (n : Nat) : 2 ≤ PackingLaw.piPartial (n+1) := by
  induction n with
  | zero => simp only [PackingLaw.piPartial,Rat.natCast_ofNat];grind
  | succ n ih =>
    have hv := inv_mono (a := 4*(n+1)+1) (b := 4*(n+1)+3) (by omega) (by omega)
    simp only [recip,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at hv
    simp only [PackingLaw.piPartial] at *
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    grind only

theorem coefficient_bounds (n : Nat) : 0≤coefficient n ∧ coefficient n≤1 := by
  have p := pi_lower n
  have pp : 0 < PackingLaw.piPartial (n+1) := by grind only
  have powpos := Rat.pow_pos (n := 2) pp
  have mul := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt pp)
  unfold coefficient
  constructor
  · rw [Rat.div_def];exact Rat.mul_nonneg (by grind only) (Rat.le_of_lt (Rat.inv_pos.mpr powpos))
  · apply Rat.le_of_mul_le_mul_right _ powpos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt powpos),Rat.one_mul]
    grind only

/-- Uniform R→∞, R/n→0, with a natural reciprocal test precision. -/
def UniformLimit (value : Nat→Nat→Rat) (target : Nat→Rat) : Prop :=
  ∀ k : Nat, 0<k → ∃ N M : Nat, 0<N ∧ 0<M ∧ ∀ R≥N, ∀ n, M*R≤n →
    -1 ≤ (k : Rat)*(value R n-target n) ∧ (k : Rat)*(value R n-target n) ≤ 1

def phiTail (R n : Nat) : Rat := (R : Rat)*weighted (fun t => (totient t : Rat)) R (n-R)

private theorem small_recip {k x : Nat} (hk : 0<k) (hx : 10*k ≤ x) :
    10*(k : Rat)*recip x ≤ 1 := by
  have pos := inv_positive x (by omega)
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hx) (Rat.le_of_lt pos)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at b
  rw [Rat.mul_comm (x : Rat),inv_times x (by omega)] at b
  exact b

private theorem small_ratio {k R n : Nat} (hk : 0<k) (hR : 0<R) (h : 10*k*R ≤ n) :
    10*(k : Rat)*(R : Rat)*recip n ≤ 1 := by
  have np : 0<n := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega : 0<10*k) hR) h
  have pos := inv_positive n np
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt pos)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at b
  rw [Rat.mul_comm (n : Rat),inv_times n np] at b
  exact b

theorem totient_tail_limit_general (γ : Nat→Rat) (bounds : ∀ n, 0≤γ n ∧ γ n≤1)
    (input : SummatoryDensity γ) :
    UniformLimit phiTail (fun n => 2*γ n) := by
  intro k hk
  let δ := recip (10*k)
  have dp : 0<δ := inv_positive _ (by omega)
  obtain ⟨N,h⟩ := input δ dp
  refine ⟨max N (10*k),10*k,by omega,by omega,?_⟩
  intro R hR n hn
  have rpos : 0<R := by omega
  have rle : R≤n := Nat.le_trans (by simpa using Nat.mul_le_mul_right R (show 1≤10*k by omega)) hn
  obtain ⟨cl,cu⟩ := bounds n
  obtain ⟨l,u⟩ := weighted_partial_summation _ R n (γ n) δ rpos rle cl (Rat.le_of_lt dp)
    (fun h' hlow _ => h n (by omega) h' (by omega))
  have s := small_recip hk (show 10*k≤R by omega)
  have t := small_ratio hk rpos hn
  have dEq := inv_times (10*k) (by omega)
  change δ*(((10*k : Nat) : Rat))=1 at dEq
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at dEq
  have kl := Rat.mul_le_mul_of_nonneg_left l (Rat.natCast_nonneg (a := k))
  have ku := Rat.mul_le_mul_of_nonneg_left u (Rat.natCast_nonneg (a := k))
  have rcor := Rat.mul_le_mul_of_nonneg_right cu (Rat.mul_nonneg
    (Rat.natCast_nonneg (a := k)) (Rat.le_of_lt (inv_positive R rpos)))
  have rr := Rat.mul_le_mul_of_nonneg_right cu (Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.natCast_nonneg (a := k)) (Rat.natCast_nonneg (a := R)))
    (Rat.le_of_lt (inv_positive n (by omega))))
  change -1 ≤ (k : Rat)*((R : Rat)*weighted _ R (n-R)-2*γ n) ∧ _
  unfold phiTail
  grind only

theorem totient_tail_limit (input : SummatoryTotientInput) :
    UniformLimit phiTail (fun n => 2*coefficient n) :=
  totient_tail_limit_general coefficient coefficient_bounds input

/-- Number of actual four-sets with primitive height R<h≤R+j. -/
def lightCount (n R : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => lightCount n R j+(CollinearEnumeration.enumeration n (R+j+1)).length

private theorem cancel_recip_pow (n k : Nat) (hn : 0<n) :
    (recip n)^k*(n : Rat)^k=1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    calc
      _ = ((recip n)^k*(n : Rat)^k)*(recip n*(n : Rat)) := by grind only
      _ = _ := by rw [ih,inv_times n hn];grind only

private theorem rat_eq_cancel {a b c : Rat} (hp : 0<c) (he : a*c=b*c) : a=b :=
  Rat.le_antisymm (Rat.le_of_mul_le_mul_right (show a*c≤b*c by rw [he];exact Rat.le_refl) hp)
    (Rat.le_of_mul_le_mul_right (show b*c≤a*c by rw [he];exact Rat.le_refl) hp)

private theorem light_count_step {n h : Nat} (hh : 2≤h) (hn : h≤n) :
    60*((CollinearEnumeration.enumeration n h).length : Rat)+CollinearShell.shellGap60 n h =
      7*(n : Rat)^5*((totient h : Rat)*(recip h)^3) := by
  have cnt := congrArg (fun z : Int => (z : Rat)) (CollinearEnumeration.enumeration_length (n := n) hh)
  change (((CollinearEnumeration.enumeration n h).length : Int) : Rat)=(CollinearShell.byDirection n h : Rat) at cnt
  rw [Rat.intCast_natCast] at cnt
  have hp := Rat.natCast_pos.mpr (show 0<h by omega)
  have hpow := Rat.pow_pos (n := 3) hp
  have inv := cancel_recip_pow h 3 (by omega)
  rw [cnt,CollinearShell.shellGap60,if_pos hn,totient,if_neg (by omega)]
  apply rat_eq_cancel hpow
  rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt hpow)]
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_natCast,Rat.intCast_ofNat]
  calc
    _ = 7*(n : Rat)^5*((CollinearShell.reduced h).length : Rat) := by grind only
    _ = 7*(n : Rat)^5*((CollinearShell.reduced h).length : Rat)*((recip h)^3*(h : Rat)^3) := by
         rw [inv,Rat.mul_one]
    _ = _ := by grind only

theorem count_identity (n R j : Nat) (hr : 0<R) (hn : R+j≤n) :
    60*(lightCount n R j : Rat)+CollinearShell.overHeights (CollinearShell.shellGap60 n) R j =
      7*(n : Rat)^5*weighted (fun t => (totient t : Rat)) R j := by
  induction j with
  | zero => simp [lightCount,CollinearShell.overHeights,weighted,Rat.mul_zero,Rat.add_zero]
  | succ j ih =>
    have hi := ih (by omega)
    have st := light_count_step (h := R+j+1) (n := n) (by omega) (by omega)
    simp only [lightCount,CollinearShell.overHeights,Rat.natCast_add,weighted] at *
    grind only

def normalizedCount (R n : Nat) : Rat := (R : Rat)*(lightCount n R (n-R) : Rat)*(recip n)^5

/-- The cumulative geometric error after normalizing by n⁵/R. -/
theorem normalized_count_error (n R : Nat) (hr : 0<R) (hn : R≤n) :
    let gap := 7*phiTail R n-60*normalizedCount R n
    0≤gap ∧ gap≤45*(R : Rat)*(((n/R).log2+1 : Nat) : Rat)*recip n := by
  let E := CollinearShell.overHeights (CollinearShell.shellGap60 n) R (n-R)
  have eq := count_identity n R (n-R) hr (by omega)
  change 60*(lightCount n R (n-R) : Rat)+E = _ at eq
  obtain ⟨lo,up⟩ := CollinearShell.summed_shell_error n R hr hn
  change 0≤E at lo
  change E≤_ at up
  have rpos := Rat.natCast_nonneg (a := R)
  have npos := inv_positive n (by omega)
  have ppos := Rat.pow_nonneg (n := 5) (Rat.le_of_lt npos)
  have sgn := Rat.mul_nonneg (Rat.mul_nonneg rpos lo) ppos
  have upper := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left up rpos) ppos
  have cancel := cancel_recip_pow n 5 (by omega)
  have value : 7*phiTail R n-60*normalizedCount R n=(R : Rat)*E*(recip n)^5 := by
    unfold phiTail normalizedCount
    calc
      _ = (R : Rat)*((7*(n : Rat)^5*weighted (fun t => (totient t : Rat)) R (n-R))-
              60*(lightCount n R (n-R) : Rat))*(recip n)^5 := by
        have ed := congrArg (fun z : Rat => z*(7*(R : Rat)*weighted (fun t => (totient t : Rat)) R (n-R))) cancel
        dsimp only at ed; grind only
      _ = _ := by rw [←eq];grind only
  have upId : (R : Rat)*((((n/R).log2+1 : Nat) : Rat)*(45*(n : Rat)^4))*(recip n)^5 =
      45*(R : Rat)*(((n/R).log2+1 : Nat) : Rat)*recip n := by
    calc
      _ = (45*(R : Rat)*(((n/R).log2+1 : Nat) : Rat)*recip n)*((recip n)^4*(n : Rat)^4) := by grind only
      _ = _ := by rw [cancel_recip_pow n 4 (by omega),Rat.mul_one]
  rw [upId] at upper
  dsimp only;rw [value];exact ⟨sgn,upper⟩

private theorem square_le_two_pow (m : Nat) (hm : 4≤m) : m*m ≤ 2^m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Nat.add_succ,Nat.pow_succ]
    calc
      _ ≤ (4+j)*(4+j)*2 := by
        change (4+j+1)*(4+j+1) ≤ _
        calc
          _ ≤ (4+j+1)*(4+j+1)+(j*j+6*j+7) := Nat.le_add_right _ _
          _ = _ := by grind only
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

private theorem log_loss (k R n : Nat) (hk : 0<k) (hr : 0<R) (hn : 2^(2*k+4)*R≤n) :
    (k : Rat)*(R : Rat)*(((n/R).log2+1 : Nat) : Rat)*recip n ≤ 1 := by
  let x := n/R
  let ℓ := x.log2
  have xlo : 2^(2*k+4) ≤ x := (Nat.le_div_iff_mul_le hr).mpr hn
  have xp := Nat.lt_of_lt_of_le (show 0<2^(2*k+4) from Nat.pow_pos (by decide)) xlo
  have lo : 2*k+4≤ℓ := (Nat.le_log2 (by omega : x≠0)).mpr xlo
  have a := square_le_two_pow ℓ (by omega)
  have b : 2^ℓ≤x := Nat.log2_self_le (by omega)
  have ll : k*(ℓ+1)≤x := by
    calc
      _ ≤ k*(2*ℓ) := Nat.mul_le_mul_left k (by omega)
      _ = (2*k)*ℓ := by ac_rfl
      _ ≤ ℓ*ℓ := Nat.mul_le_mul_right ℓ (by omega)
      _ ≤ x := Nat.le_trans a b
  have numer : k*R*(ℓ+1)≤n := by
    calc
      _ = (k*(ℓ+1))*R := by ac_rfl
      _ ≤ x*R := Nat.mul_le_mul_right R ll
      _ ≤ n := Nat.div_mul_le_self n R
  have np : 0<n := Nat.lt_of_lt_of_le (Nat.mul_pos (show 0<2^(2*k+4) from Nat.pow_pos (by decide)) hr) hn
  have rat := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr numer) (Rat.le_of_lt (inv_positive n np))
  simp only [Rat.natCast_mul] at rat
  rw [Rat.mul_comm (n : Rat),inv_times n np] at rat
  exact rat

private theorem constants (n : Nat) : 14*coefficient n=60*PackingLaw.collinearConstant n := by
  have pi := pi_lower n
  have pos := Rat.pow_pos (n := 2) (show 0<PackingLaw.piPartial (n+1) by grind only)
  unfold coefficient PackingLaw.collinearConstant
  let p := (PackingLaw.piPartial (n+1))^2
  change 14*(3/p)=60*(7/(10*p))
  have eq₁ : 3/p*p=3 := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have p₁ : 0<10*p := Rat.mul_pos (by grind only) pos
  have eq₂ : 7/(10*p)*(10*p)=7 := Rat.div_mul_cancel (Rat.ne_of_gt p₁)
  apply rat_eq_cancel p₁
  grind only

/-- The arithmetic constant in the count of actual light collinear
four-subsets. Uniform over cutoffs R→∞ with R=o(n). The classical
summatory totient theorem is the sole input to this implication. -/
theorem normalized_count_limit_general (γ C : Nat→Rat)
    (lim : UniformLimit phiTail (fun n => 2*γ n)) (rel : ∀ n, 14*γ n=60*C n) :
    UniformLimit normalizedCount C := by
  intro k hk
  obtain ⟨N,M,np,mp,h⟩ := lim k hk
  let M' := max M (2^(2*k+4))
  refine ⟨N,M',np,by dsimp [M'];omega,?_⟩
  intro R hR n hsize
  have hr : 0<R := by omega
  have hM := Nat.le_trans (Nat.mul_le_mul_right R (Nat.le_max_left _ _)) hsize
  have hpow := Nat.le_trans (Nat.mul_le_mul_right R (Nat.le_max_right _ _)) hsize
  have rle := Nat.le_trans (by simpa using Nat.mul_le_mul_right R mp) hM
  obtain ⟨ll,lu⟩ := h R hR n hM
  obtain ⟨gl,gu⟩ := normalized_count_error n R hr rle
  have logsmall := log_loss k R n hk hr hpow
  have km := Rat.natCast_nonneg (a := k)
  have kgl := Rat.mul_nonneg km gl
  have kgu := Rat.mul_le_mul_of_nonneg_left gu km
  have const := congrArg (fun z : Rat => (k : Rat)*z) (rel n)
  dsimp only at *
  grind only

theorem normalized_count_limit (input : SummatoryTotientInput) :
    UniformLimit normalizedCount PackingLaw.collinearConstant :=
  normalized_count_limit_general _ _ (totient_tail_limit input) constants

end NoFourCircle.TotientTail



namespace NoFourCircle.GcdDensity

open CollinearEnumeration (joinPairs mem_join nodup_join len_join)

def positive (n : Nat) : List Nat := List.range' 1 n

@[simp] private theorem mem_pos {n i : Nat} : i∈positive n ↔ 0<i ∧ i≤n := by
  simp [positive];omega

def residues (h : Nat) : List Nat := if h=1 then [1] else CollinearShell.reduced h

private theorem residue_len (h : Nat) : (residues h).length=TotientTail.totient h := by
  simp only [residues,TotientTail.totient];split <;> simp

private theorem residue_spec {h i : Nat} (hh : 0<h) :
    i∈residues h ↔ 0<i ∧ i≤h ∧ Nat.gcd i h=1 := by
  by_cases e : h=1
  · subst h;simp [residues];omega
  · simp [residues,e,CollinearShell.reduced]
    by_cases eq : i=h
    · subst i;simp [e]
    · omega

def triangle (n : Nat) := joinPairs (positive n) positive

def primitiveTriangle (n : Nat) := joinPairs (positive n) residues

def gcdKeys (n : Nat) := joinPairs (positive n) (fun d => primitiveTriangle (n/d))

def scaled : Nat × Nat × Nat → Nat × Nat
  | (d,h,i) => (d*h,d*i)

private theorem triangles_nodup (n : Nat) : (triangle n).Nodup :=
  nodup_join (List.nodup_range' 1) (fun _ _ => List.nodup_range' 1)

private theorem gcdKeys_nodup (n : Nat) : (gcdKeys n).Nodup := by
  apply nodup_join (List.nodup_range' 1)
  intro d _
  apply nodup_join (List.nodup_range' 1)
  intro h _
  unfold residues
  split
  · simp
  · exact (List.nodup_range' 1).filter _

private theorem gcdKeys_spec {n d h i : Nat} :
    (d,h,i)∈gcdKeys n ↔ 0<d ∧ d≤n ∧ 0<h ∧ h≤n/d ∧ 0<i ∧ i≤h ∧ Nat.gcd i h=1 := by
  simp only [gcdKeys,primitiveTriangle,mem_join,mem_pos]
  by_cases hp : 0<h
  · rw [residue_spec hp];grind only
  · grind only

private theorem scale_gcd {n d h i : Nat} (hv : (d,h,i)∈gcdKeys n) :
    Nat.gcd (scaled (d,h,i)).2 (scaled (d,h,i)).1=d := by
  obtain ⟨_,_,_,_,_,_,cop⟩ := gcdKeys_spec.mp hv
  simp only [scaled,Nat.gcd_mul_left,cop,Nat.mul_one]

private theorem scaled_nodup (n : Nat) : ((gcdKeys n).map scaled).Nodup := by
  apply List.pairwise_map.mpr;apply List.Pairwise.imp_of_mem (p := gcdKeys_nodup n)
  rintro ⟨d,h,i⟩ ⟨d',h',i'⟩ hv hv' neq eq
  have de := congrArg (fun v : Nat×Nat => Nat.gcd v.2 v.1) eq
  dsimp only at de;rw [scale_gcd hv,scale_gcd hv'] at de
  subst d';have dp := (gcdKeys_spec.mp hv).1
  have he := Nat.eq_of_mul_eq_mul_left dp (congrArg Prod.fst eq)
  have ie := Nat.eq_of_mul_eq_mul_left dp (congrArg Prod.snd eq)
  exact neq (by rw [he,ie])

private theorem mem_scaled {n h i : Nat} :
    (h,i)∈(gcdKeys n).map scaled ↔ (h,i)∈triangle n := by
  simp only [triangle,mem_join,mem_pos]
  constructor
  · intro hit;obtain ⟨⟨d,H,I⟩,hv,eq⟩ := List.mem_map.mp hit
    cases eq
    obtain ⟨dp,_,hP,hmax,iP,imax,_⟩ := gcdKeys_spec.mp hv
    exact ⟨⟨Nat.mul_pos dp hP,by simpa [scaled,Nat.mul_comm] using (Nat.le_div_iff_mul_le dp).mp hmax⟩,
      Nat.mul_pos dp iP,Nat.mul_le_mul_left d imax⟩
  · rintro ⟨⟨hp,hle⟩,ip,ile⟩
    let d := Nat.gcd i h
    have dp : 0<d := Nat.gcd_pos_of_pos_left _ ip
    have hi : i/d*d=i := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have hh : h/d*d=h := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    have hg : Nat.gcd (i/d) (h/d)=1 := Nat.gcd_div_gcd_div_gcd_of_pos_left ip
    have dle : d≤n := Nat.le_trans (Nat.le_of_dvd hp (Nat.gcd_dvd_right ..)) hle
    refine List.mem_map.mpr ⟨(d,h/d,i/d),gcdKeys_spec.mpr ⟨dp,dle,Nat.div_gcd_pos_of_pos_right i hp,
      (Nat.le_div_iff_mul_le dp).mpr (by omega),Nat.div_gcd_pos_of_pos_left h ip,
      Nat.div_le_div_right ile,hg⟩,?_⟩
    exact Prod.ext (by change d*(h/d)=h;rw [Nat.mul_comm,hh]) (by change d*(i/d)=i;rw [Nat.mul_comm,hi])

/-- Exact finite gcd-stratification of all pairs 1≤i≤h≤n. -/
theorem gcd_partition (n : Nat) :
    ((positive n).map (fun d => (primitiveTriangle (n/d)).length)).sum=(triangle n).length := by
  rw [←len_join];change (gcdKeys n).length=_
  have eq := fun p : Nat×Nat => @mem_scaled n p.1 p.2
  apply Nat.le_antisymm
  · simpa only [List.length_map] using
      LightTrapezoid.pairwise_capacity _ (triangle n) (scaled_nodup n) (fun p h => (eq p).mp h)
  · simpa only [List.length_map] using
      LightTrapezoid.pairwise_capacity _ ((gcdKeys n).map scaled) (triangles_nodup n) (fun p h => (eq p).mpr h)

private theorem positive_succ (n : Nat) : positive (n+1)=positive n++[n+1] := by
  simpa [positive,Nat.add_comm] using List.range'_1_concat (s := 1) (n := n)

theorem triangle_card (n : Nat) : 2*(triangle n).length=n*(n+1) := by
  induction n with
  | zero => simp [triangle,joinPairs,positive]
  | succ n ih =>
    rw [triangle,len_join,positive_succ,List.map_append,List.sum_append_nat]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [←len_join]
    have H : (positive (n+1)).length=n+1 := List.length_range'
    rw [H]
    change 2*((triangle n).length+(n+1))=_
    rw [Nat.mul_add,ih]
    grind only

theorem primitive_card (n : Nat) :
    ((primitiveTriangle n).length : Rat)=TotientTail.summatory (fun t => (TotientTail.totient t : Rat)) n := by
  induction n with
  | zero => simp [primitiveTriangle,joinPairs,positive,TotientTail.summatory,CollinearShell.overHeights]
  | succ n ih =>
    rw [primitiveTriangle,len_join,positive_succ,List.map_append,List.sum_append_nat]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [←len_join,residue_len]
    change (((primitiveTriangle n).length+TotientTail.totient (n+1) : Nat) : Rat)=_
    rw [Rat.natCast_add,ih];simp [TotientTail.summatory,CollinearShell.overHeights]


open TotientTail (recip inv_times inv_positive inv_step inv_mono coefficient)
open CollinearShell (overHeights split_heights)

/-- Finite Basel sums; both cutoffs in the Basel identity are independent. -/
def zetaTwo (n : Nat) := overHeights (fun d => (recip d)^2) 0 n

private def zetaFit (γ : Nat→Rat) : Prop := ∀ δ : Rat, 0<δ → ∃ N : Nat, ∀ n≥N, ∀ k≥N,
  -δ ≤ γ n*zetaTwo k-1/2 ∧ γ n*zetaTwo k-1/2 ≤ δ

def BaselInput := zetaFit coefficient

def phi (x : Nat) : Rat := ((primitiveTriangle x).length : Rat)

private theorem crude (x : Nat) : 0≤phi x ∧ phi x≤(x : Rat)^2 := by
  have live : (primitiveTriangle x).Nodup := by
    apply nodup_join (List.nodup_range' 1)
    intro h _;unfold residues;split
    · simp
    · exact (List.nodup_range' 1).filter _
  have incl : ∀ p ∈ primitiveTriangle x, p∈triangle x := by
    rintro ⟨h,i⟩ hp
    obtain ⟨hmem,imem⟩ := mem_join.mp hp
    obtain ⟨ip,ih,_⟩ := (residue_spec (mem_pos.mp hmem).1).mp imem
    exact mem_join.mpr ⟨hmem,mem_pos.mpr ⟨ip,ih⟩⟩
  have sz := LightTrapezoid.pairwise_capacity _ _ live incl
  have r := Rat.natCast_le_natCast.mpr sz
  have tri := congrArg (fun z : Nat => (z : Rat)) (triangle_card x)
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at tri
  constructor
  · exact Rat.natCast_nonneg
  · cases x with
    | zero => decide
    | succ x =>
      have pos : (1 : Rat) ≤ ((x+1 : Nat) : Rat) := by simpa only [Rat.natCast_ofNat] using (Rat.natCast_le_natCast.mpr (show 1≤x+1 by omega))
      have s := Rat.mul_le_mul_of_nonneg_right pos (Rat.natCast_nonneg (a := x+1))
      unfold phi;grind only

private theorem convolution (x : Nat) :
    2*overHeights (fun d => phi (x/d)) 0 x=(x : Rat)*((x : Rat)+1) := by
  have bridge (m : Nat) : overHeights (fun d => phi (x/d)) 0 m =
      (((positive m).map (fun d => (primitiveTriangle (x/d)).length)).sum : Nat) := by
    induction m with
    | zero => simp [positive,overHeights]
    | succ m ih =>
      rw [overHeights,ih,positive_succ,List.map_append,List.sum_append_nat]
      simp [phi,Rat.natCast_add]
  rw [bridge,gcd_partition]
  simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using
    congrArg (fun z : Nat => (z : Rat)) (triangle_card x)

private theorem recip_tail (K j : Nat) (hp : 1≤K) :
    overHeights (fun d => (recip d)^2) K j ≤ recip K-recip (K+j) := by
  induction j with
  | zero => simp only [overHeights,Nat.add_zero];grind only
  | succ j ih =>
    have a := inv_step (K+j) (by omega)
    have b := inv_mono (a := K+j) (b := K+j+1) (by omega) (by omega)
    have c := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt (inv_positive (K+j+1) (by omega)))
    rw [overHeights];grind only

private theorem recip_small (K : Nat) (hp : 2≤K) :
    overHeights (fun d => (recip d)^2) 1 (K-1) ≤ 3/4 := by
  have e : K-1 = 1+(K-2) := by omega
  rw [e,split_heights]
  have a := recip_tail 2 (K-2) (by omega)
  have b := inv_positive (2+(K-2)) (by omega)
  have c : overHeights (fun d => (recip d)^2) 1 1 = 1/4 := by simp only [overHeights,recip];grind
  have d : recip 2=1/2 := by simp [recip]
  rw [c];change 1/4+overHeights _ 2 _ ≤ _;grind only

private theorem floor_bounds (x d : Nat) (dp : 0<d) :
    ((x/d : Nat) : Rat) ≤ (x : Rat)*recip d ∧
    (x : Rat)*recip d ≤ ((x/d : Nat) : Rat)+1 := by
  have hd := inv_times d dp
  have hp := Rat.le_of_lt (inv_positive d dp)
  have lo := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self x d)
  have hi := Rat.natCast_le_natCast.mpr (show x≤(x/d+1)*d by
    have a := Nat.mod_add_div x d;have b := Nat.mod_lt x dp
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (x/d) d];omega)
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at lo hi
  have L := Rat.mul_le_mul_of_nonneg_right lo hp
  have U := Rat.mul_le_mul_of_nonneg_right hi hp
  have cancel (a : Rat) : a*(d : Rat)*recip d=a := by
    calc _ = a*(recip d*(d : Rat)) := by grind only
         _ = a := by rw [hd,Rat.mul_one]
  rw [cancel] at L U;exact ⟨L,U⟩

private theorem arch (r : Rat) : ∃ k : Nat, r ≤ (k : Rat) := by
  let k := (r.floor+1).toNat
  have w : r.floor < (k : Int) := by dsimp [k];omega
  exact ⟨k,Rat.le_of_lt (Rat.floor_lt_iff.mp w)⟩

private def band (z e : Rat) : Prop := -e≤z ∧ z≤e

private theorem band_big {z e e' : Rat} (h : band z e) (h' : e≤e') : band z e' := by
  unfold band at *;grind only

private theorem sum_bands (f : Nat→Rat) (R j : Nat) (a b : Rat)
    (h : ∀ i, R<i → i≤R+j → band (f i) (a*(recip i)^2+b)) :
    band (overHeights f R j)
      (a*overHeights (fun d => (recip d)^2) R j+(j : Rat)*b) := by
  induction j with
  | zero => simp only [overHeights,Rat.natCast_ofNat,band];grind only
  | succ j ih =>
    have one := h (R+j+1) (by omega) (by omega)
    have many := ih (by intro i hi hj;exact h i hi (by omega))
    simp only [overHeights,band,Rat.natCast_add,Rat.natCast_ofNat] at *
    grind only

private def difference (x : Nat) (c : Rat) (d : Nat) :=
  phi (x/d)-c*((x : Rat)*recip d)^2

private theorem global_difference (x d : Nat) (c : Rat) (dp : 0<d) (hc : 0≤c ∧ c≤1) :
    band (difference x c d) ((x : Rat)^2*(recip d)^2) := by
  have H := crude (x/d)
  have a := (floor_bounds x d dp).1
  have p := Rat.natCast_nonneg (a := x/d)
  have q := Rat.mul_nonneg (Rat.natCast_nonneg (a := x)) (Rat.le_of_lt (inv_positive d dp))
  have sq := Rat.mul_le_mul_of_nonneg_right a p
  have sq' := Rat.mul_le_mul_of_nonneg_left a q
  have rn := Rat.pow_nonneg q (n := 2)
  have l := Rat.mul_nonneg hc.1 rn
  have u := Rat.mul_le_mul_of_nonneg_right hc.2 rn
  unfold difference band;grind only

private theorem local_difference (x d : Nat) (c b : Rat) (dp : 0<d) (hc : 0≤c ∧ c≤1) (bp : 0≤b)
    (hx : band (phi (x/d)-c*((x/d : Nat) : Rat)^2) (b*((x/d : Nat) : Rat)^2)) :
    band (difference x c d) (b*(x : Rat)^2*(recip d)^2+2*(x : Rat)) := by
  let q : Rat := ((x/d : Nat) : Rat)
  let t : Rat := (x : Rat)*recip d
  obtain ⟨qt,tq⟩ := floor_bounds x d dp
  change q≤t at qt;change t≤q+1 at tq
  have qp : 0≤q := Rat.natCast_nonneg
  have tp : 0≤t := Rat.le_trans qp qt
  have rq := Rat.natCast_le_natCast.mpr (Nat.div_le_self x d)
  have ti := inv_mono (a := 1) (b := d) (by decide) dp
  have I : recip 1=1 := by simpa only [Rat.natCast_ofNat,Rat.mul_one] using inv_times 1 (by decide)
  rw [I] at ti
  have tx : t≤(x : Rat) := by
    have T := Rat.mul_le_mul_of_nonneg_left ti (Rat.natCast_nonneg (a := x))
    simpa [t,Rat.mul_one] using T
  have d0 : 0≤t*t-q*q := by
    have T := Rat.mul_le_mul_of_nonneg_right qt qp;have U := Rat.mul_le_mul_of_nonneg_left qt tp
    grind only
  have d1 : t*t-q*q≤2*(x : Rat) := by
    have uq : t+q≤2*(x : Rat) := by change q≤(x : Rat) at rq;grind only
    have p : 0≤t+q := Rat.add_nonneg tp qp
    have sz := Rat.mul_le_mul_of_nonneg_right (show t-q≤1 by grind only) p
    grind only
  have bdiff := Rat.mul_nonneg bp d0
  have cdiff := Rat.mul_nonneg hc.1 d0
  have cup := Rat.mul_le_mul_of_nonneg_right hc.2 d0
  change band (phi (x/d)-c*q^2) (b*q^2) at hx
  change band (phi (x/d)-c*t^2) _
  have eq : (x : Rat)^2*(recip d)^2=t*t := by dsimp [t];grind only
  unfold band at *;grind only

private theorem difference_sum (x : Nat) (c : Rat) (j : Nat) :
    overHeights (difference x c) 0 j =
    overHeights (fun d => phi (x/d)) 0 j-c*(x : Rat)^2*zetaTwo j := by
  induction j with
  | zero => simp only [overHeights,zetaTwo];grind only
  | succ j ih =>
    simp only [zetaTwo] at ih ⊢
    rw [overHeights,ih];simp only [overHeights,difference];grind only

/-- Uniform two-variable envelope for the summatory totient remainder. -/
private def eventual (γ : Nat→Rat) (b : Rat) : Prop := ∃ N : Nat, ∀ n≥N, ∀ h≥N,
    band (phi h-γ n*(h : Rat)^2) (b*(h : Rat)^2)

private theorem initial (γ : Nat→Rat) (bounds : ∀ n, 0≤γ n ∧ γ n≤1) : eventual γ 1 := by
  refine ⟨0,?_⟩
  intro n _ h _;unfold band
  have P := crude h
  have C := bounds n
  have cp := Rat.mul_nonneg C.1 (Rat.pow_nonneg (Rat.natCast_nonneg (a := h)) (n := 2))
  have cu := Rat.mul_le_mul_of_nonneg_right C.2 (Rat.pow_nonneg (Rat.natCast_nonneg (a := h)) (n := 2))
  grind only

private theorem finite_step (x K B : Nat) (b c δ : Rat)
    (k2 : 2≤K) (kx : K≤x) (old : K*B≤x) (bp : 0≤b) (hc : 0≤c ∧ c≤1)
    (base : band (c*zetaTwo x-1/2) δ)
    (prev : ∀ q≥B, band (phi q-c*(q : Rat)^2) (b*(q : Rat)^2)) :
    band (phi x-c*(x : Rat)^2)
      ((3*b/4+recip K+δ)*(x : Rat)^2+(2*(K : Rat)+1)*(x : Rat)) := by
  have xP := Rat.natCast_nonneg (a := x)
  have xS := Rat.pow_nonneg xP (n := 2)
  have kP := Rat.natCast_nonneg (a := K)
  have lo := sum_bands (difference x c) 1 (K-1) (b*(x : Rat)^2) (2*(x : Rat)) (by
    intro i hi im
    have ik : i≤K := by omega
    have iq : B≤x/i := (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_trans
      (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right B ik) old)
    exact local_difference x i c b (by omega) hc bp (prev _ iq))
  have hi := sum_bands (difference x c) K (x-K) ((x : Rat)^2) 0 (by
    intro i ip _;simpa only [Rat.add_zero] using global_difference x i c (by omega) hc)
  have slo := Rat.mul_le_mul_of_nonneg_left (recip_small K k2) (Rat.mul_nonneg bp xS)
  have shi := recip_tail K (x-K) (by omega)
  have rpos := inv_positive (K+(x-K)) (by omega)
  have shi' := Rat.mul_le_mul_of_nonneg_left (show
    overHeights (fun d => (recip d)^2) K (x-K) ≤ recip K by grind only) xS
  have nle := Rat.natCast_le_natCast.mpr (Nat.sub_le K 1)
  have diffK := Rat.mul_le_mul_of_nonneg_right nle xP
  have baseL := Rat.mul_le_mul_of_nonneg_right base.1 xS
  have baseU := Rat.mul_le_mul_of_nonneg_right base.2 xS
  have one : overHeights (difference x c) 0 1 = phi x-c*(x : Rat)^2 := by
    have I : recip 1=1 := by simpa only [Rat.natCast_ofNat,Rat.mul_one] using inv_times 1 (by decide)
    simp only [overHeights,Nat.zero_add,difference,Nat.div_one,I,Rat.mul_one,Rat.zero_add]
  have combine := difference_sum x c x
  have join : overHeights (difference x c) 0 x =
      overHeights (difference x c) 0 1 + overHeights (difference x c) 1 (K-1) +
      overHeights (difference x c) K (x-K) := by
    have h₁ := split_heights (difference x c) 0 1 (K-1)
    have h₂ := split_heights (difference x c) 0 K (x-K)
    simp only [Nat.zero_add] at h₁ h₂
    rw [show 1+(K-1)=K by omega] at h₁
    rw [show K+(x-K)=x by omega] at h₂
    rw [h₂,h₁]
  rw [join,one] at combine
  have glob := convolution x
  have half := congrArg (fun u : Rat => u*(x : Rat)^2)
    (Rat.div_mul_cancel (a := 1) (b := 2) (by decide))
  clear base prev join one shi rpos kP hc bp
  unfold band at *;grind only

private theorem small_inv (e : Rat) (ep : 0<e) : ∃ K : Nat, ∀ j≥K, recip j ≤ e := by
  obtain ⟨k,h⟩ := arch (1/e)
  refine ⟨k+1,?_⟩
  intro j hj
  have hp := inv_positive j (by omega)
  have he := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt ep)
  have cj := Rat.natCast_le_natCast.mpr (show k≤j by omega)
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h cj) (Rat.le_of_lt ep)
  rw [he] at b
  have u := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt hp)
  have C : (j : Rat)*e*recip j=e := by
    calc _ = e*(recip j*(j : Rat)) := by grind only
         _ = e := by rw [inv_times j (by omega),Rat.mul_one]
  rw [C] at u;grind only

private theorem improvement (γ : Nat→Rat) (bounds : ∀ n, 0≤γ n ∧ γ n≤1) (HB : zetaFit γ) (b ε : Rat) (bp : 0≤b) (ep : 0<ε)
    (H : eventual γ b) : eventual γ (3*b/4+ε) := by
  have ep' : 0<ε/4 := by rw [Rat.div_def];exact Rat.mul_pos ep (Rat.inv_pos.mpr (by decide))
  obtain ⟨B,hB⟩ := H
  obtain ⟨D,hD⟩ := HB (ε/4) ep'
  obtain ⟨L,hL⟩ := small_inv (ε/4) ep'
  let K := max 2 L
  have k2 : 2≤K := Nat.le_max_left ..
  have ke := hL K (Nat.le_max_right ..)
  obtain ⟨M,hM⟩ := arch ((2*(K : Rat)+1)/(ε/4))
  let N := B+D+K+K*B+M
  refine ⟨N,?_⟩
  intro n hn x hx
  have nn : B≤n := by dsimp [N] at hn;omega
  have nd : D≤n := by dsimp [N] at hn;omega
  have xd : D≤x := by dsimp [N] at hx;omega
  have kx : K≤x := by dsimp [N] at hx;omega
  have old : K*B≤x := by dsimp [N] at hx;omega
  have xm : M≤x := by dsimp [N] at hx;omega
  have got := finite_step x K B b (γ n) (ε/4) k2 kx old bp
    (bounds n) (hD n nd x xd) (hB n nn)
  apply band_big got
  have A := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hM (Rat.natCast_le_natCast.mpr xm)) (Rat.le_of_lt ep')
  rw [Rat.div_mul_cancel (Rat.ne_of_gt ep')] at A
  have X := Rat.mul_le_mul_of_nonneg_right A (Rat.natCast_nonneg (a := x))
  have L' := Rat.mul_le_mul_of_nonneg_right ke (Rat.pow_nonneg (Rat.natCast_nonneg (a := x)) (n := 2))
  have spare := Rat.mul_nonneg (Rat.le_of_lt ep') (Rat.pow_nonneg (Rat.natCast_nonneg (a := x)) (n := 2))
  have four := congrArg (fun u : Rat => u*(x : Rat)^2)
    (Rat.div_mul_cancel (a := ε) (b := 4) (by decide))
  clear hB hD hL got hM A
  grind only

private theorem envelopes (γ : Nat→Rat) (bounds : ∀ n, 0≤γ n ∧ γ n≤1) (HB : zetaFit γ) (j : Nat) : eventual γ (4*recip (j+4)) := by
  induction j with
  | zero =>
    have v := inv_times 4 (by decide)
    have e : 4*recip (0+4)=1 := by simpa only [Rat.natCast_ofNat,Rat.mul_comm] using v
    rw [e];exact initial γ bounds
  | succ j ih =>
    let a := j+4
    let t := j+5
    let u := 4*recip a
    let v := 4*recip t
    have hp : 0<a := by dsimp [a];omega
    have tp : 0<t := by dsimp [t];omega
    have un : 0≤u := Rat.le_of_lt (Rat.mul_pos (by decide) (inv_positive a hp))
    have atp := Rat.mul_pos (Rat.natCast_pos.mpr hp) (Rat.natCast_pos.mpr tp)
    have l : 3*u*((a : Rat)*(t : Rat))=12*(t : Rat) := by
      calc _ = 12*(recip a*(a : Rat))*(t : Rat) := by dsimp [u];grind only
           _ = _ := by rw [inv_times a hp];grind only
    have r : 4*v*((a : Rat)*(t : Rat))=16*(a : Rat) := by
      calc _ = 16*(recip t*(t : Rat))*(a : Rat) := by dsimp [v];grind only
           _ = _ := by rw [inv_times t tp];grind only
    have q : 12*(t : Rat)<16*(a : Rat) := by
      simp only [a,t,Rat.natCast_add,Rat.natCast_ofNat]
      have jn := Rat.natCast_nonneg (a := j);grind only
    have uv : 3*u < 4*v := (Rat.mul_lt_mul_right atp).mp (by rw [l,r];exact q)
    have uv' : 3*u/4 < v := (Rat.div_lt_iff (by decide)).mpr (by grind only)
    have got := improvement γ bounds HB u (v-3*u/4) un (by grind only) ih
    have alg : 3*u/4+(v-3*u/4)=v := by grind only
    rw [alg] at got
    exact got

/-- The finite gcd partition and a strict contraction prove the density of
actual coprime lattice pairs. The analytic identification of the sum of
inverse squares with the Gregory pi constant is the only hypothesis. -/
private theorem summatory_of_fit (γ : Nat→Rat) (bounds : ∀ n, 0≤γ n ∧ γ n≤1) (HB : zetaFit γ) : TotientTail.SummatoryDensity γ := by
  intro δ dp
  have ep : 0<δ/4 := by rw [Rat.div_def];exact Rat.mul_pos dp (Rat.inv_pos.mpr (by decide))
  obtain ⟨k,hk⟩ := small_inv (δ/4) ep
  obtain ⟨N,H⟩ := envelopes γ bounds HB k
  refine ⟨N,?_⟩
  intro n nn h hn
  have small := hk (k+4) (by omega)
  have cancel := Rat.div_mul_cancel (a := δ) (b := 4) (by decide)
  have ls : 4*recip (k+4) ≤ δ := by grind only
  have bd := band_big (H n nn h hn) (Rat.mul_le_mul_of_nonneg_right ls
    (Rat.pow_nonneg (Rat.natCast_nonneg (a := h)) (n := 2)))
  unfold band phi at bd
  rw [primitive_card] at bd
  grind only

theorem summatory_of_basel (HB : BaselInput) : TotientTail.SummatoryTotientInput :=
  summatory_of_fit _ TotientTail.coefficient_bounds HB

theorem geometric_limit_of_basel (HB : BaselInput) :
    TotientTail.UniformLimit TotientTail.normalizedCount PackingLaw.collinearConstant :=
  TotientTail.normalized_count_limit (summatory_of_basel HB)


/-- A purely rational approximation to 1/(2 ζ(2)). -/
def inverseZeta (n : Nat) : Rat := 1/(2*zetaTwo (n+1))

private theorem zeta_mono {k x : Nat} (h : k≤x) : zetaTwo k≤zetaTwo x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih =>
    have P := Rat.pow_nonneg (Rat.le_of_lt (inv_positive (k+j+1) (by omega))) (n := 2)
    change zetaTwo k≤zetaTwo (k+j)+(recip (0+(k+j)+1))^2
    rw [Nat.zero_add];grind only

private theorem zeta_gap (k x : Nat) (hp : 0<k) (h : k≤x) :
    zetaTwo x-zetaTwo k≤recip k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have H := recip_tail k j hp
  have P := inv_positive (k+j) (by omega)
  have S := split_heights (fun d => (recip d)^2) 0 k j
  simp only [Nat.zero_add] at S
  unfold zetaTwo;grind only

private theorem zeta_one : zetaTwo 1=1 := by
  have I : recip 1=1 := by simpa only [Rat.natCast_ofNat,Rat.mul_one] using inv_times 1 (by decide)
  simp only [zetaTwo,overHeights,Nat.zero_add,I,Rat.zero_add];grind only

private theorem zeta_bounds (n : Nat) : 0≤inverseZeta n ∧ inverseZeta n≤1 := by
  have lo := zeta_mono (k := 1) (x := n+1) (by omega)
  rw [zeta_one] at lo
  have zp : 0<2*zetaTwo (n+1) := by grind only
  have up : 0<inverseZeta n := by
    unfold inverseZeta;rw [Rat.div_def,Rat.one_mul];exact Rat.inv_pos.mpr zp
  have id : inverseZeta n*(2*zetaTwo (n+1))=1 := Rat.div_mul_cancel (Rat.ne_of_gt zp)
  have H := Rat.mul_le_mul_of_nonneg_left (show 1≤2*zetaTwo (n+1) by grind only) (Rat.le_of_lt up)
  exact ⟨Rat.le_of_lt up,by grind only⟩

private theorem inverse_fit : zetaFit inverseZeta := by
  intro δ dp
  obtain ⟨K,h⟩ := small_inv δ dp
  refine ⟨K+1,?_⟩;intro n hn k hk
  have kp : 0<k := by omega
  have np : 0<n+1 := by omega
  have rk := h k (by omega)
  have rn := h (n+1) (by omega)
  have D : band (zetaTwo k-zetaTwo (n+1)) δ := by
    unfold band;by_cases e : k≤n+1
    · have A := zeta_mono e;have B := zeta_gap _ _ kp e;grind only
    · have e' : n+1≤k := by omega
      have A := zeta_mono e';have B := zeta_gap _ _ np e';grind only
  obtain ⟨lo,up⟩ := zeta_bounds n
  have id : inverseZeta n*(2*zetaTwo (n+1))=1 := by
    apply Rat.div_mul_cancel;intro eq
    have zm := zeta_mono (k := 1) (x := n+1) (by omega)
    rw [zeta_one] at zm;grind only
  have l := Rat.mul_le_mul_of_nonneg_left D.1 lo
  have u := Rat.mul_le_mul_of_nonneg_left D.2 lo
  have bound := Rat.mul_le_mul_of_nonneg_right up (Rat.le_of_lt dp)
  have half := Rat.div_mul_cancel (a := 1) (b := 2) (by decide)
  grind only

/-- Unconditional density of primitive pairs in the triangular grid. -/
theorem summatory_inverse_zeta : TotientTail.SummatoryDensity inverseZeta :=
  summatory_of_fit _ zeta_bounds inverse_fit

/-- Uniform primitive-height tail R Σ_{R<h≤n} φ(h)/h³ → 1/ζ(2). -/
theorem phi_tail_inverse_zeta :
    TotientTail.UniformLimit TotientTail.phiTail (fun n => 2*inverseZeta n) :=
  TotientTail.totient_tail_limit_general _ zeta_bounds summatory_inverse_zeta

/-- Unconditional count of actual grid four-sets: R N₄/n⁵ → 7/(60 ζ(2)).
The target at index n uses the finite inverse-square sum through n+1. -/
theorem geometric_limit_inverse_zeta :
    TotientTail.UniformLimit TotientTail.normalizedCount (fun n => 14*inverseZeta n/60) := by
  apply TotientTail.normalized_count_limit_general _ _ phi_tail_inverse_zeta
  intro n
  have q := Rat.div_mul_cancel (a := 14*inverseZeta n) (b := 60) (by decide)
  grind only

end NoFourCircle.GcdDensity


namespace NoFourCircle
/-! ## The horizontal constraints before deletion (Section 7) -/

def RowCapThree (P : GridPoint → Prop) : Prop :=
  ∀ y a b c d : Nat, a<b → b<c → c<d →
    P ⟨a,y⟩ → P ⟨b,y⟩ → P ⟨c,y⟩ → P ⟨d,y⟩ → False

def UniqueHorizontalAxes (P : GridPoint → Prop) : Prop :=
  ∀ y z a b c d : Nat, y<z → a<b → c<d →
    P ⟨a,y⟩ → P ⟨b,y⟩ → P ⟨c,z⟩ → P ⟨d,z⟩ → a+b ≠ c+d

/-- Three matchings with at most one point per row in each color class
cannot contribute a fourth distinct site to any row. -/
theorem rowCapThree_of_three_colors (P : GridPoint → Prop) (color : GridPoint → Fin 3)
    (one : ∀ y a b : Nat, a<b → P ⟨a,y⟩ → P ⟨b,y⟩ → color ⟨a,y⟩ ≠ color ⟨b,y⟩) :
    RowCapThree P := by
  intro y a b c d hab hbc hcd ha hb hc hd
  have h1 := one y a b hab ha hb
  have h2 := one y a c (by omega) ha hc
  have h3 := one y a d (by omega) ha hd
  have h4 := one y b c hbc hb hc
  have h5 := one y b d (by omega) hb hd
  have h6 := one y c d hcd hc hd
  omega

private theorem smallRow_from_cap {n y : Nat} (xs : List Nat) (hs : xs.Sublist (List.range n))
    (P : GridPoint → Prop) (covered : ∀ a ∈ xs, P ⟨(a:Int),(y:Int)⟩)
    (boundRow : RowCapThree P) :
    ∃ r : SmallRow n, r.columns = xs := by
  have bound : ∀ a ∈ xs, a < n := fun _ h => List.mem_range.mp (hs.subset h)
  have ordered : xs.Pairwise (· < ·) := List.pairwise_lt_range.sublist hs
  cases xs with
  | nil => exact ⟨.empty, rfl⟩
  | cons a xs =>
    cases xs with
    | nil => exact ⟨.one ⟨a, bound a (by simp)⟩, rfl⟩
    | cons b xs =>
      cases xs with
      | nil =>
        exact ⟨.two ⟨a, bound a (by simp)⟩ ⟨b, bound b (by simp)⟩
          (next_lt_in_row ordered), rfl⟩
      | cons c xs =>
        cases xs with
        | nil =>
          exact ⟨.three ⟨a, bound a (by simp)⟩ ⟨b, bound b (by simp)⟩
            ⟨c, bound c (by simp)⟩ (next_lt_in_row ordered)
            (next_lt_in_row (List.pairwise_cons.mp ordered).2), rfl⟩
        | cons d rest =>
          have hab : a < b := next_lt_in_row ordered
          have tail₁ := (List.pairwise_cons.mp ordered).2
          have hbc : b < c := next_lt_in_row tail₁
          have hcd : c < d := next_lt_in_row (List.pairwise_cons.mp tail₁).2
          exact False.elim (boundRow y a b c d hab hbc hcd (covered _ (by simp))
            (covered _ (by simp)) (covered _ (by simp)) (covered _ (by simp)))

private theorem rows_under_cap {n : Nat} (P : GridPoint → Prop)
    (legal : RowCapThree P)
    (m y : Nat) (X : List GridPoint) (hX : X.Sublist (gridRowsFrom n y m))
    (inside : ∀ p ∈ X, P p) :
    ∃ rs : List (SmallRow n), rs.length = m ∧ RowsContained P y rs ∧
      rowPointsCount rs = X.length := by
  induction m generalizing y X with
  | zero =>
    change X.Sublist [] at hX
    cases hX
    exact ⟨[], rfl, True.intro, rfl⟩
  | succ m ih =>
    let point := fun (x : Nat) => (⟨(x : Int), (y : Int)⟩ : GridPoint)
    change X.Sublist ((List.range n).map point ++ gridRowsFrom n (y+1) m) at hX
    obtain ⟨U,V,hU,hV,eX⟩ := splitSelection _ _ hX
    obtain ⟨xs,hxs,eU⟩ := pullMappedSelection point (List.range n) hU
    have hc : ∀ a ∈ xs, P (point a) := by
      intro a ha
      apply inside
      rw [eX, eU]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
    obtain ⟨r,er⟩ := smallRow_from_cap (y := y) xs hxs P hc legal
    obtain ⟨rs,elen,hcover,ecount⟩ := ih (y+1) V hV (fun p hp =>
      inside p (eX ▸ List.mem_append_right U hp))
    refine ⟨r::rs, by simp [elen], ⟨?_, hcover⟩, ?_⟩
    · intro a ha
      exact hc a (er ▸ ha)
    · change r.columns.length + rowPointsCount rs = X.length
      simp [eX,eU,er,ecount]

private theorem chord_distinct_from_axes {n : Nat} (P : GridPoint → Prop)
    (axes : UniqueHorizontalAxes P)
    (y : Nat) (rs : List (SmallRow n)) (covered : RowsContained P y rs) :
    (rowChordSums rs).Nodup := by
  induction rs generalizing y with
  | nil => simp [rowChordSums]
  | cons r rs ih =>
    change (∀ a ∈ r.columns, _) ∧ _ at covered
    change (r.sums ++ rowChordSums rs).Nodup
    apply row_append_nodup _ _ (SmallRow.internal_nodup _) (ih (y+1) covered.2)
    intro t ht hh
    obtain ⟨a,b,hab,ha,hb,e⟩ := SmallRow.sum_pair r ht
    obtain ⟨z,c,d,hz,hcd,hc,hd,e'⟩ := row_chord_witness P (y+1) rs covered.2 hh
    exact axes y z a b c d (by omega) hab hcd (covered.1 _ ha) (covered.1 _ hb) hc hd (by omega)

private theorem chord_budget_from_axes {n : Nat} (P : GridPoint → Prop)
    (axes : UniqueHorizontalAxes P)
    (y : Nat) (rs : List (SmallRow n)) (covered : RowsContained P y rs) :
    (rowChordSums rs).length ≤ 2*n-3 := by
  rw [← row_labels_length (2*n-3)]
  apply row_capacity _ _ (chord_distinct_from_axes P axes y rs covered)
  intro s hs
  obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨a,b,hab,ha,hb,he⟩ := SmallRow.sum_pair r hm
  have hbn := SmallRow.column_lt r hb
  apply row_mem_labels <;> omega

/-- Applies directly to the raw three-layer union, even in the presence of
light collinear quadruples or other concyclic quadruples. -/
theorem raw_union_bound {n : Nat} {X : List GridPoint} (h : X.Sublist (squarePoints n))
    (rows : RowCapThree (fun p => p ∈ X)) (axes : UniqueHorizontalAxes (fun p => p ∈ X)) :
    X.length ≤ (5*n-3)/2 := by
  by_cases small : n<2
  · have hn : (squarePoints n).length=n*n := length_rectanglePoints n n
    have hx := h.length_le
    rcases (show n=0 ∨ n=1 by omega) with rfl | rfl <;> omega
  obtain ⟨rs,el,covered,en⟩ := rows_under_cap _ rows n 0 X h (fun _ hp => hp)
  have hc := chord_budget_from_axes _ axes 0 rs covered
  have e := horizontal_row_identity rs
  omega

theorem PackingLaw.union_cap_of_horizontal {L : (n : Nat) → PackingLaw.Law n}
    (rows : ∀ n j o, o ∈ (L n).tickets j → RowCapThree (fun p => p ∈ o.allThree))
    (axes : ∀ n j o, o ∈ (L n).tickets j → UniqueHorizontalAxes (fun p => p ∈ o.allThree)) :
    PackingLaw.UnionSizeCap L :=
  fun n j o ho => raw_union_bound o.inGrid (rows n j o ho) (axes n j o ho)

end NoFourCircle


namespace NoFourCircle

namespace Alteration
open FractionalClipping

/-- Inclusion of all four sites in one sampled candidate configuration. -/
def occurs (X : List GridPoint) (q : Quad) : Bool :=
  q.sites.all (fun p => decide (p ∈ X))

def quadMass {Ω : Type} (xs : List Ω) (w : Ω → Rat) (X : Ω → List GridPoint)
    (q : Quad) : Rat := total xs (fun o => if occurs (X o) q then w o else 0)

private theorem count_hits (X : List GridPoint) (qs : List Quad) (c : Rat) :
    c * (((qs.filter (occurs X)).length : Nat) : Rat) =
    total qs (fun q => if occurs X q then c else 0) := by
  induction qs with
  | nil => simp [total,Rat.mul_zero]
  | cons q qs ih =>
    cases he : occurs X q <;>
      simp only [List.filter_cons,he,Bool.false_eq_true,if_false,if_true,
        List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,total,List.map_cons,List.sum_cons] at *
    all_goals grind only

/-- Linearity of the number of obstructions; overlapping quadruples need
no independence assumption. -/
theorem expected_obstruction_count {Ω : Type} (xs : List Ω) (w : Ω → Rat)
    (X : Ω → List GridPoint) (qs : List Quad) :
    total xs (fun o => w o*((qs.filter (occurs (X o))).length : Rat)) =
      total qs (quadMass xs w X) := by
  have eq : (fun o => w o*((qs.filter (occurs (X o))).length : Rat)) =
      (fun o => total qs (fun q => if occurs (X o) q then w o else 0)) :=
    funext (fun o => count_hits (X o) qs (w o))
  rw [eq,transpose]
  rfl

private theorem bound_count (qs : List Quad) (mass : Quad → Rat) (u : Rat)
    (h : ∀ q ∈ qs, mass q ≤ u) : total qs mass ≤ (qs.length : Rat)*u := by
  induction qs with
  | nil => simp [total,Rat.zero_mul]; exact Rat.le_refl
  | cons q qs ih =>
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem q hv))
    have hh := h q (by simp)
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat] at *
    grind only

private theorem total_append {α : Type} (xs ys : List α) (f : α → Rat) :
    total (xs++ys) f = total xs f+total ys f := by
  induction xs with
  | nil => simp [total,Rat.zero_add]
  | cons a xs ih => change f a+total (xs++ys) f = (f a+total xs f)+total ys f
                    rw [ih,Rat.add_assoc]

/-- The finite first-moment step in Section 6. The four-site probability
bounds for the two families may be different. The covering requirement
only concerns the possible outputs of the three-stage procedure. -/
theorem host_bound_from_spread {Ω : Type} (xs : List Ω) (w : Ω → Rat)
    (X : Ω → List GridPoint) (host : List GridPoint) (ordinary exceptional : List Quad)
    (u v : Rat) (hw : ∀ o ∈ xs, 0 ≤ w o) (hm : (xs.map w).sum=1)
    (grid : ∀ o ∈ xs, (X o).Sublist host) (nd : ∀ o ∈ xs, (X o).Nodup)
    (cover : ∀ o ∈ xs, CoversForbidden (X o) (ordinary++exceptional))
    (spread : ∀ q ∈ ordinary, quadMass xs w X q ≤ u)
    (coarse : ∀ q ∈ exceptional, quadMass xs w X q ≤ v) :
    total xs (fun o => w o*((X o).length : Rat)) ≤
      (hostMaximum host : Rat) + (ordinary.length : Rat)*u+(exceptional.length : Rat)*v := by
  let qs := ordinary++exceptional
  let bad := fun o => qs.filter (occurs (X o))
  have hcov : ∀ o ∈ xs, CoversForbidden (X o) (bad o) := by
    intro o ho p hp q hq r hr s hs forbidden
    obtain ⟨ob,hob,same⟩ := cover o ho p hp q hq r hr s hs forbidden
    refine ⟨ob,List.mem_filter.mpr ⟨hob,?_⟩,same⟩
    apply List.all_eq_true.mpr
    intro pt hpt
    have h := (same pt).1 hpt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact decide_eq_true (by rcases h with e|e|e|e <;> subst pt <;> assumption)
  have hlo := expected_alteration_le_hostMaximum xs w host X bad hw hm grid nd hcov
  change total xs (fun o => w o*((X o).length-(bad o).length : Rat)) ≤ _ at hlo
  have he := expected_obstruction_count xs w X qs
  rw [show qs=ordinary++exceptional from rfl,total_append] at he
  have hA := bound_count ordinary _ u spread
  have hB := bound_count exceptional _ v coarse
  have diff : total xs (fun o => w o*((X o).length-(bad o).length : Rat)) =
      total xs (fun o => w o*((X o).length : Rat)) -
      total xs (fun o => w o*((bad o).length : Rat)) := by
    clear he hcov hlo hw hm grid nd cover spread coarse hA hB
    induction xs with
    | nil => simp [total]; grind only
    | cons o xs ih => simp only [total,List.map_cons,List.sum_cons] at *; grind only
  change total xs (fun o => w o*((bad o).length : Rat)) = _ at he
  rw [diff,he] at hlo
  grind only

end Alteration

end NoFourCircle


namespace NoFourCircle

namespace FractionalClipping

private theorem square_nonnegative (x : Rat) : 0 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · exact Rat.pow_nonneg h
  · have hn : 0 ≤ -x := by grind only
    have h' := Rat.mul_nonneg hn hn
    grind only

private theorem total_const_weight {Ω : Type} (xs : List Ω) (w : Ω → Rat) (c : Rat) :
    total xs (fun a => w a*c) = total xs w*c := by
  have h := total_factor xs w c
  simpa only [Rat.mul_comm] using h

/-- If a reference degree lies at most δ above capacity and its mean-square
error is ≤t², then the expected amount clipped is at most δ+t. This
includes a random reference (frozen line record, or vacancy times load). -/
theorem expected_excess {Ω : Type} (xs : List Ω) (w obs ref : Ω → Rat) (c δ t : Rat)
    (hw : ∀ a ∈ xs, 0 ≤ w a) (mass : total xs w=1) (ht : 0<t) (hδ : 0≤δ)
    (cap : ∀ a ∈ xs, ref a ≤ c+δ)
    (mse : total xs (fun a => w a*((obs a-ref a)^2)) ≤ t^2) :
    total xs (fun a => w a*excess (obs a) c) ≤ δ+t := by
  have point a (ha : a ∈ xs) :
      (2*t)*(w a*excess (obs a) c) ≤
      w a*(obs a-ref a)^2 + w a*(t^2+2*t*δ) := by
    have hbound := cap a ha
    have q : 0 ≤ ((obs a-ref a)-t)*((obs a-ref a)-t) := by
      by_cases p : 0 ≤ (obs a-ref a)-t
      · exact Rat.mul_nonneg p p
      · have h : 0≤-((obs a-ref a)-t) := by grind only
        have h' := Rat.mul_nonneg h h
        grind only
    have q' : 0 ≤ (obs a-ref a)^2 := square_nonnegative _
    have pos := Rat.mul_nonneg (Rat.le_of_lt ht) hδ
    have h : 2*t*excess (obs a) c ≤ (obs a-ref a)^2+(t^2+2*t*δ) := by
      have hcut := Rat.mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2*t by grind only)
      have ts := square_nonnegative t
      simp only [excess,Rat.max_def]
      split <;> grind only
    have h' := Rat.mul_le_mul_of_nonneg_left h (hw a ha)
    grind only
  have hz := total_mono xs _ _ point
  rw [total_factor,total_add,total_const_weight, mass,Rat.one_mul] at hz
  apply Rat.le_of_mul_le_mul_left _ (show 0<2*t by grind only)
  grind only

/-- The centered second moment for a shared vacancy. With I in {0,1}
and IZ=Z, the discrepancy is bounded in terms of the three marginal moment
errors; all occurrences of I refer to the same draw. -/
theorem shared_vacancy_mse {Ω : Type} (xs : List Ω) (w Z I : Ω → Rat)
    (V a err : Rat) (hV : 0 ≤ V) (err₀ : total xs (fun o => w o*I o) ≤ a + err)
    (err₁ : a*V-err ≤ total xs (fun o => w o*Z o))
    (err₂ : total xs (fun o => w o*(Z o)^2) ≤ a*V^2 + err)
    (indicator : ∀ o ∈ xs, I o * I o = I o)
    (zeroIfUsed : ∀ o ∈ xs, I o * Z o = Z o) :
    total xs (fun o => w o*(Z o-I o*V)^2) ≤ (1+2*V+V^2)*err := by
  have identity : total xs (fun o => w o*(Z o-I o*V)^2) =
      total xs (fun o => w o*(Z o)^2) - (2*V)*total xs (fun o => w o*Z o) +
      V^2*total xs (fun o => w o*I o) := by
    clear err₀ err₁ err₂
    induction xs with
    | nil => simp [total]; grind only
    | cons o xs ih =>
      have t := ih (fun a ha => indicator a (List.mem_cons_of_mem _ ha))
        (fun a ha => zeroIfUsed a (List.mem_cons_of_mem _ ha))
      have hI := indicator o (by simp)
      have hZ := zeroIfUsed o (by simp)
      simp only [total,List.map_cons,List.sum_cons] at *
      grind only
  rw [identity]
  have h1 := Rat.mul_le_mul_of_nonneg_left err₁ (show 0≤2*V by grind only)
  have h0 := Rat.mul_le_mul_of_nonneg_left err₀ (square_nonnegative V)
  grind only

end FractionalClipping

end NoFourCircle


namespace NoFourCircle
namespace ChordEnergy

/-- Each horizontal chord contributes its squared length exactly once. -/
def squares {n : Nat} : SmallRow n → List Int
  | .empty => []
  | .one _ => []
  | .two a b _ => [((a.val:Int)-b.val)*((a.val:Int)-b.val)]
  | .three a b c _ _ =>
    [((a.val:Int)-b.val)*((a.val:Int)-b.val),
     ((a.val:Int)-c.val)*((a.val:Int)-c.val),
     ((b.val:Int)-c.val)*((b.val:Int)-c.val)]

private theorem squares_total {n : Nat} (rs : List (SmallRow n)) :
    (rs.flatMap squares).sum = totalSquaredLength rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases r <;> simp [squares,totalSquaredLength,isum,squaredLength,sq] at * <;> omega

private theorem squares_nonnegative {n : Nat} (rs : List (SmallRow n)) :
    ∀ t ∈ rs.flatMap squares, 0 ≤ t := by
  intro t ht
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ht
  cases r with
  | empty => simp [squares] at hr
  | one a => simp [squares] at hr
  | two a b hab =>
    simp only [squares,List.mem_singleton] at hr
    rw [hr]; exact sq_nonneg _
  | three a b c hab hbc =>
    simp only [squares,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|h|h <;> rw [h] <;> exact sq_nonneg _

private theorem long_sum (xs : List Int) (b L : Int) (hL : 0≤L)
    (pos : ∀ x∈xs, 0≤x) :
    b*((xs.filter (fun t => decide (b≤L*t))).length:Int) ≤ L*xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ih' := ih (by intro x hx; exact pos x (List.mem_cons_of_mem a hx))
    have hzero := Int.mul_nonneg hL (pos a (by simp))
    by_cases hit : b≤L*a
    · simp only [List.filter_cons,List.sum_cons,Int.mul_add,hit,decide_true,if_true,List.length_cons,Int.natCast_add,Int.cast_ofNat_Int,Int.mul_one]; omega
    · simp only [List.filter_cons,List.sum_cons,Int.mul_add,decide_eq_false hit,Bool.false_eq_true,if_false]; omega

/-- Finite long-chord consequence of Proposition 8.5. For L comparable
to log n, m long chords force a deficit of at least m/L-3. A squared
length t is long exactly when Lt ≥ n². -/
theorem long_chord_count {n : Nat} (hn : 3≤n) (P : GridPoint → Prop)
    (hP : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (rs : List (SmallRow n)) (hc : RowsContained P 0 rs) (hrows : rs.length=n)
    (cap : ∀ j, j<n → columnWeight rs j ≤ 4) (L : Int) (hL : 0≤L) :
    (((rs.flatMap squares).filter
      (fun t => decide ((n:Int)*n≤L*t))).length:Int) ≤
      L*(5*(n:Int)-3-2*(rowPointsCount rs:Int)+3) := by
  let N : Int := n
  let d := 5*N-3-2*(rowPointsCount rs:Int)
  have hN : 3≤N := by dsimp [N]; omega
  have hd : 0≤d := by
    have e := exact_row_deficit (by omega : 2≤n) P hP 0 rs hc
    dsimp [d,N]; omega
  have e := size_deficit_bound hn P hP rs hc hrows cap
  have e' : totalSquaredLength rs ≤ (N-1)*(3*N-2)+d*((N-2)*(N-2)) := by
    change max 0 (totalSquaredLength rs-(N-1)*(3*N-2)) ≤ d*((N-2)*(N-2)) at e
    omega
  have b : (N-2)*(N-2) ≤ N*N := by grind only
  have b' := Int.mul_le_mul_of_nonneg_left b hd
  have a : (N-1)*(3*N-2) ≤ 3*(N*N) := by grind only
  have energy : totalSquaredLength rs ≤ (d+3)*(N*N) := by grind only
  have lo := long_sum (rs.flatMap squares) (N*N) L hL (squares_nonnegative rs)
  rw [squares_total] at lo
  have hi := Int.mul_le_mul_of_nonneg_left energy hL
  have hp : 0<N*N := Int.mul_pos (by omega) (by omega)
  apply Int.le_of_mul_le_mul_left (a:=N*N) (c:=L*(d+3)) (w:=?_) hp
  change _ ≤ (N*N)*(L*(d+3))
  grind only
end ChordEnergy

end NoFourCircle


namespace NoFourCircle
namespace ThirdLayer

abbrev Site := ProbeGraph.Site
abbrev Axis := ProbeGraph.Axis

/-- The candidate requires the geometric bisectors of all heavy chords
from itself to the previously selected sites. -/
def requiresAxis (heavy : Site → Site → Bool) (old : List Site) (p : Site) (a : Axis) :=
  ∃ u ∈ old, u≠p ∧ heavy p u=true ∧ ProbeGraph.axisOf p u=a

/-- All oriented old heavy chords go from layer one to layer two. -/
def oldChords (heavy : Site → Site → Bool) (first second : List Site) : List (Site × Site) :=
  first.flatMap fun u => (second.filter (fun v => decide (u≠v) && heavy u v)).map (fun v => (u,v))

def occupied (heavy : Site → Site → Bool) (first second : List Site) (a : Axis) : Prop :=
  ∃ e ∈ oldChords heavy first second, ProbeGraph.axisOf e.1 e.2=a

theorem occupied_iff_chord (heavy : Site → Site → Bool) (first second : List Site) (a : Axis) :
    occupied heavy first second a ↔
      ∃ u ∈ first, ∃ v ∈ second, u≠v ∧ heavy u v=true ∧ ProbeGraph.axisOf u v=a := by
  simp only [occupied,oldChords,List.mem_flatMap,List.mem_map,List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,⟨u,hu,v,⟨hv,hne,hheavy⟩,rfl⟩,haxis⟩
    exact ⟨u,hu,v,hv,hne,hheavy,haxis⟩
  · rintro ⟨u,hu,v,hv,hne,hheavy,haxis⟩
    exact ⟨(u,v),⟨u,hu,v,⟨hv,hne,hheavy⟩,rfl⟩,haxis⟩

noncomputable def vacancy (heavy : Site → Site → Bool) (S T : List Site) (a : Axis) : Rat := by
  classical
  exact if occupied heavy S T a then 0 else 1

/-- The ungated multiplier is the line-record product divided by 2G.
The gate is the original joint event even when several roots use an axis. -/
noncomputable def weight (heavy : Site → Site → Bool) (S T : List Site) (raw : Site → Rat)
    (p : Site) : Rat := by
  classical
  exact if p ∈ S++T ∨ ∃ a, requiresAxis heavy (S++T) p a ∧ occupied heavy S T a then 0 else raw p

noncomputable def axisLoad (heavy : Site → Site → Bool) (S T roots : List Site) (raw : Site → Rat)
    (a : Axis) : Rat := by
  classical
  exact FractionalClipping.total roots (fun p =>
    if requiresAxis heavy (S++T) p a then weight heavy S T raw p else 0)

theorem vacancy_idempotent (heavy : Site → Site → Bool) (S T : List Site) (a : Axis) :
    vacancy heavy S T a * vacancy heavy S T a = vacancy heavy S T a := by
  classical
  unfold vacancy
  split <;> grind only

/-- The geometry of the gating implies I_a Z_a=Z_a, before averaging
over the history. This justifies using a single vacancy in the second
term of the conditional second moment. -/
theorem vacancy_times_load (heavy : Site → Site → Bool) (S T roots : List Site) (raw : Site → Rat)
    (a : Axis) : vacancy heavy S T a * axisLoad heavy S T roots raw a =
      axisLoad heavy S T roots raw a := by
  classical
  by_cases ha : occupied heavy S T a
  · have z : axisLoad heavy S T roots raw a=0 := by
      unfold axisLoad
      induction roots with
      | nil => rfl
      | cons p ps ih =>
        have point : (if requiresAxis heavy (S++T) p a then weight heavy S T raw p else 0)=0 := by
          split
          next hp => exact if_pos (Or.inr ⟨a,hp,ha⟩)
          next => rfl
        exact (congr (congrArg (fun x y : Rat => x+y) point) ih).trans (Rat.zero_add 0)
    rw [z,Rat.mul_zero]
  · simp only [vacancy,ha,if_false,Rat.one_mul]

/-- Apply the shared-vacancy square bound directly to actual history-dependent
site weights and axis loads. Only the three estimates of Lemma 5.1 enter. -/
theorem geometric_axis_mse {Ω : Type} (xs : List Ω) (law : Ω→Rat)
    (heavy : Site → Site → Bool) (S T : Ω → List Site) (roots : List Site)
    (raw : Ω → Site → Rat) (a : Axis) (scale V p err : Rat) (hV : 0≤V)
    (h₀ : FractionalClipping.total xs (fun o => law o*vacancy heavy (S o) (T o) a) ≤ p+err)
    (h₁ : p*V-err ≤ FractionalClipping.total xs (fun o =>
      law o*(scale*axisLoad heavy (S o) (T o) roots (raw o) a)))
    (h₂ : FractionalClipping.total xs (fun o =>
      law o*(scale*axisLoad heavy (S o) (T o) roots (raw o) a)^2) ≤ p*V^2+err) :
    FractionalClipping.total xs (fun o =>
      law o*(scale*axisLoad heavy (S o) (T o) roots (raw o) a-vacancy heavy (S o) (T o) a*V)^2) ≤
        (1+2*V+V^2)*err := by
  apply FractionalClipping.shared_vacancy_mse _ _ _ _ _ _ _ hV h₀ h₁ h₂
  · intro o _; exact vacancy_idempotent _ _ _ _
  · intro o _
    have h := vacancy_times_load heavy (S o) (T o) roots (raw o) a
    grind only
end ThirdLayer

end NoFourCircle


namespace NoFourCircle
namespace LayerSpread

/-- Upper probability bound for a prescribed set contained in the union
of layers. The finite sum over layer labels keeps all joint events. -/
def mark {α : Type} [DecidableEq α] (S : List α) (I : List α) : Rat :=
  if I.all (fun x => decide (x∈S)) then 1 else 0

private theorem mark_pos {α : Type} [DecidableEq α] (S I : List α) : 0≤mark S I := by
  unfold mark; split <;> grind only

private theorem mark_cons {α : Type} [DecidableEq α] (S I : List α) (x : α) :
    mark S (x::I)=(if x∈S then 1 else 0)*mark S I := by
  by_cases h : x∈S <;> simp [mark,h,Rat.zero_mul,Rat.one_mul]

def joint {α Ω : Type} [DecidableEq α] (xs : List Ω) (w : Ω→Rat)
    (S T : Ω→List α) (I J K : List α) :=
  FractionalClipping.total xs (fun o =>
    w o*mark (S o) I*mark (T o) J*mark (S o++T o) K)

private theorem branch {α Ω : Type} [DecidableEq α] (xs : List Ω) (w : Ω→Rat)
    (S T : Ω→List α) (I J K : List α) (x : α) (hw : ∀ o∈xs,0≤w o) :
    joint xs w S T I J (x::K) ≤ joint xs w S T (x::I) J K + joint xs w S T I (x::J) K := by
  unfold joint
  rw [←FractionalClipping.total_add]
  apply FractionalClipping.total_mono
  intro o ho
  have hp := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (hw o ho)
    (mark_pos (S o) I)) (mark_pos (T o) J)) (mark_pos (S o++T o) K)
  rw [mark_cons,mark_cons,mark_cons]
  by_cases a : x∈S o <;> by_cases b : x∈T o <;>
    simp only [List.mem_append,a,b,or_self,true_or,or_true,if_true,if_false] <;> grind only

private theorem permuted_bound {α Ω : Type} [DecidableEq α] (xs : List Ω) (w : Ω→Rat)
    (S T : Ω→List α) (targets : List α) (a b : Rat) (hw : ∀ o∈xs,0≤w o)
    (mixed : ∀ I J, (I++J).Perm targets → joint xs w S T I J [] ≤ a^I.length*b^J.length)
    (K I J : List α) (perm : (K++(I++J)).Perm targets) :
    joint xs w S T I J K ≤ (a+b)^K.length*a^I.length*b^J.length := by
  induction K generalizing I J with
  | nil =>
    have h := mixed I J (by simpa only [List.nil_append] using perm)
    simpa only [List.length_nil,Rat.pow_zero,Rat.one_mul] using h
  | cons x K ih =>
    have p : (K++(x::I++J)).Perm targets := (List.perm_middle (l₁:=K) (l₂:=I++J)).trans perm
    have q : (K++(I++x::J)).Perm targets :=
      ((List.perm_middle (l₁:=I) (l₂:=J)).append_left K).trans p
    have h₁ := ih (x::I) J p
    have h₂ := ih I (x::J) q
    have h₃ := branch xs w S T I J K x hw
    simp only [List.length_cons,Rat.pow_succ] at *
    grind only

/-- With conditional selections controlled at rates a and b, mixed
inclusions of a partition cost a^i b^j. Summing over every assignment
gives exactly the binomial upper bound (a+b)^s for the union. -/
theorem union_bound {α Ω : Type} [DecidableEq α] (xs : List Ω) (w : Ω→Rat)
    (S T : Ω→List α) (targets : List α) (a b : Rat) (hw : ∀ o∈xs,0≤w o)
    (mixed : ∀ I J, (I++J).Perm targets → joint xs w S T I J [] ≤ a^I.length*b^J.length) :
    FractionalClipping.total xs (fun o => w o*mark (S o++T o) targets) ≤ (a+b)^targets.length := by
  have h := permuted_bound xs w S T targets a b hw mixed targets [] [] (by simp)
  simpa only [joint,mark,List.all_nil,if_true,Rat.mul_one,List.length_nil,Rat.pow_zero] using h

/-- Condition on an actual first history h and sum the masses of its
possible continuations. Supports and weights may both depend on h. -/
def twoStageMass {α H K : Type} [DecidableEq α] (hist : List H) (w : H→Rat)
    (S : H→List α) (future : H→List K) (v : H→K→Rat) (T : H→K→List α)
    (I J : List α) :=
  FractionalClipping.total hist (fun h => w h*mark (S h) I *
    FractionalClipping.total (future h) (fun k => v h k*mark (T h k) J))

theorem successive_conditioning {α H K : Type} [DecidableEq α] (hist : List H) (w : H→Rat)
    (S : H→List α) (future : H→List K) (v : H→K→Rat) (T : H→K→List α)
    (I J : List α) (A B : Rat) (hw : ∀ h∈hist,0≤w h) (hB : 0≤B)
    (first : FractionalClipping.total hist (fun h=>w h*mark (S h) I)≤A)
    (second : ∀ h∈hist, mark (S h) I≠0 →
      FractionalClipping.total (future h) (fun k=> v h k*mark (T h k) J)≤B) :
    twoStageMass hist w S future v T I J≤A*B := by
  let f := fun h => w h*mark (S h) I
  have h := FractionalClipping.total_mono hist
    (fun h => f h*FractionalClipping.total (future h) (fun k=>v h k*mark (T h k) J))
    (fun h => B*f h) (by
      intro h hh
      dsimp [f]
      by_cases z : mark (S h) I=0
      · simp only [z,Rat.mul_zero,Rat.zero_mul]; exact Rat.le_refl
      · have t := Rat.mul_le_mul_of_nonneg_left (second h hh z)
          (Rat.mul_nonneg (hw h hh) (mark_pos (S h) I))
        simpa only [Rat.mul_comm B] using t)
  rw [FractionalClipping.total_factor] at h
  have upper := Rat.mul_le_mul_of_nonneg_right first hB
  change FractionalClipping.total hist _ ≤ _
  dsimp [f] at h
  grind only
end LayerSpread

end NoFourCircle


namespace NoFourCircle
namespace MaskProjection

def interval (lo : Int) (w : Nat) (x : Int) := decide (lo≤x ∧ x<lo+(w:Int))

def hits (N l : Nat) (x : Int) := decide (min x.natAbs (N-x.natAbs)≤l)

/-- On a perforated line the order of the integer ranks of partners is
reversed. The rank differences of two different pairs are separated by 2. -/
theorem rank_gap {i j u v : Nat} (first : i<u) (second : v<j) :
    (i:Int)-j+2 ≤ (u:Int)-v := by omega

private theorem interval_estimate (xs : List Int) (lo : Int) (w : Nat)
    (spaced : xs.Pairwise (fun x y => x+2≤y)) :
    2*(xs.filter (interval lo w)).length ≤ w+1 := by
  apply two_separated_interval_count _ lo w (spaced.sublist (List.filter_sublist ..))
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

private theorem cover_count (xs : List Int) (hit a b c : Int→Bool)
    (cover : ∀ x ∈ xs, hit x=true → a x=true ∨ b x=true ∨ c x=true) :
    (xs.filter hit).length ≤ (xs.filter a).length+(xs.filter b).length+(xs.filter c).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := ih (fun y hy => cover y (List.mem_cons_of_mem x hy))
    have hh := cover x (by simp)
    cases h₀ : hit x <;> cases h₁ : a x <;> cases h₂ : b x <;> cases h₃ : c x <;>
      simp [h₀,h₁,h₂,h₃] at * <;> omega

/-- The periodic kernel support in the full difference interval occupies
at most two more separated ranks than its normalization 2l+1. -/
theorem hit_count (xs : List Int) (N l : Nat)
    (spaced : xs.Pairwise (fun x y => x+2≤y))
    (valid : ∀ x∈xs, x.natAbs<N) :
    (xs.filter (hits N l)).length ≤ 2*l+3 := by
  let a := interval (1-(N:Int)) l
  let b := interval (-(l:Int)) (2*l+1)
  let c := interval ((N:Int)-l) l
  have cnt := cover_count xs (hits N l) a b c (by
    intro x hx hit
    have hv := valid x hx
    simp only [hits,decide_eq_true_eq] at hit
    simp only [a,b,c,interval,decide_eq_true_eq,Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int]
    omega)
  have l₁ := interval_estimate xs (1-(N:Int)) l spaced
  have l₂ := interval_estimate xs (-(l:Int)) (2*l+1) spaced
  have l₃ := interval_estimate xs ((N:Int)-l) l spaced
  dsimp [a,b,c] at cnt
  omega

structure Fiber where
  N : Nat
  offsets : List Int
  spaced : offsets.Pairwise (fun x y => x+2≤y)
  valid : ∀ x∈offsets, x.natAbs<N

def contribution (L : Fiber) (H : Rat) :=
  let l := CyclicProjection.halfBand L.N H
  (L.N:Rat)/CyclicProjection.width l * ((L.offsets.filter (hits L.N l)).length:Rat)

theorem fiber_bound (L : Fiber) (H : Rat) (hH : 2≤H) :
    contribution L H ≤ (L.N:Rat)+2*H := by
  let l := CyclicProjection.halfBand L.N H
  let d := CyclicProjection.width l
  have hp : 0<d := by dsimp [d,CyclicProjection.width]; have := Rat.natCast_nonneg (a:=l); grind only
  have hw := (CyclicProjection.halfBand_spec L.N H hH).2.2
  change (L.N:Rat)≤H*d at hw
  have quot : (L.N:Rat)/d*d=(L.N:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt hp)
  have qlo : 0≤(L.N:Rat)/d := by
    rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  have qhi : (L.N:Rat)/d≤H := Rat.le_of_mul_le_mul_right (by rw [quot]; exact hw) hp
  have hit := Rat.natCast_le_natCast.mpr (hit_count L.offsets L.N l L.spaced L.valid)
  have hit' : ((L.offsets.filter (hits L.N l)).length:Rat)≤d+2 := by
    dsimp [d,CyclicProjection.width]; simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at hit; grind only
  have ub := Rat.mul_le_mul_of_nonneg_left hit' qlo
  change (L.N:Rat)/d*_ ≤ _
  grind only

/-- Sum for any one geometric axis in an arbitrary host. If the fibers
contain exactly the permitted sites and there are at most 2n lines, the
normalized probability is at most rho+4H/n, uniformly in the mask. -/
theorem axis_bound (ls : List Fiber) (n : Nat) (H : Rat) (hH : 2≤H) (hl : ls.length≤2*n) :
    FractionalClipping.total ls (fun L=>contribution L H) ≤
      FractionalClipping.total ls (fun L=>(L.N:Rat))+4*(n:Rat)*H := by
  have sum : FractionalClipping.total ls (fun L=>contribution L H) ≤
      FractionalClipping.total ls (fun L=>(L.N:Rat))+(ls.length:Rat)*(2*H) := by
    clear hl
    induction ls with
    | nil => simp [FractionalClipping.total]; grind only
    | cons L ls ih =>
      have p := fiber_bound L H hH
      simp only [FractionalClipping.total,List.map_cons,List.sum_cons,List.length_cons,
        Rat.natCast_add,Rat.natCast_ofNat] at *
      grind only
  have h := Rat.natCast_le_natCast.mpr hl
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at h
  have p := Rat.mul_le_mul_of_nonneg_right h (show 0≤H by grind only)
  grind only
end MaskProjection

end NoFourCircle


namespace NoFourCircle
namespace MaskProjection

/-- Partner on a line with holes. Coordinates are the actual ordered
abscissae along the line; only the first N ranks enter the search. -/
def partner (N : Nat) (pos : Nat→Int) (s : Int) (i : Nat) : Option Nat :=
  (List.range N).find? (fun j=>decide (pos i+pos j=s))

def offset (N : Nat) (pos : Nat→Int) (s : Int) (i : Nat) : Option Int :=
  (partner N pos s i).map (fun j=>(i:Int)-(j:Int))

private theorem found {N i : Nat} {pos : Nat→Int} {s x : Int}
    (h : offset N pos s i=some x) :
    ∃ j, j<N ∧ pos i+pos j=s ∧ x=(i:Int)-j := by
  unfold offset at h
  cases z : partner N pos s i with
  | none => simp [z] at h
  | some j =>
    have ex : x=(i:Int)-j := by simpa [z] using h.symm
    exact ⟨j,List.mem_range.mp (List.mem_of_find?_eq_some z),
      of_decide_eq_true (List.find?_some (p:=fun j => decide (pos i+pos j=s)) z),ex⟩

def rankedFiber (N : Nat) (pos : Nat→Int)
    (order : ∀ i j, i<N → j<N → i<j → pos i<pos j) (s : Int) : Fiber where
  N := N
  offsets := (List.range N).filterMap (offset N pos s)
  spaced := by
    apply List.pairwise_filterMap.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i k hi hk hik x hx y hy
    obtain ⟨j,hj,p₁,e₁⟩ := found hx
    obtain ⟨l,hl,p₂,e₂⟩ := found hy
    have p := order i k (List.mem_range.mp hi) (List.mem_range.mp hk) hik
    have h : l<j := by
      rcases Nat.lt_trichotomy l j with h|h|h
      · exact h
      · subst j; omega
      · have t := order j l hj hl h; omega
    rw [e₁,e₂]; exact rank_gap hik h
  valid := by
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_filterMap.mp hx
    obtain ⟨j,hj,_,ex⟩ := found he
    have h := List.mem_range.mp hi
    omega

/-- For every geometric pair satisfying the reflection equation the
search returns its exact opposite rank. This accounts for all allowed
ordered pairs, however irregular the gaps in the host line. -/
theorem all_partners {N i j : Nat} (pos : Nat→Int) (s : Int)
    (order : ∀ a b, a<N → b<N → a<b → pos a<pos b)
    (hj : j<N) (h : pos i+pos j=s) : partner N pos s i=some j := by
  cases z : partner N pos s i with
  | none =>
    have h' := List.find?_eq_none.mp z j (List.mem_range.mpr hj)
    simp [h] at h'
  | some l =>
    have pl : pos i+pos l=s := of_decide_eq_true (List.find?_some (p:=fun j => decide (pos i+pos j=s)) z)
    have hl := List.mem_range.mp (List.mem_of_find?_eq_some z)
    have e : l=j := by
      rcases Nat.lt_trichotomy l j with t|t|t
      · have q := order l j hl hj t; omega
      · exact t
      · have q := order j l hj hl t; omega
    simp [e]
end MaskProjection

end NoFourCircle


namespace NoFourCircle
namespace MaskProjection

/-- Numerator for the unwrapped uniform rank displacement, after a shift
x. The offsets enumerate all pairs at the geometric bisector of a line. -/
def shiftedHits (L : Fiber) (x : Int) (l : Nat) :=
  (L.offsets.filter (interval (x-(l:Int)) (2*l+1))).length

theorem shifted_hits_bound (L : Fiber) (x : Int) (l : Nat) :
    2*shiftedHits L x l≤(2*l+1)+1 :=
  interval_estimate L.offsets _ _ L.spaced

/-- Conditioning on the first displacement proves the same half-mass
bound for K and its cyclic convolution J, restricted here to their
unwrapped parts. Any finite probability distribution on shifts works. -/
theorem shifted_mixture_bound {Ω : Type} (xs : List Ω) (weights : Ω → Rat)
    (shift : Ω → Int) (L : Fiber) (l : Nat) (pos : ∀ o∈xs,0≤weights o)
    (mass : FractionalClipping.total xs weights=1) :
    2*FractionalClipping.total xs (fun o =>
      weights o*((shiftedHits L (shift o) l:Nat):Rat)/CyclicProjection.width l) ≤
      1+1/CyclicProjection.width l := by
  let d := CyclicProjection.width l
  have hp : 0<d := by dsimp [d,CyclicProjection.width]; have := Rat.natCast_nonneg (a:=l); grind only
  have h := FractionalClipping.total_mono xs
    (fun o=>2*(weights o*((shiftedHits L (shift o) l:Nat):Rat)/d))
    (fun o=>(1+1/d)*weights o) (by
      intro o ho
      have nat := Rat.natCast_le_natCast.mpr (shifted_hits_bound L (shift o) l)
      have hr : 2*((shiftedHits L (shift o) l:Nat):Rat)≤d+1 := by
        dsimp [d,CyclicProjection.width]; simpa only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] using nat
      have u := Rat.mul_le_mul_of_nonneg_left hr (pos o ho)
      apply Rat.le_of_mul_le_mul_right (c:=d) _ hp
      have e₁ := Rat.div_mul_cancel (a:=weights o*((shiftedHits L (shift o) l:Nat):Rat)) (Rat.ne_of_gt hp)
      have e₂ := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt hp)
      calc
        _ = 2*((weights o*((shiftedHits L (shift o) l:Nat):Rat)/d)*d) := Rat.mul_assoc _ _ _
        _ = weights o * (2*((shiftedHits L (shift o) l:Nat):Rat)) := by rw [e₁]; grind only
        _ ≤ weights o*(d+1) := u
        _ = weights o*(d+(1/d)*d) := by rw [e₂]
        _ = _ := by grind only)
  rw [FractionalClipping.total_factor,FractionalClipping.total_factor,mass,Rat.mul_one] at h
  exact h
end MaskProjection

end NoFourCircle


namespace NoFourCircle
namespace ProjectionMass
open FractionalClipping

def retained {α : Type} (b : α → Rat) : List α → Rat
  | [] => 1
  | a::as => b a*retained b as

private theorem loss {α : Type} (b : α→Rat) (as : List α) (h : ∀ a∈as,0≤b a ∧ b a≤1) :
    0≤retained b as ∧ retained b as≤1 ∧ 1-retained b as≤total as (fun a=>1-b a) := by
  induction as with
  | nil => simp [retained,total]; grind only
  | cons a as ih =>
    obtain ⟨z,u,l⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨ap,au⟩ := h a (by simp)
    have top := Rat.mul_le_mul_of_nonneg_left u ap
    have gap := Rat.mul_nonneg (show 0≤1-b a by grind only) (show 0≤1-retained b as by grind only)
    exact ⟨Rat.mul_nonneg ap z,by change b a*retained b as≤1; grind only,
      by change 1-b a*retained b as≤1-b a+total as (fun t=>1-b t); grind only⟩

/-- Total multiplicity of a bisector label, in the positive measure before
the compensation factors are applied. Multiple occurrences are counted. -/
def projected {Ω α : Type} [DecidableEq α] (xs : List Ω) (w : Ω→Rat)
    (marks : Ω→List α) (a : α) :=
  total xs (fun o=>w o*((marks o).count a:Rat))

private theorem weighted_count {α : Type} [DecidableEq α] (labels as : List α) (b : α→Rat)
    (nd : labels.Nodup) (cover : ∀ a∈as,a∈labels) :
    total as b=total labels (fun a=>(as.count a:Rat)*b a) := by
  have delta (v : α) (hv : v∈labels) : total labels (fun a=>if v=a then b a else 0)=b v := by
    clear cover
    induction labels with
    | nil => simp at hv
    | cons a ls ih =>
      obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
      by_cases h : v=a
      · subst a
        have z : total ls (fun a=>if v=a then b a else 0)=total ls (fun _=>0) := by
          unfold total; congr 1
          apply List.map_congr_left
          intro a ha; exact if_neg (fun e : v=a =>hn (e ▸ ha))
        change (if v=v then b v else 0)+total ls (fun a=>if v=a then b a else 0)=_
        rw [z,total_zero,if_pos rfl,Rat.add_zero]
      · have hh : v∈ls := by simpa only [List.mem_cons,h,false_or] using hv
        change (if v=a then b a else 0)+total ls (fun t=>if v=t then b t else 0) = _
        rw [if_neg h,ih ht hh,Rat.zero_add]
  induction as with
  | nil => simp only [total,List.map_nil,List.sum_nil,List.count_nil,Rat.natCast_ofNat,Rat.zero_mul]
           exact (total_zero labels).symm
  | cons v as ih =>
    have hh := ih (fun a ha=> cover a (List.mem_cons_of_mem _ ha))
    have hd := delta v (cover _ (by simp))
    change b v+total as b=_
    rw [←hd,hh,←total_add]
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases h : v=a
    · subst a; simp [Rat.add_mul,Rat.one_mul]; grind only
    · simp [h]; grind only

/-- The total loss of the product of vacancy compensators is bounded by
the sum of its positive projection defects. All labels and all roots can
be correlated. The projection hypothesis uses multiplicity, so a repeated
label does not require an independence assumption. -/
theorem compensated_loss {Ω α : Type} [DecidableEq α] (xs : List Ω) (w : Ω→Rat)
    (marks : Ω→List α) (labels : List α) (a U : α→Rat)
    (nd : labels.Nodup) (cover : ∀ o∈xs, ∀ t∈marks o,t∈labels)
    (hw : ∀ o∈xs,0≤w o) (hu : ∀ t∈labels,a t≤U t)
    (vac : ∀ t∈labels,0≤(1-a t)/capDen (a t) (U t) ∧ (1-a t)/capDen (a t) (U t)≤1)
    (proj : ∀ t∈labels, projected xs w marks t≤U t) :
    let b := fun t=>(1-a t)/capDen (a t) (U t)
    total xs (fun o=>w o*(1-retained b (marks o))) ≤
      total labels (fun t=>max (U t+2*a t-2) 0) := by
  intro b
  have h := total_mono xs (fun o=>w o*(1-retained b (marks o)))
    (fun o=> total labels (fun t=>w o*((marks o).count t:Rat)*(1-b t))) (by
      intro o ho
      have sum := weighted_count labels (marks o) (fun t=>1-b t) nd (cover o ho)
      have l := Rat.mul_le_mul_of_nonneg_left
        (loss b (marks o) (fun t ht => vac t (cover o ho t ht))).2.2 (hw o ho)
      rw [sum,←total_factor] at l
      simpa only [Rat.mul_assoc] using l)
  rw [transpose] at h
  refine Rat.le_trans h (total_mono labels _ _ ?_)
  intro t ht
  have e := capDefect (a t) (U t) (hu t ht)
  change U t*(1-b t)=_ at e
  rw [←e]
  have p := Rat.mul_le_mul_of_nonneg_right (proj t ht)
    (show 0≤1-b t by have := (vac t ht).2; change b t≤1 at this; grind only)
  unfold projected at p
  have heq := total_factor xs (fun o=>w o*((marks o).count t:Rat)) (1-b t)
  rw [←Rat.mul_comm (1-b t),←heq] at p
  simpa only [Rat.mul_comm (1-b t)] using p
end ProjectionMass

end NoFourCircle


namespace NoFourCircle
namespace ThirdLayer

abbrev Direction := Int × Int
def aligned (d : Direction) (p q : Site) : Bool :=
  decide (d.1*(q.2-p.2)=d.2*(q.1-p.1))

def special (d : Direction) : Bool :=
  decide (max d.1.natAbs d.2.natAbs=1)

def actualRecord (d : Direction) (p : Site) (S T : List Site) : LineRecords.Record Site :=
  match S.find? (aligned d p), T.find? (aligned d p) with
  | none,none => .empty
  | some u,none => .first u
  | none,some v => .second v
  | some u,some v => .both u v

private def occurrences : LineRecords.Record Site → List (Bool × Site)
  | .empty => []
  | .first u => [(false,u)]
  | .second v => [(true,v)]
  | .both u v => [(false,u),(true,v)]

/-- Finite model data. K is the cyclic rank kernel of each special line;
on ordinary lines the model uses the constant kernel one. The two axis
tables are the unweighted reflected-pair density and the leading occupancy
of equations (3.2) and (4.2). Directions are taken once up to sign. -/
structure Model where
  n : Nat
  grid : List Site
  dirs : List Direction
  first : Rat
  second : Rat
  kernel : Direction → Site → Site → Rat
  pairDensity : Axis → Rat
  occupancy : Axis → Rat
  compensate : Axis → Rat

def Model.line (m : Model) (d : Direction) (p : Site) := m.grid.filter (aligned d p)
def Model.lambda (m : Model) (d : Direction) (p : Site) :=
  ((m.line d p).length:Rat)/(m.n:Rat)
def Model.K (m : Model) (d : Direction) (p q : Site) : Rat :=
  if special d then m.kernel d p q else 1

def Model.G (m : Model) (p : Site) : Rat := Nibble.product (m.dirs.map (fun d =>
  if special d then 1 else
    let t := FractionalClipping.total ((m.line d p).filter (fun u=>decide (u≠p)))
               (fun u=>m.pairDensity (ProbeGraph.axisOf p u))/(m.n:Rat)
    (1-m.first^2*m.second*t)*(1-m.first*m.second^2*t)))

/-- For a zero-, one- or two-mark record evaluate A and all its vacancy
multipliers. The forced mark omits exactly its own vacancy trial; an
opposite-label occurrence at the same point still has its own trial. -/
def Model.response (m : Model) (d : Direction) (p : Site) (record : LineRecords.Record Site)
    (trial : Bool) (forced : Option Bool) : Rat :=
  let marks := (occurrences record).filter (fun u=>decide (u.2≠p))
  let A := if special d && !marks.isEmpty then
    FractionalClipping.total marks (fun u=>m.K d p u.2)/(marks.length:Rat) else 1
  A*Nibble.product (marks.map (fun u=>
    let axis := ProbeGraph.axisOf p u.2
    (if special d then m.compensate axis else 1)*
      (if trial && decide (some u.1≠forced) then 1-m.occupancy axis else 1)))

def Model.heavy (m : Model) (p q : Site) := m.dirs.any (fun d=>aligned d p q)

def Model.raw (m : Model) (S T : List Site) (p : Site) : Rat :=
  Nibble.product (m.dirs.map (fun d=>m.response d p (actualRecord d p S T) false none))/(2*m.G p)

noncomputable def Model.actual (m : Model) (S T : List Site) (p : Site) :=
  weight m.heavy S T (m.raw S T) p

inductive Policy where
  | free
  | fixed (dir : Direction) (record : LineRecords.Record Site)
  | partner (dir : Direction) (label : Bool) (site : Site)

def Model.freeResponse (m : Model) (d : Direction) (p : Site) :=
  LineRecords.expectation (m.line d p) (m.first*m.lambda d p) (m.second*m.lambda d p) (m.K d)
    (fun r=>m.response d p r true none)

def Model.partnerResponse (m : Model) (d : Direction) (p : Site) (i : Bool) (u : Site) :=
  let other := if i then m.first else m.second
  let prob := other*m.lambda d p
  let one := if i then LineRecords.Record.second u else LineRecords.Record.first u
  (1-prob)*m.response d p one true (some i) +
  prob*LineRecords.average (m.line d p) (fun v=>
    m.K d u v*m.response d p (.both (if i then v else u) (if i then u else v)) true (some i))

/-- The one-root product experiment, including its frozen-record and
forced-reflection variants. -/
def Model.reference (m : Model) (p : Site) (policy : Policy) : Rat :=
  Nibble.product (m.dirs.map (fun d=> match policy with
    | .free => m.freeResponse d p
    | .fixed d' F => if d=d' then m.response d p F true none else m.freeResponse d p
    | .partner d' i u => if d=d' then m.partnerResponse d p i u else m.freeResponse d p))/(2*m.G p)

def Model.lineReference (m : Model) (d : Direction) (p : Site) (r : LineRecords.Record Site) :=
  FractionalClipping.total (m.line d p) (fun x=>m.reference x (.fixed d r))/(m.n:Rat)

noncomputable def Model.axisReference (m : Model) (d : Direction) (a : Axis) : Rat := by
  classical
  exact FractionalClipping.total m.grid (fun x=>FractionalClipping.total m.grid (fun u=>
    if u≠x ∧ aligned d x u=true ∧ ProbeGraph.axisOf x u=a then
      m.first*m.reference x (.partner d false u)+m.second*m.reference x (.partner d true u)
    else 0))/(m.n:Rat)^2

/-- Relative-to-n^{-s} densities of the four complete line records. -/
def Model.recordDensity (m : Model) (d : Direction) (p : Site) : LineRecords.Record Site → Rat
  | .empty => (1-m.first*m.lambda d p)*(1-m.second*m.lambda d p)
  | .first _ => m.first*(1-m.second*m.lambda d p)
  | .second _ => m.second*(1-m.first*m.lambda d p)
  | .both u v => m.first*m.second*m.K d u v

def within (x y e : Rat) : Prop := -e≤x-y ∧ x-y≤e

/-- The four uniformly quantified conclusions of Lemma 5.1 as a finite
error predicate. The parameters absErr and n are explicit. In the line
comparison the scale applies to the error and the main term alike.
Admissible input records are precisely those passed by the feasible
predicate; each policy keeps the two labels separate. -/
def Model.MomentComparison {Ω : Type} (m : Model) (xs : List Ω) (w : Ω→Rat)
    (S T : Ω→List Site) (absErr : Rat)
    (feasible : Direction→Site→LineRecords.Record Site→Prop) : Prop := by
  classical
  let mean := fun (f : Ω→Rat) => FractionalClipping.total xs (fun o=>w o*f o)
  exact
    (∀ p∈m.grid, within (mean (fun o=>m.actual (S o) (T o) p)) (m.reference p .free) absErr) ∧
    (∀ d∈m.dirs, ∀ p∈m.grid, ∀ F, feasible d p F → ∀ j : Nat, j≤2 →
      let scale := (1/(m.n:Rat))^(occurrences F).length
      let obs := fun o=> if actualRecord d p (S o) (T o)=F then
          (FractionalClipping.total (m.line d p) (m.actual (S o) (T o))/(m.n:Rat))^j else 0
      within (mean obs) (scale*m.recordDensity d p F*(m.lineReference d p F)^j) (scale*absErr)) ∧
    (∀ d∈m.dirs, ∀ p u : Site, aligned d p u=true → u≠p →
      let a := ProbeGraph.axisOf p u
      within (mean (fun o=>vacancy m.heavy (S o) (T o) a)) (1-m.occupancy a) absErr) ∧
    (∀ d∈m.dirs, ∀ p u : Site, aligned d p u=true → u≠p → ∀ j : Nat, 1≤j → j≤2 →
      let a := ProbeGraph.axisOf p u
      let obs := fun o=>axisLoad m.heavy (S o) (T o) m.grid (m.raw (S o) (T o)) a/(m.n:Rat)
      within (mean (fun o=>(obs o)^j)) ((1-m.occupancy a)*(m.axisReference d a)^j) absErr)

end ThirdLayer

end NoFourCircle


namespace NoFourCircle
namespace ThirdLayer

noncomputable local instance : DecidableEq (LineRecords.Record Site) := Classical.typeDecidableEq _
open FractionalClipping

/-- Expand the second moment on a single frozen record event, with no
division by its probability. This remains valid for a zero-mass record. -/
private theorem one_record_bound {Ω : Type} (xs : List Ω) (w : Ω→Rat) (hit : Ω→Bool)
    (X : Ω→Rat) (mass center err : Rat) (hc : 0≤center)
    (mom : ∀ j : Nat, j≤2 → within (total xs (fun o=>w o*(if hit o then (X o)^j else 0)))
      (mass*center^j) err) :
    total xs (fun o=>w o*(if hit o then (X o-center)^2 else 0)) ≤ (1+2*center+center^2)*err := by
  let m := fun j : Nat=>total xs (fun o=>w o*(if hit o then (X o)^j else 0))
  have id : total xs (fun o=>w o*(if hit o then (X o-center)^2 else 0)) =
       m 2-2*center*m 1+center^2*m 0 := by
    unfold m
    clear mom
    induction xs with
    | nil => simp [total]; grind only
    | cons o xs ih =>
      cases h : hit o <;> simp only [total,List.map_cons,List.sum_cons,h,Bool.false_eq_true,
        if_false,if_true,Rat.pow_zero,Rat.pow_one] at * <;> grind only
  rw [id]
  have u := (mom 2 (by decide)).2
  have l := (mom 1 (by decide)).1
  have e := (mom 0 (by decide)).2
  change m 2 - mass*center^2≤err at u
  change -err≤m 1-mass*center^1 at l
  change m 0-mass*center^0≤err at e
  simp only [Rat.pow_one,Rat.pow_zero,Rat.mul_one] at l e
  have h₁ := Rat.mul_le_mul_of_nonneg_left l (show 0≤2*center by grind only)
  have h₀ := Rat.mul_le_mul_of_nonneg_left e (Rat.pow_nonneg (n:=2) hc)
  grind only

/-- Consequence of the full finite transfer statement for a fixed line
record of size s. The moment error is still multiplied by n^{-s}. -/
theorem Model.line_mse_of_comparison {Ω : Type} (m : Model) (xs : List Ω) (w : Ω→Rat)
    (S T : Ω→List Site) (err : Rat) (feasible : Direction→Site→LineRecords.Record Site→Prop)
    (comp : m.MomentComparison xs w S T err feasible)
    {d : Direction} {p : Site} {F : LineRecords.Record Site} (hd : d∈m.dirs)
    (hp : p∈m.grid) (hF : feasible d p F) (hc : 0≤m.lineReference d p F) :
    let Z := fun o=>total (m.line d p) (m.actual (S o) (T o))/(m.n:Rat)
    let D := m.lineReference d p F
    let scale := (1/(m.n:Rat))^(occurrences F).length
    total xs (fun o=> w o*(if actualRecord d p (S o) (T o)=F then (Z o-D)^2 else 0)) ≤
      (1+2*D+D^2)*(scale*err) := by
  classical
  dsimp only
  let Z := fun o=>total (m.line d p) (m.actual (S o) (T o))/(m.n:Rat)
  let hit := fun o=>decide (actualRecord d p (S o) (T o)=F)
  let scale := (1/(m.n:Rat))^(occurrences F).length
  have h := one_record_bound xs w hit Z (scale*m.recordDensity d p F) (m.lineReference d p F)
    (scale*err) hc (by
      intro j hj
      simpa only [hit,decide_eq_true_eq,Z,scale] using comp.2.1 d hd p hp F hF j hj)
  simpa only [hit,decide_eq_true_eq,Z,scale] using h

/-- The two-root result on a common axis uses one actual vacancy. Its
reference value a and load V come from the same reflection model. -/
theorem Model.axis_mse_of_comparison {Ω : Type} (m : Model) (xs : List Ω) (w : Ω→Rat)
    (S T : Ω→List Site) (err : Rat) (feasible : Direction→Site→LineRecords.Record Site→Prop)
    (comp : m.MomentComparison xs w S T err feasible)
    {d : Direction} {p u : Site} (hd : d∈m.dirs) (halign : aligned d p u=true) (hne : u≠p)
    (hV : 0≤m.axisReference d (ProbeGraph.axisOf p u)) :
    let a := ProbeGraph.axisOf p u
    let V := m.axisReference d a
    let Z := fun o=>axisLoad m.heavy (S o) (T o) m.grid (m.raw (S o) (T o)) a/(m.n:Rat)
    total xs (fun o=>w o*(Z o-vacancy m.heavy (S o) (T o) a*V)^2) ≤
      (1+2*V+V^2)*err := by
  let a := ProbeGraph.axisOf p u
  let Z := fun o=>axisLoad m.heavy (S o) (T o) m.grid (m.raw (S o) (T o)) a/(m.n:Rat)
  let I := fun o=>vacancy m.heavy (S o) (T o) a
  let V := m.axisReference d a
  have h₀ := (comp.2.2.1 d hd p u halign hne).2
  have h₁ := (comp.2.2.2 d hd p u halign hne 1 (by decide) (by decide)).1
  have h₂ := (comp.2.2.2 d hd p u halign hne 2 (by decide) (by decide)).2
  change total xs (fun o=>w o*I o)-(1-m.occupancy a)≤err at h₀
  change -err≤total xs (fun o=>w o*(Z o)^1)-(1-m.occupancy a)*V^1 at h₁
  change total xs (fun o=>w o*(Z o)^2)-(1-m.occupancy a)*V^2≤err at h₂
  simp only [Rat.pow_one] at h₁
  apply shared_vacancy_mse xs w Z I V (1-m.occupancy a) err hV (by grind only)
    (by grind only) (by grind only) (fun o _=>vacancy_idempotent _ _ _ _)
  intro o _
  have h := vacancy_times_load m.heavy (S o) (T o) m.grid (m.raw (S o) (T o)) a
  dsimp only [I,Z]
  rw [Rat.div_def,←Rat.mul_assoc,h]
end ThirdLayer

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess
open FiniteTypedHypergraph

/-- A successful history stores one list of newly accepted edges per
round. Failure discards all earlier blocks, as in the matching law. -/
abbrev Trace (G : FiniteTypedHypergraph) (t : Nat) :=
  Option {bs : List (List G.Edge) // bs.length=t}

def tracePrepend {G : FiniteTypedHypergraph} {t : Nat} (block : List G.Edge) :
    Trace G t → Trace G (t+1)
  | none => none
  | some bs => some ⟨block::bs.1,by simp [bs.2]⟩

def runTrace {G : FiniteTypedHypergraph} (s : State G) :
    (rounds : List (Round G)) → Draw (Trace G rounds.length)
  | [] => .pure (some ⟨[],rfl⟩)
  | r::rs => (drawChoices s r).bind fun b =>
    let P := Proposed s.live b
    let block := P.filter (fun e=>decide (Accept P b e))
    let next := step s b
    if degreeCheck next r.nextCap then
      (runTrace next rs).bind (fun t=>.pure (tracePrepend block t))
    else .pure none

def traceOutput {G : FiniteTypedHypergraph} {t : Nat} (prior : List G.Edge) :
    Trace G t → List G.Edge
  | none => []
  | some bs => prior++bs.1.flatten

/-- Both samplers use the same proposals, vertex coins and degree checks.
For every observable of the returned matching they give equal means. -/
theorem trace_faithful {G : FiniteTypedHypergraph} (s : State G) (hs : Sound s)
    (rs : List (Round G)) (f : List G.Edge→Rat) :
    (runRandom s hs rs).expect (fun z=>f z.1) =
    (runTrace s rs).expect (fun t=>f (traceOutput s.chosen t)) := by
  induction rs generalizing s with
  | nil => simp [runRandom,runTrace,Draw.expect,traceOutput]
  | cons r rs ih =>
    simp only [runRandom,runTrace,Draw.expect_bind]
    apply congrArg (Draw.expect · (drawChoices s r))
    funext b
    dsimp only
    split
    next hc =>
      rw [Draw.expect_bind,ih (step s b) (step_sound _ hs b)]
      apply congrArg (Draw.expect · (runTrace (step s b) rs))
      funext t
      cases t with
      | none => rfl
      | some u => simp [tracePrepend,traceOutput,Draw.expect,step,List.append_assoc]
    next => rfl

private theorem assignment_mem {T : Nat} (xs : List Nat) (k : Nat) :
    xs ∈ Nibble.assignments (List.range T) k ↔ xs.length=k ∧ ∀ i∈xs,i<T := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [Nibble.assignments]
  | succ k ih =>
    cases xs with
    | nil => simp [Nibble.assignments]
    | cons a as => simp [Nibble.assignments,ih]; grind

private theorem distinct_words (T k : Nat) : (Nibble.assignments (List.range T) k).Nodup := by
  induction k with
  | zero => simp [Nibble.assignments]
  | succ k ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro t _
      exact List.pairwise_map.mpr (ih.imp (by intro x y hn he; exact hn (List.cons.inj he).2))
    · apply List.nodup_range.imp
      intro i j hij x hx y hy he
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact hij (List.cons.inj he).1

/-- Deposit one unit in a single bin of a list with no repeated bins. -/
private theorem delta_sum {α : Type} [DecidableEq α] (xs : List α) (z : α)
    (nd : xs.Nodup) (hz : z∈xs) :
    FractionalClipping.total xs (fun a=>if z=a then (1:Rat) else 0)=1 := by
  have h := ProjectionMass.weighted_count xs [z] (fun _=>(1:Rat)) nd
    (by
      intro a ha
      have e : a=z := by simpa using ha
      exact e ▸ hz)
  change 1+0=_ at h
  rw [Rat.add_zero] at h
  apply Eq.trans _ h.symm
  unfold FractionalClipping.total
  congr 1
  apply List.map_congr_left
  intro a _
  by_cases e : z=a <;> simp [e,Rat.mul_one] <;> grind only

def traceTimes {G : FiniteTypedHypergraph} {T : Nat} (targets : List G.Edge)
    (tr : Trace G T) : Option (List Nat) :=
  match tr with
  | none => none
  | some bs => if G.includes targets bs.1.flatten then
      some (targets.map (fun e=>bs.1.findIdx (fun block=>decide (e∈block)))) else none

private theorem trace_classify {G : FiniteTypedHypergraph} {T : Nat} (targets : List G.Edge)
    (ne : targets≠[]) (tr : Trace G T) :
    indicator (G.includes targets (traceOutput [] tr)) =
    FractionalClipping.total (Nibble.assignments (List.range T) targets.length)
      (fun a=>if traceTimes targets tr=some a then 1 else 0) := by
  cases tr with
  | none =>
    have falseHit : G.includes targets []=false := by cases targets <;> simp_all [includes]
    simp only [traceOutput,falseHit,indicator,Bool.false_eq_true,if_false,traceTimes,reduceCtorEq,
      FractionalClipping.total_zero]
  | some bs =>
    cases h : G.includes targets bs.1.flatten with
    | false =>
      simp only [traceOutput,List.nil_append,h,indicator,Bool.false_eq_true,if_false,traceTimes,
        reduceCtorEq,FractionalClipping.total_zero]
    | true =>
      let time := fun e : G.Edge=>bs.1.findIdx (fun block=>decide (e∈block))
      have included : ∀e∈targets,e∈bs.1.flatten := by simpa [includes,List.all_eq_true] using h
      have mem : targets.map time∈Nibble.assignments (List.range T) targets.length := by
        apply (assignment_mem _ _).2
        refine ⟨List.length_map _,?_⟩
        intro i hi
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
        rw [←bs.2]
        apply List.findIdx_lt_length_of_exists
        obtain ⟨b,hb,heb⟩ := List.mem_flatten.mp (included e he)
        exact ⟨b,hb,decide_eq_true heb⟩
      simpa only [traceOutput,List.nil_append,h,indicator,if_true,traceTimes,Option.some.injEq,time]
        using (delta_sum _ _ (distinct_words T targets.length) mem).symm

private theorem expect_sum {α β : Type} (d : Draw α) (xs : List β) (f : α→β→Rat) :
    d.expect (fun o=>FractionalClipping.total xs (f o)) =
      FractionalClipping.total xs (fun x=>d.expect (fun o=>f o x)) := by
  induction d with
  | pure a => rfl
  | flip p h a b ia ib =>
    rw [Draw.expect,ia,ib,←FractionalClipping.total_factor,←FractionalClipping.total_factor,
      ←FractionalClipping.total_add]
    rfl

private theorem expect_atoms {α : Type} (d : Draw α) (f : α→Rat) :
    d.expect f = FractionalClipping.total d.atoms (fun z=>z.2*f z.1) := by
  induction d with
  | pure a => simp [Draw.expect,Draw.atoms,FractionalClipping.total,Rat.one_mul,Rat.add_zero]
  | flip p hp a b ia ib =>
    unfold FractionalClipping.total at *
    simp only [Draw.expect,Draw.atoms,List.map_append,ratSumAppend,List.map_map,Function.comp_def,ia,ib]
    simp only [Rat.mul_assoc,←FractionalClipping.total.eq_def, FractionalClipping.total_factor]

private theorem joint_as_sum {G : FiniteTypedHypergraph} (targets : List G.Edge)
    (xs : List (List G.Edge × Rat)) :
    G.jointSum targets xs = FractionalClipping.total xs
      (fun a=>a.2*indicator (G.includes targets a.1)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases e : G.includes targets a.1 <;>
      simp only [FiniteTypedHypergraph.jointSum,FractionalClipping.total,List.map_cons,
        List.sum_cons,indicator,e,Bool.false_eq_true,if_true,if_false,Rat.mul_one,Rat.mul_zero] at * <;> rw [ih]

/-- Exact terminal assignment decomposition for the actual aborted random
matching. For the empty family use FiniteTypedHypergraph.empty_inclusion. -/
theorem terminal_assignment_probability (G : FiniteTypedHypergraph) (rs : List (Round G))
    (targets : List G.Edge) (ne : targets≠[]) :
    G.inclusionProbability (matchingLaw G rs) targets =
      FractionalClipping.total (Nibble.assignments (List.range rs.length) targets.length)
      (fun a=>(runTrace (initial G) rs).expect
        (fun tr=>if traceTimes targets tr=some a then 1 else 0)) := by
  change G.jointSum targets _=_
  rw [joint_as_sum]
  change FractionalClipping.total _ _=_
  have e := expect_atoms (runRandom (initial G) (initial_sound G) rs)
    (fun z=>indicator (G.includes targets z.1))
  have q : FractionalClipping.total (matchingLaw G rs).atoms
      (fun a=>a.2*indicator (G.includes targets a.1)) =
      (runRandom (initial G) (initial_sound G) rs).expect (fun z=>indicator (G.includes targets z.1)) := by
    rw [e]; simp only [matchingLaw,FractionalClipping.total,List.map_map,Function.comp_def]
  rw [q,trace_faithful _ _ _ (fun M=>indicator (G.includes targets M))]
  change (runTrace (initial G) rs).expect (fun t=>indicator (G.includes targets (traceOutput [] t)))=_
  rw [show (fun t : Trace G rs.length=>indicator (G.includes targets (traceOutput [] t))) =
      (fun t=>FractionalClipping.total _ (fun a=>if traceTimes targets t=some a then 1 else 0)) from
        funext (fun t=>trace_classify targets ne t)]
  exact expect_sum _ _ _
end NibbleProcess

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess
open FiniteTypedHypergraph

def timeEvent (G : FiniteTypedHypergraph) (rs : List (Round G)) (targets : List G.Edge)
    (a : List Nat) := (runTrace (initial G) rs).expect
      (fun tr=>if traceTimes targets tr=some a then (1:Rat) else 0)

/-- Final algebraic step in the matching lemma. The hypotheses concern
the individual timetable events of the actual draw, with the same bounds
for every admissible numbered timetable. -/
theorem uniform_matching_of_timetables (G : FiniteTypedHypergraph) (rs : List (Round G))
    (w : Nat→Rat) (cutoff : Nat) (eps : Rat) (hp : 0≤eps)
    (intensity : 0≤((List.range rs.length).map w).sum)
    (paths : ∀ targets : List G.Edge, G.IsMatching targets → targets.length≤cutoff → targets≠[] →
      ∀ a∈Nibble.assignments (List.range rs.length) targets.length,
      (1-eps)*Nibble.product (a.map w)≤timeEvent G rs targets a ∧
        timeEvent G rs targets a≤(1+eps)*Nibble.product (a.map w)) :
    G.UniformMatchingLaw (matchingLaw G rs) (((List.range rs.length).map w).sum) eps cutoff := by
  refine ⟨intensity,hp,?_⟩
  intro targets hm hc
  by_cases z : targets=[]
  · subst targets; rw [G.empty_inclusion]; simp only [List.length_nil,Rat.pow_zero,Rat.mul_one]
    grind only
  · rw [terminal_assignment_probability G rs targets z]
    exact Nibble.assignment_envelope _ w targets.length (timeEvent G rs targets) _ _ (paths targets hm hc z)
end NibbleProcess

end NoFourCircle


namespace NoFourCircle
namespace LineRecords

def pairResponse {α : Type} (f g : α→Rat) : Record α→Rat
  | .empty => 1
  | .first u => f u
  | .second v => g v
  | .both u v => f u*g v

/-- On an ordinary line, averaging both marks including coincident ranks
gives a product. The conclusion uses the constant ordinary kernel. -/
theorem independent_pair {α : Type} (xs : List α) (p q : Rat) (f g : α→Rat) :
    expectation xs p q (fun _ _=>1) (pairResponse f g) =
      (1-p+p*average xs f)*(1-q+q*average xs g) := by
  have eq : average xs (fun u=>average xs (fun v=>f u*g v)) = average xs f*average xs g := by
    simp only [avg_scale]
    have e : (fun u=>f u*average xs g)=(fun u=>average xs g*f u) := by
      funext u; exact Rat.mul_comm _ _
    rw [e,avg_scale,Rat.mul_comm]
  unfold expectation
  simp only [pairResponse,Rat.one_mul,Rat.mul_one,eq]
  grind only

end LineRecords

namespace ThirdLayer

def Model.markSurvival (m : Model) (p u : Site) : Rat :=
  if p=u then 1 else 1-m.occupancy (ProbeGraph.axisOf p u)

private theorem response_on_ordinary (m : Model) (p : Site) (d : Direction) (h : special d=false)
    (r : LineRecords.Record Site) :
    m.response d p r true none =
      LineRecords.pairResponse (m.markSurvival p) (m.markSurvival p) r := by
  cases r with
  | empty => simp [Model.response,occurrences,Nibble.product,h,LineRecords.pairResponse,Rat.mul_one]
  | first u | second u =>
    by_cases z : u=p <;> simp [Model.response,occurrences,Nibble.product,h,LineRecords.pairResponse,
      Model.markSurvival,z,Ne.symm, Rat.mul_one,Rat.one_mul] <;> grind only
  | both u v =>
    by_cases a : u=p <;> by_cases b : v=p <;>
      simp [Model.response,occurrences,Nibble.product,h,LineRecords.pairResponse,Model.markSurvival,
        a,b,Ne.symm,Rat.mul_one,Rat.one_mul] <;> grind only

/-- For the ordinary labels the two independent vacancy factors
integrate exactly on the finite reference line. The root itself is
ignored and the two marks may coincide. -/
theorem Model.ordinary_reference (m : Model) (p : Site) (d : Direction) (h : special d=false) :
    let P := m.first*m.lambda d p
    let Q := m.second*m.lambda d p
    let u := LineRecords.average (m.line d p) (m.markSurvival p)
    m.freeResponse d p = (1-P+P*u)*(1-Q+Q*u) := by
  dsimp only [Model.freeResponse]
  rw [show (fun r=>m.response d p r true none)=LineRecords.pairResponse (m.markSurvival p)
    (m.markSurvival p) from funext (response_on_ordinary m p d h)]
  have e : m.K d=fun _ _ => (1:Rat) := by funext x y; simp [Model.K,h]
  rw [e,LineRecords.independent_pair]
end ThirdLayer

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess
open FiniteTypedHypergraph

def acceptedBlock {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) :=
  (Proposed s.live b).filter (fun e=>decide (Accept (Proposed s.live b) b e))

private theorem every_true {α : Type} (t : Draw α) : t.every (fun _=>True) := by
  induction t with
  | pure _ => trivial
  | flip _ _ _ _ ih jh => exact ⟨ih,jh⟩

private theorem trace_live {G : FiniteTypedHypergraph} (s : State G) (rs : List (Round G)) :
    (runTrace s rs).every (fun t => match t with
      | none => True | some blocks => ∀ e∈blocks.1.flatten,e∈s.live) := by
  induction rs generalizing s with
  | nil => simp [runTrace,Draw.every]
  | cons r rs ih =>
    apply (Draw.every_bind ..).mpr
    apply Draw.every_imp _ (every_true (drawChoices s r))
    intro b _
    dsimp only
    split
    next =>
      apply (Draw.every_bind ..).mpr
      apply Draw.every_imp _ (ih (step s b))
      intro t ht
      cases t with
      | none => trivial
      | some bs =>
        change ∀ e∈(acceptedBlock s b)++bs.1.flatten,e∈s.live
        intro e he
        rcases List.mem_append.mp he with h|h
        · exact (List.mem_filter.mp (List.mem_filter.mp h).1).1
        · exact (List.mem_filter.mp (ht e h)).1
    next => trivial

/-- Read the required blocks in order. The empty plan succeeds exactly
on a successful branch with no rounds left. -/
def PlanSatisfied {α : Type} : List (List α)→List (List α)→Prop
  | [], [] => True
  | need::later, got::rest => (∀ e∈need,e∈got) ∧ PlanSatisfied later rest
  | _,_ => False

private theorem plan_membership {α : Type} {needs blocks : List (List α)}
    (h : PlanSatisfied needs blocks) : ∀e∈needs.flatten,e∈blocks.flatten := by
  induction needs generalizing blocks with
  | nil => simp
  | cons n ns ih =>
    cases blocks with
    | nil => exact False.elim h
    | cons b bs =>
      intro e he
      rcases List.mem_append.mp he with a|a
      · exact List.mem_append_left _ (h.1 e a)
      · exact List.mem_append_right _ (ih h.2 e a)

noncomputable def tracePlan {G : FiniteTypedHypergraph} {T : Nat} (plan : List (List G.Edge))
    (tr : Trace G T) : Rat := by
  classical
  exact match tr with
    | none => 0
    | some bs => if PlanSatisfied plan bs.1 then 1 else 0

def gate {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) (due future : List G.Edge) :=
  (∀e∈due,e∈acceptedBlock s b) ∧ (∀e∈future,e∈(step s b).live)

private instance {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) (due future : List G.Edge) :
    Decidable (gate s b due future) := by unfold gate; infer_instance

def pathProbability {G : FiniteTypedHypergraph} (s : State G) :
    List (Round G)→List (List G.Edge)→Rat
  | [],[] => 1
  | r::rs,due::later => (drawChoices s r).expect (fun b=>
      if degreeCheck (step s b) r.nextCap && decide (gate s b due later.flatten)
      then pathProbability (step s b) rs later else 0)
  | _,_ => 0

/-- The recursive path probability uses both the assigned target
cylinder and the degree test at every step. Their dependence is retained. -/
theorem path_probability_eq {G : FiniteTypedHypergraph} (s : State G) (rs : List (Round G))
    (plan : List (List G.Edge)) (len : plan.length=rs.length) :
    (runTrace s rs).expect (tracePlan plan)=pathProbability s rs plan := by
  classical
  induction rs generalizing s plan with
  | nil =>
    cases plan with
    | nil => simp [runTrace,Draw.expect,tracePlan,PlanSatisfied,pathProbability]
    | cons x xs => simp at len
  | cons r rs ih =>
    cases plan with
    | nil => simp at len
    | cons due later =>
      have lt : later.length=rs.length := by simpa using len
      rw [runTrace,Draw.expect_bind,pathProbability]
      apply congrArg (Draw.expect · (drawChoices s r))
      funext b
      dsimp only
      cases hc : degreeCheck (step s b) r.nextCap <;> simp only [Bool.false_eq_true,if_false,if_true,
        Bool.false_and,Bool.true_and,decide_eq_true_eq]
      · rfl
      · rw [Draw.expect_bind]
        by_cases hg : gate s b due later.flatten
        · rw [if_pos hg,←ih (step s b) later lt]
          apply congrArg (Draw.expect · (runTrace (step s b) rs))
          funext t
          cases t with
          | none => rfl
          | some bs =>
            simp only [Draw.expect,tracePlan,tracePrepend,PlanSatisfied]
            have u := hg.1
            unfold acceptedBlock at u
            by_cases v : PlanSatisfied later bs.1
            · rw [if_pos ⟨u,v⟩,if_pos v]
            · rw [if_neg (fun h=>v h.2),if_neg v]
        · rw [if_neg hg]
          rw [←Draw.expect_zero (runTrace (step s b) rs)]
          apply Draw.expect_congr_on
          apply Draw.every_imp _ (trace_live (step s b) rs)
          intro t ht
          cases t with
          | none => rfl
          | some bs =>
            simp only [Draw.expect,tracePlan,tracePrepend,PlanSatisfied]
            apply if_neg
            intro ok
            exact hg ⟨ok.1,fun e he=>ht e (plan_membership ok.2 e he)⟩

/-- On live target families with disjoint time classes, the path gate is
precisely the event used in the exact one-round joint probability. -/
theorem gate_iff_assigned {G : FiniteTypedHypergraph} (s : State G) (b : Choices G)
    (due future : List G.Edge) (live : ∀e∈future,e∈s.live) (separate : ∀e∈future,e∉due) :
    gate s b due future ↔ assigned s b (due++future) (fun e=>decide (e∈due)) := by
  constructor
  · intro hg e he
    rcases List.mem_append.mp he with a|a
    · simp only [a,decide_true,if_true]; exact (List.mem_filter.mp (hg.1 e a)).imp_right of_decide_eq_true
    · simp only [decide_eq_false (separate e a),Bool.false_eq_true,if_false]
      exact of_decide_eq_true (List.mem_filter.mp (hg.2 e a)).2
  · intro ha
    constructor
    · intro e he; apply List.mem_filter.mpr
      have t := ha e (List.mem_append_left _ he)
      simp only [he,decide_true,if_true] at t
      exact ⟨t.1,decide_eq_true t.2⟩
    · intro e he; apply List.mem_filter.mpr
      have t := ha e (List.mem_append_right _ he)
      simp only [decide_eq_false (separate e he),Bool.false_eq_true,if_false] at t
      exact ⟨live e he,decide_eq_true t⟩
end NibbleProcess

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess
open FiniteTypedHypergraph

private theorem trace_nodup {G : FiniteTypedHypergraph} (s : State G) (hs : Sound s) (rs : List (Round G)) :
    (runTrace s rs).every (fun t=>match t with
      | none => True | some bs=>(s.chosen++bs.1.flatten).Nodup) := by
  induction rs generalizing s with
  | nil => simpa [runTrace,Draw.every] using hs.1.1
  | cons r rs ih =>
    apply (Draw.every_bind ..).mpr
    apply Draw.every_imp _ (every_true (drawChoices s r))
    intro b _
    dsimp only
    split
    next =>
      apply (Draw.every_bind ..).mpr
      apply Draw.every_imp _ (ih (step s b) (step_sound s hs b))
      intro t ht
      cases t with
      | none => trivial
      | some bs => simpa only [Draw.every,tracePrepend,List.flatten_cons,step,List.append_assoc] using ht
    next => trivial

def bucket {α : Type} (pairs : List (Nat×α)) (t : Nat) :=
  (pairs.filter (fun q=>decide (q.1=t))).map Prod.snd

def buckets {α : Type} (pairs : List (Nat×α)) (start : Nat) : Nat→List (List α)
  | 0 => []
  | n+1 => bucket pairs start::buckets pairs (start+1) n

private theorem buckets_length {α : Type} (pairs : List (Nat×α)) (s n : Nat) :
    (buckets pairs s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [buckets,ih]

private theorem bucket_mem {α : Type} (pairs : List (Nat×α)) (s : Nat) (a : α) :
    a∈bucket pairs s ↔ (s,a)∈pairs := by
  constructor
  · intro h
    obtain ⟨⟨u,b⟩,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,v⟩ := List.mem_filter.mp hu
    change decide (u=s)=true at v
    have e := of_decide_eq_true v
    simpa only [e] using q
  · intro h
    exact List.mem_map.mpr ⟨(s,a),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

private def atRound {α : Type} (bs : List (List α)) (i : Nat) (e : α) :=
  ∃ b, bs[i]?=some b ∧ e∈b

private theorem bucket_plan_iff {α : Type} (pairs : List (Nat×α)) (s : Nat) (bs : List (List α)) :
    PlanSatisfied (buckets pairs s bs.length) bs ↔
      ∀ i e, (s+i,e)∈pairs → i<bs.length → atRound bs i e := by
  induction bs generalizing s with
  | nil => simp [buckets,PlanSatisfied]
  | cons b bs ih =>
    change ((∀ e∈bucket pairs s,e∈b) ∧ PlanSatisfied (buckets pairs (s+1) bs.length) bs) ↔ _
    rw [ih]
    simp only [bucket_mem]
    constructor
    · rintro ⟨first,more⟩ i e he hi
      cases i with
      | zero =>
        refine ⟨b,rfl,first e ?_⟩
        simpa using he
      | succ i =>
        obtain ⟨block,hb,hm⟩ := more i e (by simpa only [Nat.add_assoc,Nat.add_comm 1] using he)
          (by simpa using hi)
        exact ⟨block,by simpa using hb,hm⟩
    · intro all
      constructor
      · intro e he
        obtain ⟨block,hb,hm⟩ := all 0 e (by simpa using he) (by simp)
        have eq : b=block := by simpa using hb
        exact eq ▸ hm
      · intro i e he hi
        obtain ⟨block,hb,hm⟩ := all (i+1) e (by simpa only [Nat.add_assoc,Nat.add_comm 1] using he)
          (by simpa using hi)
        exact ⟨block,by simpa using hb,hm⟩

private theorem first_time {α : Type} [DecidableEq α] (bs : List (List α)) (t : Nat) (e : α)
    (nd : bs.flatten.Nodup) : atRound bs t e ↔
    e∈bs.flatten ∧ bs.findIdx (fun b=>decide (e∈b))=t := by
  induction bs generalizing t with
  | nil => simp [atRound]
  | cons b bs ih =>
    obtain ⟨_,nd',diff⟩ := List.nodup_append.mp nd
    cases t with
    | zero =>
      simp only [atRound,List.getElem?_cons_zero,Option.some.injEq,exists_eq_left',
        List.flatten_cons,List.mem_append,List.findIdx_cons]
      by_cases h : e∈b <;> simp [h]
    | succ t =>
      change atRound bs t e ↔ _
      rw [ih t nd']
      have dis : e∈bs.flatten → e∉b := fun f g=> diff e g e f rfl
      by_cases h : e∈b
      · have no : e∉bs.flatten := fun hx=>dis hx h
        simp [List.flatten_cons,List.findIdx_cons,h,no]
      · simp [List.flatten_cons,List.findIdx_cons,h]

private theorem zipped_times {α : Type} [DecidableEq α] (bs : List (List α)) (ts : List Nat)
    (es : List α) (len : ts.length=es.length) (nd : bs.flatten.Nodup) :
    (∀ q∈ts.zip es, atRound bs q.1 q.2) ↔
    (∀e∈es,e∈bs.flatten) ∧ es.map (fun e=>bs.findIdx (fun b=>decide (e∈b)))=ts := by
  induction ts generalizing es with
  | nil => cases es <;> simp_all
  | cons t ts ih =>
    cases es with
    | nil => simp at len
    | cons e es =>
      have hlen : ts.length=es.length := by simpa using len
      simp only [List.zip_cons_cons,List.forall_mem_cons,List.map_cons,List.cons.injEq,first_time _ _ _ nd]
      have h := ih es hlen
      simp only [first_time _ _ _ nd] at h
      grind only

/-- A valid word of acceptance times equals the corresponding block-wise
cylinder on the actual finite run. This joins the terminal partition
to the recursive history-dependent gated probability. -/
theorem time_event_is_path (G : FiniteTypedHypergraph) (rs : List (Round G))
    (targets : List G.Edge) (word : List Nat)
    (valid : word∈Nibble.assignments (List.range rs.length) targets.length) :
    timeEvent G rs targets word =
      pathProbability (initial G) rs (buckets (word.zip targets) 0 rs.length) := by
  have v := (assignment_mem word _).1 valid
  rw [←path_probability_eq _ _ _ (buckets_length ..)]
  unfold timeEvent
  apply Draw.expect_congr_on
  apply Draw.every_imp _ (trace_nodup (initial G) (initial_sound G) rs)
  intro tr ht
  cases tr with
  | none => simp [traceTimes,tracePlan]
  | some bs =>
    change ([]++bs.1.flatten).Nodup at ht
    have z := zipped_times bs.1 word targets v.1 (by simpa using ht)
    have cover : PlanSatisfied (buckets (word.zip targets) 0 rs.length) bs.1 ↔
        (∀ e∈targets,e∈bs.1.flatten) ∧ targets.map (fun e=>bs.1.findIdx (fun b=>decide (e∈b)))=word := by
      have lengthEq := congrArg (buckets (word.zip targets) 0) bs.2
      rw [←lengthEq,bucket_plan_iff,←z]
      simp only [Nat.zero_add]
      constructor
      · intro h q hq
        have hh : q.1∈word := List.of_mem_zip hq |>.1
        exact h q.1 q.2 hq (by rw [bs.2]; exact v.2 q.1 hh)
      · intro h i e hp _; exact h (i,e) hp
    classical
    unfold traceTimes tracePlan
    by_cases inc : G.includes targets bs.1.flatten=true
    · have t : ∀ e∈targets,e∈bs.1.flatten := by simpa [includes,List.all_eq_true] using inc
      simp only [inc,if_true,Option.some.injEq,cover]
      split
      next he => rw [if_pos ⟨t,he⟩]
      next he => rw [if_neg (fun v=>he v.2)]
    · have t : ¬∀ e∈targets,e∈bs.1.flatten := by simpa [includes,List.all_eq_true] using inc
      simp only [inc,if_false,reduceCtorEq,cover,t,false_and]
end NibbleProcess

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess
open FiniteTypedHypergraph

private theorem gated_error {α : Type} (tree : Draw α) (accept pass : α→Bool) :
    tree.expect (fun o=>indicator (accept o))-tree.expect (fun o=>indicator (!(pass o))) ≤
      tree.expect (fun o=>indicator (pass o && accept o)) ∧
    tree.expect (fun o=>indicator (pass o && accept o))≤tree.expect (fun o=>indicator (accept o)) := by
  induction tree with
  | pure a => cases ha : accept a <;> cases hb : pass a <;> simp [Draw.expect,indicator,ha,hb] <;> grind only
  | flip p hp a b ia ib =>
    have hp' : 0≤1-p := by have := hp.2; grind only
    have l₁ := Rat.mul_le_mul_of_nonneg_left ia.1 hp.1
    have l₂ := Rat.mul_le_mul_of_nonneg_left ib.1 hp'
    have u₁ := Rat.mul_le_mul_of_nonneg_left ia.2 hp.1
    have u₂ := Rat.mul_le_mul_of_nonneg_left ib.2 hp'
    simp only [Draw.expect]; grind only

/-- Relative post-check error from the *unconditional* probability of
degree failure on this history. No independence of checks and target
assignments is required. -/
theorem checked_gate_relative {G : FiniteTypedHypergraph} (s : State G) (r : Round G)
    (due future : List G.Edge) (base fail : Rat) (bp : 0<base)
    (pre : base≤(drawChoices s r).expect (fun b=>indicator (decide (gate s b due future))))
    (failure : (drawChoices s r).expect (fun b=>indicator (!(degreeCheck (step s b) r.nextCap)))≤fail) :
    let tree := drawChoices s r
    let mass := tree.expect (fun b=>indicator (decide (gate s b due future)))
    let checked := tree.expect (fun b=>indicator (degreeCheck (step s b) r.nextCap && decide (gate s b due future)))
    (1-fail/base)*mass≤checked ∧ checked≤mass := by
  dsimp only
  have h := gated_error (drawChoices s r) (fun b=>decide (gate s b due future))
    (fun b=>degreeCheck (step s b) r.nextCap)
  have z := Draw.expect_le (drawChoices s r) (fun _=>0)
    (fun b=>indicator (!(degreeCheck (step s b) r.nextCap))) (by
      intro b; cases degreeCheck (step s b) r.nextCap <;> simp [indicator] <;> grind only)
  rw [Draw.expect_zero] at z
  have pf := Rat.le_trans z failure
  have pr : 0≤fail/base := by rw [Rat.div_def]; exact Rat.mul_nonneg pf (Rat.le_of_lt (Rat.inv_pos.mpr bp))
  have m := Rat.mul_le_mul_of_nonneg_left pre pr
  rw [Rat.div_mul_cancel (Rat.ne_of_gt bp)] at m
  grind only

private theorem gated_future {α : Type} (tree : Draw α) (pass : α→Bool) (f : α→Rat) (l u : Rat)
    (continuation : ∀a,pass a=true → l≤f a ∧ f a≤u) :
    l*tree.expect (fun o=>indicator (pass o))≤tree.expect (fun o=>if pass o then f o else 0) ∧
    tree.expect (fun o=>if pass o then f o else 0)≤u*tree.expect (fun o=>indicator (pass o)) := by
  have lower := Draw.expect_le tree (fun o=>l*indicator (pass o)) (fun o=>if pass o then f o else 0) (by
    intro o; cases h : pass o with
    | false => simp [indicator,h,Rat.mul_zero]; exact Rat.le_refl
    | true => simpa only [indicator,h,if_true,Rat.mul_one] using (continuation o h).1)
  have upper := Draw.expect_le tree (fun o=>if pass o then f o else 0) (fun o=>u*indicator (pass o)) (by
    intro o; cases h : pass o with
    | false => simp [indicator,h,Rat.mul_zero]; exact Rat.le_refl
    | true => simpa only [indicator,h,if_true,Rat.mul_one] using (continuation o h).2)
  rw [Draw.expect_scale] at lower upper
  exact ⟨lower,upper⟩

/-- A finite round carries a degree test, a target block, and deterministic
lower and upper bounds for the checked event on each reachable live state. -/
structure TimedRound (G : FiniteTypedHypergraph) where
  round : Round G
  due : List G.Edge
  lower : Rat
  upper : Rat

def AdmissiblePath {G : FiniteTypedHypergraph} (initial : State G) :
    List (TimedRound G) → Prop
  | [] => True
  | t::ts =>
    let future := (ts.map TimedRound.due).flatten
    let test := fun b=> degreeCheck (step initial b) t.round.nextCap && decide (gate initial b t.due future)
    let checked := (drawChoices initial t.round).expect (fun b=>indicator (test b))
    0≤t.lower ∧ 0≤t.upper ∧ t.lower≤checked ∧ checked≤t.upper ∧
    ∀ b, test b=true → AdmissiblePath (step initial b) ts

/-- Exact propagation of finite relative bounds for the actual adaptive
matching, restricted only to histories that satisfy all checks thus far. -/
theorem path_envelope {G : FiniteTypedHypergraph} (s : State G) (ts : List (TimedRound G))
    (good : AdmissiblePath s ts)
    (nonnegative : ∀ t∈ts,0≤t.lower ∧ 0≤t.upper) :
    Nibble.product (ts.map TimedRound.lower)≤pathProbability s (ts.map TimedRound.round) (ts.map TimedRound.due) ∧
    pathProbability s (ts.map TimedRound.round) (ts.map TimedRound.due)≤Nibble.product (ts.map TimedRound.upper) := by
  have pos {A : Type} (xs : List A) (f : A→Rat) (h : ∀a∈xs,0≤f a) : 0≤Nibble.product (xs.map f) := by
    induction xs with
    | nil => change 0≤(1:Rat); grind only
    | cons a xs ih => exact Rat.mul_nonneg (h a (by simp)) (ih (fun b hb=>h b (List.mem_cons_of_mem _ hb)))
  induction ts generalizing s with
  | nil => change (1:Rat)≤1 ∧ (1:Rat)≤1; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | cons t ts ih =>
    obtain ⟨_,_,low,up,next⟩ := good
    have hp := fun a (ha : a∈ts)=>nonnegative a (List.mem_cons_of_mem _ ha)
    let test := fun b=>degreeCheck (step s b) t.round.nextCap &&
      decide (gate s b t.due (ts.map TimedRound.due).flatten)
    have h := gated_future (drawChoices s t.round) test
      (fun b=>pathProbability (step s b) (ts.map TimedRound.round) (ts.map TimedRound.due))
      (Nibble.product (ts.map TimedRound.lower)) (Nibble.product (ts.map TimedRound.upper))
      (fun b hb=>ih _ (next b hb) hp)
    have l := Rat.mul_le_mul_of_nonneg_right low (pos ts _ (fun a ha=>(hp a ha).1))
    have u := Rat.mul_le_mul_of_nonneg_right up (pos ts _ (fun a ha=>(hp a ha).2))
    simp only [List.map_cons,Nibble.product,pathProbability]
    dsimp only [test] at h
    grind only
end NibbleProcess

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess
open FiniteTypedHypergraph

/-- For a prescribed family of admissible target timetables, the global
inclusion estimate follows from checked conditional probabilities on
reachable histories and the products of their roundwise bounds. -/
theorem uniform_matching_from_rounds (G : FiniteTypedHypergraph) (rs : List (Round G))
    (w : Nat→Rat) (cutoff : Nat) (eps : Rat) (he : 0≤eps)
    (hp : 0≤((List.range rs.length).map w).sum)
    (bounds : ∀ es : List G.Edge, G.IsMatching es → es.length≤cutoff → es≠[] →
      ∀ a∈Nibble.assignments (List.range rs.length) es.length,
      ∃ ts : List (TimedRound G),
        ts.map TimedRound.round=rs ∧ ts.map TimedRound.due=buckets (a.zip es) 0 rs.length ∧
        AdmissiblePath (initial G) ts ∧ (∀ t∈ts,0≤t.lower ∧ 0≤t.upper) ∧
        (1-eps)*Nibble.product (a.map w)≤Nibble.product (ts.map TimedRound.lower) ∧
        Nibble.product (ts.map TimedRound.upper)≤(1+eps)*Nibble.product (a.map w)) :
    G.UniformMatchingLaw (matchingLaw G rs) (((List.range rs.length).map w).sum) eps cutoff := by
  apply uniform_matching_of_timetables G rs w cutoff eps he hp
  intro es hm hs ne a ha
  obtain ⟨ts,rounds,slots,good,pos,low,hi⟩ := bounds es hm hs ne a ha
  have r := path_envelope (initial G) ts good pos
  rw [rounds,slots] at r
  rw [time_event_is_path G rs es a ha]
  exact ⟨Rat.le_trans low r.1,Rat.le_trans r.2 hi⟩
end NibbleProcess

end NoFourCircle


namespace NoFourCircle
namespace NibbleProcess
open FiniteTypedHypergraph

/-- One checked timetable step with both corrections visible. The
denominator-cleared inequality uses the exact overlap of the actual live
graph and the actual degree check. The failure bound is unconditional
given the incoming history. -/
theorem checked_cylinder (G : FiniteTypedHypergraph) (s : State G) (hs : Sound s)
    (r : Round G) (due future : List G.Edge) (Q floor fail : Rat) (positive : 0<floor)
    (matching : G.IsMatching (due++future)) (live : ∀ e∈due++future,e∈s.live)
    (nonempty : ∀ e∈due++future,G.verticesOf e≠[])
    (common : ∀ e∈due++future, Nibble.product ((G.verticesOf e).map
      (fun v=>r.head s v*(1-r.proposal)^liveDegree G s v))=Q)
    (base : floor≤r.proposal^(s.live.countP (fun e=>decide (e∈due)))*Q^(due++future).length)
    (failure : (drawChoices s r).expect (fun b=>indicator (!(degreeCheck (step s b) r.nextCap)))≤fail) :
    let u := s.live.countP (fun e=>decide (e∈due))
    let baseWeight := r.proposal^u*Q^(due++future).length
    let z := (1-r.proposal)^(u+liveExcess G s (targetVertices G (due++future)))
    let checked := (drawChoices s r).expect (fun b=>
      indicator (degreeCheck (step s b) r.nextCap && decide (gate s b due future)))
    (1-fail/floor)*baseWeight≤checked*z ∧ checked*z≤baseWeight := by
  let rule := fun e : G.Edge=>decide (e∈due)
  let mass := (drawChoices s r).expect (fun b=>indicator (decide (gate s b due future)))
  let u := s.live.countP rule
  let z := (1-r.proposal)^(u+liveExcess G s (targetVertices G (due++future)))
  let target := r.proposal^u*Q^(due++future).length
  let checked := (drawChoices s r).expect (fun b=>
    indicator (degreeCheck (step s b) r.nextCap && decide (gate s b due future)))
  have dis := (List.nodup_append.mp matching.1).2.2
  have ev : (fun b=>indicator (decide (gate s b due future))) =
      (fun b=>indicator (decide (assigned s b (due++future) rule))) := by
    funext b
    apply congrArg indicator
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using (gate_iff_assigned s b due future
      (fun e he=>live _ (List.mem_append_right _ he))
      (fun e hi hj=>dis e hj e hi rfl))
  have id := actual_assignment_identity G s hs.2.1 r (due++future) rule Q matching live nonempty
    (fun e h=>List.mem_append_left _ (of_decide_eq_true h)) common
  have eq : mass*z=target := by dsimp only [mass]; rw [ev]; exact id
  have massPos : 0≤mass := by
    rw [←Draw.expect_zero (drawChoices s r)]
    exact Draw.expect_le _ _ _ (by intro b; unfold indicator; split <;> grind only)
  have hz : 0≤z := Rat.pow_nonneg (show 0≤1-r.proposal by have h:=r.proposalValid.2; grind only)
  have hz' : z≤1 := by
    have h := Nibble.powerDown (1-r.proposal) (by have p:=r.proposalValid.2; grind only)
      (by have p:=r.proposalValid.1; grind only) 0 (u+liveExcess G s (targetVertices G (due++future))) (Nat.zero_le _)
    simpa only [Rat.pow_zero] using h
  have m := Rat.mul_le_mul_of_nonneg_left hz' massPos
  have lb : floor≤mass := by
    change floor≤target at base
    rw [Rat.mul_one,eq] at m
    exact Rat.le_trans base m
  have q := checked_gate_relative s r due future floor fail positive lb failure
  change (1-fail/floor)*mass≤checked ∧ checked≤mass at q
  have l := Rat.mul_le_mul_of_nonneg_right q.1 hz
  have up := Rat.mul_le_mul_of_nonneg_right q.2 hz
  change (1-fail/floor)*target≤checked*z ∧ checked*z≤target
  rw [Rat.mul_assoc,eq] at l
  rw [eq] at up
  exact ⟨l,up⟩
end NibbleProcess

end NoFourCircle

