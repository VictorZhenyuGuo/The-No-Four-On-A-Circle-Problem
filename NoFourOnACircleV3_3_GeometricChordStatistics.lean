import NoFourOnACircleV3_3_GeometricChordRows

/-! # Actual finite-set chord statistics and their exact row identities -/
namespace NoFourCircle.GeometricChords
open ChordEnergy
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

/-- Sum of the squared lengths of all actual unordered horizontal chords. -/
def Q (X : Finset GridPoint) : ℝ :=
  ∑z∈chords X,((z.1.x:ℝ)-z.2.x)^2

/-- Horizontal chord endpoints in a column, counted once for each incident chord. -/
def endpointWeight (X : Finset GridPoint) (j : ℤ) : ℕ :=
  ∑z∈chords X,((if z.1.x=j then 1 else 0)+(if z.2.x=j then 1 else 0))

theorem Q_row {n} (y : ℕ) (r : SmallRow n) : Q (rowPoints y r)=(squaredLength r:ℝ) := by
  rw [Q,row_chords]
  cases r with
  | empty => simp [rowChords,squaredLength]
  | one a => simp [rowChords,squaredLength]
  | two a b hab =>
    simp only [rowChords,Finset.sum_singleton]
    change ((a.val:ℝ)-b.val)^2=(((a.val:ℤ)-b.val)*((a.val:ℤ)-b.val):ℤ)
    push_cast
    ring
  | three a b c hab hbc =>
    have ab : (a:ℤ)≠(b:ℤ):=by exact_mod_cast ne_of_lt hab
    have bc : (b:ℤ)≠(c:ℤ):=by exact_mod_cast ne_of_lt hbc
    simp [rowChords,Prod.mk.injEq,GridPoint.mk.injEq,ab,bc]
    change ((a.val:ℝ)-b.val)^2+(((a.val:ℝ)-c.val)^2+((b.val:ℝ)-c.val)^2)=
      ((((a.val:ℤ)-b.val)*((a.val:ℤ)-b.val)+((a.val:ℤ)-c.val)*((a.val:ℤ)-c.val)+
        ((b.val:ℤ)-c.val)*((b.val:ℤ)-c.val)):ℤ)
    push_cast
    ring

theorem endpointWeight_row {n} (y j : ℕ) (r : SmallRow n) :
    endpointWeight (rowPoints y r) j=(endpoints r).count j := by
  rw [endpointWeight,row_chords]
  cases r with
  | empty => rfl
  | one a => rfl
  | two a b hab => simp [rowChords,endpoints,List.count_cons,Nat.add_comm]
  | three a b c hab hbc =>
    have ab : (a:ℤ)≠(b:ℤ):=by exact_mod_cast ne_of_lt hab
    have bc : (b:ℤ)≠(c:ℤ):=by exact_mod_cast ne_of_lt hbc
    simp [rowChords,endpoints,Prod.mk.injEq,GridPoint.mk.injEq,ab,bc,List.count_cons]
    omega

/-- Q computed from the actual finite point set equals the old row statistic. -/
theorem Q_points {n} (y : ℕ) (rs : List (SmallRow n)) : Q (points y rs)=(totalSquaredLength rs:ℝ) := by
  induction rs generalizing y with
  | nil =>
    change Q ∅=((0:ℤ):ℝ)
    simp [Q,chords]
  | cons r rs ih =>
    rw [Q,chord_union,Finset.sum_union (chord_disjoint y r rs)]
    change Q (rowPoints y r)+Q (points (y+1) rs)=_
    rw [Q_row,ih]
    change (squaredLength r:ℝ)+(totalSquaredLength rs:ℝ)=((squaredLength r+totalSquaredLength rs:ℤ):ℝ)
    exact (Int.cast_add ..).symm

/-- The actual endpoint multiplicities equal the old row column weights. -/
theorem endpointWeight_points {n} (y j : ℕ) (rs : List (SmallRow n)) :
    endpointWeight (points y rs) j=columnWeight rs j := by
  induction rs generalizing y with
  | nil => simp [endpointWeight,points,chords,columnWeight]
  | cons r rs ih =>
    rw [endpointWeight,chord_union,Finset.sum_union (chord_disjoint y r rs)]
    change endpointWeight (rowPoints y r) j+endpointWeight (points (y+1) rs) j=_
    rw [endpointWeight_row,ih]
    simp only [columnWeight,List.flatMap_cons,List.count_append]

/-- The actual long chords; no length is identified with another equal length. -/
def longChords (n : ℕ) (X : Finset GridPoint) : Finset (GridPoint×GridPoint) :=
  (chords X).filter (fun z=>(n:ℝ)^2≤Real.log n*((z.1.x:ℝ)-z.2.x)^2)

theorem long_energy {n : ℕ} (hn : 3≤n) (X : Finset GridPoint) :
    (n:ℝ)^2*((longChords n X).card:ℝ)≤Real.log n*Q X := by
  have lp : 0≤Real.log (n:ℝ):=Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have each := Finset.sum_le_sum (s:=longChords n X) (f:=fun _=>(n:ℝ)^2)
    (g:=fun z=>Real.log n*((z.1.x:ℝ)-z.2.x)^2)
    (fun z hz=>(Finset.mem_filter.mp hz).2)
  have sub := Finset.sum_le_sum_of_subset_of_nonneg
    (show longChords n X⊆chords X from Finset.filter_subset ..)
    (fun z _ _=>mul_nonneg lp (sq_nonneg ((z.1.x:ℝ)-z.2.x)))
  have bound:=each.trans sub
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm ((longChords n X).card:ℝ),
    ←Finset.mul_sum,Q] using bound

end
end NoFourCircle.GeometricChords
