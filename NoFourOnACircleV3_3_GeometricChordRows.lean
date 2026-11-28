import NoFourOnACircleV3_3_ChordLengths
import NoFourOnACircleV3_2_EuclideanSemantics

/-! # Exact finite-set representation of admissible grid rows -/
namespace NoFourCircle.GeometricChords
open ChordEnergy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

/-- The actual finite set of points in one encoded row. -/
def rowPoints {n : ℕ} (y : ℕ) (r : SmallRow n) : Finset GridPoint :=
  r.columns.toFinset.image (fun x : ℕ => (⟨(x:ℤ),(y:ℤ)⟩:GridPoint))

/-- The actual finite set represented by successive rows. -/
def points {n : ℕ} (y : ℕ) : List (SmallRow n) → Finset GridPoint
  | [] => ∅
  | r::rs => rowPoints y r ∪ points (y+1) rs

private theorem columns_nodup {n} (r : SmallRow n) : r.columns.Nodup := by
  cases r with
  | empty => simp [SmallRow.columns]
  | one a => simp [SmallRow.columns]
  | two a b hab => simp [SmallRow.columns,ne_of_lt hab]
  | three a b c hab hbc => simp [SmallRow.columns,ne_of_lt hab,ne_of_lt hbc,ne_of_lt (hab.trans hbc)]

theorem rowPoints_card {n} (y : ℕ) (r : SmallRow n) : (rowPoints y r).card=r.columns.length := by
  rw [rowPoints,Finset.card_image_of_injective]
  · exact List.toFinset_card_of_nodup (columns_nodup r)
  · intro a b eq
    exact Int.ofNat_inj.mp (congrArg GridPoint.x eq)

theorem rowPoints_height {n y} {r : SmallRow n} {p : GridPoint} (h : p∈rowPoints y r) : p.y=y := by
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp h
  rfl

theorem points_height {n y} {rs : List (SmallRow n)} {p : GridPoint} (h : p∈points y rs) : (y:ℤ)≤p.y := by
  induction rs generalizing y with
  | nil => simp [points] at h
  | cons r rs ih =>
    rcases Finset.mem_union.mp h with h|h
    · rw [rowPoints_height h]
    · have z:=ih h
      omega

theorem row_tail_disjoint {n} (y : ℕ) (r : SmallRow n) (rs : List (SmallRow n)) :
    Disjoint (rowPoints y r) (points (y+1) rs) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have eq:=rowPoints_height hp
  have ge:=points_height hq
  omega

theorem points_card {n} (y : ℕ) (rs : List (SmallRow n)) : (points y rs).card=rowPointsCount rs := by
  induction rs generalizing y with
  | nil => rfl
  | cons r rs ih =>
    rw [points,Finset.card_union_of_disjoint (row_tail_disjoint y r rs),rowPoints_card,ih]
    rfl

theorem points_subset {n} (X : Finset GridPoint) (y : ℕ) (rs : List (SmallRow n))
    (inside : RowsContained (fun p=>p∈X) y rs) : points y rs⊆X := by
  induction rs generalizing y with
  | nil => simp [points]
  | cons r rs ih =>
    apply Finset.union_subset
    · intro p hp
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
      exact inside.1 x (List.mem_toFinset.mp hx)
    · exact ih (y+1) inside.2

/-- Every actual admissible finite grid set has an exact row representation,
with no loss of points and no additional hypothesis on its row choices. -/
theorem representation {n : ℕ} (X : Finset GridPoint)
    (box : X⊆(squarePoints n).toFinset) (legal : IsAdmissible X.toList) :
    ∃rs : List (SmallRow n),rs.length=n ∧
      RowsContained (fun p=>p∈X) 0 rs ∧ points 0 rs=X ∧ rowPointsCount rs=X.card := by
  let A:=(squarePoints n).filter (fun p=>decide (p∈X))
  have seteq : A.toFinset=X := by
    ext p
    simp only [A,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hp=>⟨List.mem_toFinset.mp (box hp),hp⟩⟩
  have nd : A.Nodup:=(gridRows_nodup n 0 n).filter _
  have size : A.length=X.card := by rw [←seteq,List.toFinset_card_of_nodup nd]
  have law : ∀ (p q r s : GridPoint), p ∈ X → q ∈ X → r ∈ X → s ∈ X → ¬Forbidden p q r s := by
    intro p q r s hp hq hr hs
    exact legal.2 p (Finset.mem_toList.mpr hp) q (Finset.mem_toList.mpr hq)
      r (Finset.mem_toList.mpr hr) s (Finset.mem_toList.mpr hs)
  obtain ⟨rs,len,inside,count⟩:=rows_of_grid_selection (fun p=>p∈X) law n 0 A List.filter_sublist
    (fun p hp=>by rw [←seteq];exact List.mem_toFinset.mpr hp)
  have counts : rowPointsCount rs=X.card:=count.trans size
  have eq : points 0 rs=X:=Finset.eq_of_subset_of_card_le (points_subset X 0 rs inside)
    (by rw [points_card,counts])
  exact ⟨rs,len,inside,eq,counts⟩

/-- Ordered representatives of unordered horizontal chords: left endpoint first. -/
def chords (X : Finset GridPoint) : Finset (GridPoint×GridPoint) :=
  (X×ˢX).filter (fun z=>z.1.y=z.2.y ∧ z.1.x<z.2.x)

@[simp] theorem mem_chords {X : Finset GridPoint} {p q : GridPoint} :
    (p,q)∈chords X ↔ p∈X ∧ q∈X ∧ p.y=q.y ∧ p.x<q.x := by
  simp [chords,and_assoc]

theorem chord_union {n} (y : ℕ) (r : SmallRow n) (rs : List (SmallRow n)) :
    chords (points y (r::rs))=chords (rowPoints y r)∪chords (points (y+1) rs) := by
  ext z
  rcases z with ⟨p,q⟩
  simp only [mem_chords,points,Finset.mem_union]
  constructor
  · rintro ⟨hp|hp,hq|hq,eq,lt⟩
    · exact Or.inl ⟨hp,hq,eq,lt⟩
    · have a:=rowPoints_height hp;have b:=points_height hq;omega
    · have a:=rowPoints_height hq;have b:=points_height hp;omega
    · exact Or.inr ⟨hp,hq,eq,lt⟩
  · rintro (⟨hp,hq,eq,lt⟩|⟨hp,hq,eq,lt⟩)
    · exact ⟨Or.inl hp,Or.inl hq,eq,lt⟩
    · exact ⟨Or.inr hp,Or.inr hq,eq,lt⟩

theorem chord_disjoint {n} (y : ℕ) (r : SmallRow n) (rs : List (SmallRow n)) :
    Disjoint (chords (rowPoints y r)) (chords (points (y+1) rs)) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨p,q⟩ hp hq
  exact Finset.disjoint_left.mp (row_tail_disjoint y r rs) (mem_chords.mp hp).1 (mem_chords.mp hq).1

/-- The row's list of actual chords, each occurring once. -/
def rowChords {n : ℕ} (y : ℕ) : SmallRow n → Finset (GridPoint×GridPoint)
  | .empty => ∅
  | .one _ => ∅
  | .two a b _ => {(⟨a,y⟩,⟨b,y⟩)}
  | .three a b c _ _ => {(⟨a,y⟩,⟨b,y⟩),(⟨a,y⟩,⟨c,y⟩),(⟨b,y⟩,⟨c,y⟩)}

theorem row_chords {n} (y : ℕ) (r : SmallRow n) : chords (rowPoints y r)=rowChords y r := by
  ext z
  rcases z with ⟨p,q⟩
  cases r with
  | empty => simp [rowPoints,SmallRow.columns,rowChords,chords]
  | one a =>
    simp only [mem_chords,rowPoints,SmallRow.columns,List.toFinset_cons,List.toFinset_nil,
      Finset.image_insert,Finset.image_empty,Finset.mem_insert,Finset.notMem_empty,or_false,rowChords]
    simp only [iff_false,not_and]
    rintro rfl rfl _
    exact lt_irrefl _
  | two a b hab =>
    have ab : (a:ℤ)<(b:ℤ):=by exact_mod_cast hab
    simp only [mem_chords,rowPoints,SmallRow.columns,List.toFinset_cons,List.toFinset_nil,
      Finset.image_insert,Finset.image_empty,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,or_false,rowChords,Prod.mk.injEq]
    constructor
    · rintro ⟨hp|hp,hq|hq,eq,lt⟩ <;> subst p <;> subst q <;> simp_all
      all_goals omega
    · rintro ⟨rfl,rfl⟩
      exact ⟨Or.inl rfl,Or.inr rfl,rfl,ab⟩
  | three a b c hab hbc =>
    have ab : (a:ℤ)<(b:ℤ):=by exact_mod_cast hab
    have bc : (b:ℤ)<(c:ℤ):=by exact_mod_cast hbc
    have ac:=ab.trans bc
    simp only [mem_chords,rowPoints,SmallRow.columns,List.toFinset_cons,List.toFinset_nil,
      Finset.image_insert,Finset.image_empty,Finset.mem_insert,Finset.mem_singleton,Finset.notMem_empty,or_false,rowChords,Prod.mk.injEq]
    constructor
    · rintro ⟨hp|hp|hp,hq|hq|hq,eq,lt⟩ <;> subst p <;> subst q <;> simp_all
      all_goals omega
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp_all

end
end NoFourCircle.GeometricChords
