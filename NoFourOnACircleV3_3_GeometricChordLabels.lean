import NoFourOnACircleV3_3_GeometricChordPaper

/-! # The actual finite sets of horizontal and vertical chord labels -/
namespace NoFourCircle.GeometricChords
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- The manuscript's Sigma(X): actual abscissa sums of horizontal chords. -/
def chordLabels (X : Finset GridPoint) : Finset ℤ :=
  (chords X).image (fun z=>z.1.x+z.2.x)

/-- The ordinate sums of vertical chords, obtained by coordinate interchange. -/
def verticalLabels (X : Finset GridPoint) : Finset ℤ :=
  chordLabels (X.image transpose)

theorem chordLabels_row {n} (y : ℕ) (r : SmallRow n) :
    chordLabels (rowPoints y r)=(r.sums.map Int.ofNat).toFinset := by
  unfold chordLabels
  rw [row_chords]
  cases r <;> simp [rowChords,SmallRow.sums]

/-- The encoded labels are precisely the geometric chord-label set. -/
theorem chordLabels_points {n} (y : ℕ) (rs : List (SmallRow n)) :
    chordLabels (points y rs)=((rowChordSums rs).map Int.ofNat).toFinset := by
  induction rs generalizing y with
  | nil => simp [chordLabels,chords,points,rowChordSums]
  | cons r rs ih =>
    unfold chordLabels at *
    rw [chord_union,Finset.image_union]
    change chordLabels (rowPoints y r) ∪ _ = _
    rw [chordLabels_row,ih]
    simp [rowChordSums,List.map_append]

theorem chordLabels_card {n} (P : GridPoint→Prop)
    (legal : ∀p q r s,P p→P q→P r→P s→¬Forbidden p q r s)
    (y : ℕ) (rs : List (SmallRow n)) (inside : RowsContained P y rs) :
    (chordLabels (points y rs)).card=(rowChordSums rs).length := by
  rw [chordLabels_points,List.toFinset_card_of_nodup]
  · exact List.length_map Int.ofNat
  · exact (rowChordSums_nodup P legal y rs inside).map Int.ofNat_injective

/-- The number of unused labels is bounded by the actual point-set deficit. -/
theorem finite_unused_labels_bound {n : ℕ} (hn : 2≤n) (X : Finset GridPoint)
    (box : X⊆(squarePoints n).toFinset) (legal : IsAdmissible X.toList) :
    ((2*n-3-(chordLabels X).card:ℕ):ℝ)≤5*(n:ℝ)-3-2*(X.card:ℝ) := by
  obtain ⟨rs,len,inside,eq,count⟩:=representation X box legal
  have law : ∀ (p q r s : GridPoint), p ∈ X → q ∈ X → r ∈ X → s ∈ X → ¬Forbidden p q r s := by
    intro p q r s hp hq hr hs
    exact legal.2 p (Finset.mem_toList.mpr hp) q (Finset.mem_toList.mpr hq)
      r (Finset.mem_toList.mpr hr) s (Finset.mem_toList.mpr hs)
  have card:=chordLabels_card (fun p=>p∈X) law 0 rs inside
  rw [eq] at card
  rw [card,←count]
  exact unused_labels_bound hn (fun p=>p∈X) law rs len inside

/-- A literal finite-set version of both label-saturation conclusions in the
introduction.  Near-extremal size is the only asymptotic assumption. -/
theorem paper_label_saturation (X : ℕ→Finset GridPoint)
    (box : ∀n,X n⊆(squarePoints n).toFinset)
    (legal : ∀n,EuclideanSemantics.CapacityAdmissible (X n).toList)
    (size : Tendsto (fun n : ℕ=>((X n).card:ℝ)/(n:ℝ)) atTop (nhds (5/2:ℝ))) :
    Tendsto (fun n : ℕ=>((2*n-3-(chordLabels (X n)).card:ℕ):ℝ)/(n:ℝ)) atTop (nhds (0:ℝ)) ∧
    Tendsto (fun n : ℕ=>((2*n-3-(verticalLabels (X n)).card:ℕ):ℝ)/(n:ℝ)) atTop (nhds (0:ℝ)) := by
  have adm n : IsAdmissible (X n).toList:=
    (EuclideanSemantics.admissible_iff_capacity _).mpr (legal n)
  have law : ∀ (n : ℕ) (p q r s : GridPoint), p ∈ X n → q ∈ X n → r ∈ X n → s ∈ X n → ¬Forbidden p q r s := by
    intro n p q r s hp hq hr hs
    exact (adm n).2 p (Finset.mem_toList.mpr hp) q (Finset.mem_toList.mpr hq)
      r (Finset.mem_toList.mpr hr) s (Finset.mem_toList.mpr hs)
  constructor
  · choose rs len inside eq count using fun n=>representation (X n) (box n) (adm n)
    have card n : (chordLabels (X n)).card=(rowChordSums (rs n)).length := by
      rw [←eq n]
      exact chordLabels_card (fun p=>p∈X n) (law n) 0 (rs n) (inside n)
    have h:=label_saturation rs (fun n p=>p∈X n) law len inside (by simpa only [count] using size)
    simpa only [card] using h
  · choose cs len inside eq count using fun n=>column_representation (X n) (box n) (adm n)
    have trlaw : ∀n p q r s,transpose p∈X n→transpose q∈X n→transpose r∈X n→transpose s∈X n→¬Forbidden p q r s := by
      intro n p q r s hp hq hr hs bad
      exact law n _ _ _ _ hp hq hr hs ((forbidden_transpose p q r s).mpr bad)
    have card n : (verticalLabels (X n)).card=(rowChordSums (cs n)).length := by
      unfold verticalLabels
      rw [←eq n]
      exact chordLabels_card (fun p=>transpose p∈X n) (trlaw n) 0 (cs n) (inside n)
    have h:=column_label_saturation cs (fun n p=>p∈X n) law len inside (by simpa only [count] using size)
    simpa only [card] using h

end
end NoFourCircle.GeometricChords
