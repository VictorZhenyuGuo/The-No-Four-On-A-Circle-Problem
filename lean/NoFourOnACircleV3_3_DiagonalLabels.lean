import NoFourOnACircleV3_3_DiagonalCardinality

/-! Actual rising-diagonal bisector labels and the resource count behind 5/3. -/
namespace NoFourCircle.DiagonalOverview
open scoped BigOperators
open RootTestGeometry TwoColourPopulation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1400000

def OnePerDiagonal (S : Finset GridPoint) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, parallel (JointPattern.Grid.dir .rising) p q → p=q

/-- For a chord parallel to (1,1), its perpendicular bisector has equation
`x+y=diagonalLabel (p,q)`. -/
def diagonalLabel (pq : GridPoint × GridPoint) : ℤ := pq.1.x + pq.2.y

def diagonalLabels (S : Finset GridPoint) : Finset ℤ :=
  (geometricOldChords S S).image diagonalLabel

private def crossLabels (S T : Finset GridPoint) : Finset ℤ :=
  (geometricOldChords S T).image diagonalLabel

theorem diagonal_label_symmetric {p q : GridPoint}
    (h : parallel (JointPattern.Grid.dir .rising) p q) :
    diagonalLabel (p,q) = diagonalLabel (q,p) := by
  simp only [parallel,JointPattern.Grid.dir,one_mul] at h
  dsimp [diagonalLabel]
  omega

/-- The label is the literal geometric bisector intercept, not a surrogate count. -/
theorem diagonal_label_axis {p q : GridPoint} (ne : p≠q)
    (h : parallel (JointPattern.Grid.dir .rising) p q) :
    ProbeGraph.axisOf (p.x,p.y) (q.x,q.y) =
      (fun v => v.1+v.2=2*diagonalLabel (p,q)) := by
  have par : q.y-p.y=q.x-p.x := by simpa [parallel,JointPattern.Grid.dir] using h
  have nx : q.x-p.x≠0 := by
    intro zero
    apply ne
    cases p; cases q
    dsimp only at par zero
    congr <;> omega
  funext v
  apply propext
  change (q.x-p.x)*(v.1-p.x-q.x)+(q.y-p.y)*(v.2-p.y-q.y)=0 ↔ _
  rw [par]
  have factor : (q.x-p.x)*(v.1-p.x-q.x)+(q.x-p.x)*(v.2-p.y-q.y) =
      (q.x-p.x)*(v.1+v.2-2*(p.x+q.y)) := by
    have py : p.y=q.y-q.x+p.x := by omega
    rw [py]; ring
  rw [factor,mul_eq_zero,or_iff_right nx]
  dsimp [diagonalLabel]
  omega

private theorem rising_trans {p q u : GridPoint}
    (hp : parallel (JointPattern.Grid.dir .rising) p u)
    (hq : parallel (JointPattern.Grid.dir .rising) q u) :
    parallel (JointPattern.Grid.dir .rising) p q := by
  simp only [parallel,JointPattern.Grid.dir,one_mul] at *
  omega

private theorem rising_symm {p q : GridPoint}
    (h : parallel (JointPattern.Grid.dir .rising) p q) :
    parallel (JointPattern.Grid.dir .rising) q p := by
  simp only [parallel,JointPattern.Grid.dir,one_mul] at *
  omega

/-- A single old layer contributes at most one diagonal chord at each new point. -/
theorem cross_chords_le_new (S U : Finset GridPoint) (one : OnePerDiagonal S) :
    (geometricOldChords S U).card ≤ U.card := by
  apply Finset.card_le_card_of_injOn (fun pq : GridPoint × GridPoint => pq.2)
  · intro pq hpq
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
  · intro a ha b hb eq
    obtain ⟨ha,_,pa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,_,pb⟩ := Finset.mem_filter.mp hb
    change a.2=b.2 at eq
    have pa' : parallel (JointPattern.Grid.dir .rising) a.1 b.2 := by simpa only [eq] using pa
    have same : a.1=b.1 := one a.1 (Finset.mem_product.mp ha).1
      b.1 (Finset.mem_product.mp hb).1 (rising_trans pa' pb)
    exact Prod.ext same eq

private theorem labels_cover (S T U : Finset GridPoint)
    (sone : OnePerDiagonal S) (tone : OnePerDiagonal T) (uone : OnePerDiagonal U) :
    diagonalLabels (S∪T∪U) ⊆ crossLabels S T ∪ crossLabels S U ∪ crossLabels T U := by
  intro label hl
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨mem,ne,par⟩ := Finset.mem_filter.mp hpq
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp mem
  have put {A B : Finset GridPoint} (a : p∈A) (b : q∈B) :
      diagonalLabel (p,q) ∈ crossLabels A B :=
    Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a,b⟩,ne,par⟩,rfl⟩
  have swap {A B : Finset GridPoint} (a : q∈A) (b : p∈B) :
      diagonalLabel (p,q) ∈ crossLabels A B :=
    Finset.mem_image.mpr ⟨(q,p),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨a,b⟩,ne.symm,rising_symm par⟩,(diagonal_label_symmetric par).symm⟩
  simp only [Finset.mem_union] at hp hq ⊢
  rcases hp with (hs|ht)|hu <;> rcases hq with (qs|qt)|qu
  · exact (ne (sone p hs q qs par)).elim
  · exact Or.inl (Or.inl (put hs qt))
  · exact Or.inl (Or.inr (put hs qu))
  · exact Or.inl (Or.inl (swap qs ht))
  · exact (ne (tone p ht q qt par)).elim
  · exact Or.inr (put ht qu)
  · exact Or.inl (Or.inr (swap qs hu))
  · exact Or.inr (swap qt hu)
  · exact (ne (uone p hu q qu par)).elim

/-- Each point of the third layer uses at most two additional diagonal labels. -/
theorem diagonal_labels_le_old_plus_two_new (S T U : Finset GridPoint)
    (sone : OnePerDiagonal S) (tone : OnePerDiagonal T) (uone : OnePerDiagonal U) :
    (diagonalLabels (S∪T∪U)).card ≤ (geometricOldChords S T).card + 2*U.card := by
  have cover := Finset.card_le_card (labels_cover S T U sone tone uone)
  have first := Finset.card_union_le (crossLabels S T ∪ crossLabels S U) (crossLabels T U)
  have second := Finset.card_union_le (crossLabels S T) (crossLabels S U)
  have st : (crossLabels S T).card ≤ (geometricOldChords S T).card := Finset.card_image_le
  have su : (crossLabels S U).card ≤ U.card := Finset.card_image_le.trans (cross_chords_le_new S U sone)
  have tu : (crossLabels T U).card ≤ U.card := Finset.card_image_le.trans (cross_chords_le_new T U tone)
  omega

/-- Resource accounting in a form that integrates without a separate third-layer mean. -/
theorem diagonal_label_union_resource (S T U : Finset GridPoint)
    (sone : OnePerDiagonal S) (tone : OnePerDiagonal T) (uone : OnePerDiagonal U)
    (disjoint : Disjoint (S∪T) U) :
    (diagonalLabels (S∪T∪U)).card + 2*(S∪T).card ≤
      (geometricOldChords S T).card + 2*(S∪T∪U).card := by
  have h := diagonal_labels_le_old_plus_two_new S T U sone tone uone
  rw [Finset.card_union_of_disjoint disjoint]
  omega

/-- The finite actual-law expectation bound; it is agnostic to which sampler supplies P. -/
theorem population_label_bound {α : Type} (P : Population α) (n : ℕ)
    (S T U : α → Finset GridPoint)
    (sone : ∀ o, OnePerDiagonal (S (P.outcome o)))
    (tone : ∀ o, OnePerDiagonal (T (P.outcome o)))
    (uone : ∀ o, OnePerDiagonal (U (P.outcome o)))
    (disjoint : ∀ o, Disjoint (S (P.outcome o) ∪ T (P.outcome o)) (U (P.outcome o)))
    (cap : ∀ o, 2*(S (P.outcome o) ∪ T (P.outcome o) ∪ U (P.outcome o)).card ≤ 5*n) :
    P.average (fun a => ((diagonalLabels (S a ∪ T a ∪ U a)).card:ℚ)) ≤
      P.average (fun a => ((geometricOldChords (S a) (T a)).card:ℚ)) + 5*n -
        2*P.average (fun a => ((S a ∪ T a).card:ℚ)) := by
  have pointwise o : ((diagonalLabels (S (P.outcome o)∪T (P.outcome o)∪U (P.outcome o))).card:ℚ) ≤
      ((geometricOldChords (S (P.outcome o)) (T (P.outcome o))).card:ℚ)+5*n-
        2*((S (P.outcome o)∪T (P.outcome o)).card:ℚ) := by
    have h := diagonal_label_union_resource (S (P.outcome o)) (T (P.outcome o)) (U (P.outcome o))
      (sone o) (tone o) (uone o) (disjoint o)
    have bound : (diagonalLabels (S (P.outcome o)∪T (P.outcome o)∪U (P.outcome o))).card+
        2*(S (P.outcome o)∪T (P.outcome o)).card ≤
          (geometricOldChords (S (P.outcome o)) (T (P.outcome o))).card+5*n := by
      have c := cap o
      omega
    have cast : ((diagonalLabels (S (P.outcome o)∪T (P.outcome o)∪U (P.outcome o))).card:ℚ)+
        2*((S (P.outcome o)∪T (P.outcome o)).card:ℚ) ≤
          ((geometricOldChords (S (P.outcome o)) (T (P.outcome o))).card:ℚ)+5*n := by exact_mod_cast bound
    linarith only [cast]
  have sum := Finset.sum_le_sum (fun o (_ : o∈Finset.univ) =>
    mul_le_mul_of_nonneg_left (pointwise o) (P.nonneg o))
  unfold Population.average
  apply sum.trans_eq
  simp_rw [mul_sub,mul_add]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have constant : (∑ o, P.mass o*(5*n:ℚ)) = 5*n := by rw [←Finset.sum_mul,P.total,one_mul]
  have twice : (∑ o, P.mass o*(2*((S (P.outcome o)∪T (P.outcome o)).card:ℚ))) =
      2*∑ o, P.mass o*((S (P.outcome o)∪T (P.outcome o)).card:ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro o _; ring
  rw [constant,twice]

/-- The coefficient 5/3 with explicit errors in the two old-layer means. -/
theorem label_five_thirds {labelMean oldChordMean oldSizeMean n δ ε : ℝ}
    (resource : labelMean ≤ oldChordMean+5*n-2*oldSizeMean)
    (chords : oldChordMean ≤ (2/3+δ)*n) (size : (2-ε)*n ≤ oldSizeMean) :
    labelMean ≤ (5/3+δ+2*ε)*n := by
  nlinarith only [resource,chords,size]

end
end NoFourCircle.DiagonalOverview
