import NoFourOnACircleV3_3_GeometricChordTheorem

/-! # The solved row-count and column-count identities in the introduction -/
namespace NoFourCircle.GeometricChords
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- The real-valued finite Thiele deficit. -/
def deficit {n : ℕ} (rs : List (SmallRow n)) : ℝ :=
  5*(n:ℝ)-3-2*(rowPointsCount rs:ℝ)

theorem count_rows {n} (rs : List (SmallRow n)) :
    rowsOfSize 0 rs+rowsOfSize 1 rs+rowsOfSize 2 rs+rowsOfSize 3 rs=rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [rowsOfSize,SmallRow.columns] at * <;> omega

theorem count_points {n} (rs : List (SmallRow n)) :
    rowsOfSize 1 rs+2*rowsOfSize 2 rs+3*rowsOfSize 3 rs=rowPointsCount rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [rowsOfSize,SmallRow.columns,rowPointsCount] at * <;> omega

/-- The exact deficit decomposition, now with the paper's subtraction notation. -/
theorem deficit_identity {n : ℕ} (hn : 2≤n) (P : GridPoint→Prop)
    (legal : ∀p q r s,P p→P q→P r→P s→¬Forbidden p q r s)
    (rs : List (SmallRow n)) (len : rs.length=n) (inside : RowsContained P 0 rs) :
    deficit rs=((2*n-3-(rowChordSums rs).length:ℕ):ℝ)+3*(rowsOfSize 0 rs:ℝ)+(rowsOfSize 1 rs:ℝ) := by
  have raw:=exact_row_deficit hn P legal 0 rs inside
  rw [len] at raw
  have cast:=(Nat.cast_inj (R:=ℝ)).mpr raw
  push_cast at cast
  unfold deficit
  linarith only [cast]

/-- Both solved row formulas and the sparse-row bound from equation (1.3). -/
theorem row_count_identities {n : ℕ} (hn : 2≤n) (P : GridPoint→Prop)
    (legal : ∀p q r s,P p→P q→P r→P s→¬Forbidden p q r s)
    (rs : List (SmallRow n)) (len : rs.length=n) (inside : RowsContained P 0 rs) :
    (rowsOfSize 0 rs:ℝ)+(rowsOfSize 1 rs:ℝ)≤deficit rs ∧
    (rowsOfSize 2 rs:ℝ)=((n:ℝ)+3+deficit rs)/2-3*(rowsOfSize 0 rs:ℝ)-2*(rowsOfSize 1 rs:ℝ) ∧
    (rowsOfSize 3 rs:ℝ)=((n:ℝ)-3-deficit rs)/2+2*(rowsOfSize 0 rs:ℝ)+(rowsOfSize 1 rs:ℝ) := by
  have identity:=deficit_identity hn P legal rs len inside
  have rows:=(Nat.cast_inj (R:=ℝ)).mpr (count_rows rs)
  have sites:=(Nat.cast_inj (R:=ℝ)).mpr (count_points rs)
  rw [len] at rows
  push_cast at rows sites
  have zero : (0:ℝ)≤(2*n-3-(rowChordSums rs).length:ℕ):=Nat.cast_nonneg _
  have r0 : (0:ℝ)≤rowsOfSize 0 rs:=Nat.cast_nonneg _
  refine ⟨by linarith only [identity,zero,r0],?_,?_⟩
  all_goals unfold deficit;linarith only [rows,sites]

/-- Missing horizontal labels are bounded by the deficit, in the exact scale
needed for the paper's o(n) label-saturation consequence. -/
theorem unused_labels_bound {n : ℕ} (hn : 2≤n) (P : GridPoint→Prop)
    (legal : ∀p q r s,P p→P q→P r→P s→¬Forbidden p q r s)
    (rs : List (SmallRow n)) (len : rs.length=n) (inside : RowsContained P 0 rs) :
    ((2*n-3-(rowChordSums rs).length:ℕ):ℝ)≤deficit rs := by
  rw [deficit_identity hn P legal rs len inside]
  have a:=(Nat.cast_nonneg (α:=ℝ) (rowsOfSize 0 rs))
  have b:=(Nat.cast_nonneg (α:=ℝ) (rowsOfSize 1 rs))
  linarith only [a,b]

/-- Coordinate interchange turns the actual columns into actual rows. -/
def transpose (p : GridPoint) : GridPoint:=⟨p.y,p.x⟩

@[simp] theorem transpose_injective (p q : GridPoint) : transpose p=transpose q ↔ p=q := by
  cases p;cases q;simp [transpose,and_comm]

theorem determinant_transpose (p q r s : GridPoint) :
    liftedDet (transpose p) (transpose q) (transpose r) (transpose s) = -liftedDet p q r s := by
  unfold liftedDet liftDot liftCross liftDifference transpose
  ring

@[simp] theorem forbidden_transpose (p q r s : GridPoint) :
    Forbidden (transpose p) (transpose q) (transpose r) (transpose s) ↔ Forbidden p q r s := by
  simp only [Forbidden,FourDistinct,ne_eq,transpose_injective,determinant_transpose,neg_eq_zero]

/-- A column representation uses the original integer coordinates with x and
y interchanged; all paper assumptions remain unchanged. -/
def ColumnsContained {n} (P : GridPoint→Prop) (x : ℕ) (cs : List (SmallRow n)) : Prop :=
  RowsContained (fun p=>P (transpose p)) x cs

/-- The same solved identities hold for columns, as asserted after (1.3). -/
theorem column_count_identities {n : ℕ} (hn : 2≤n) (P : GridPoint→Prop)
    (legal : ∀p q r s,P p→P q→P r→P s→¬Forbidden p q r s)
    (cs : List (SmallRow n)) (len : cs.length=n) (inside : ColumnsContained P 0 cs) :
    (rowsOfSize 0 cs:ℝ)+(rowsOfSize 1 cs:ℝ)≤deficit cs ∧
    (rowsOfSize 2 cs:ℝ)=((n:ℝ)+3+deficit cs)/2-3*(rowsOfSize 0 cs:ℝ)-2*(rowsOfSize 1 cs:ℝ) ∧
    (rowsOfSize 3 cs:ℝ)=((n:ℝ)-3-deficit cs)/2+2*(rowsOfSize 0 cs:ℝ)+(rowsOfSize 1 cs:ℝ) := by
  apply row_count_identities hn (fun p=>P (transpose p)) _ cs len inside
  intro p q r s hp hq hr hs bad
  exact legal _ _ _ _ hp hq hr hs ((forbidden_transpose p q r s).mpr bad)

/-- No admissible finite set needs an additional column-representation assumption. -/
theorem column_representation {n : ℕ} (X : Finset GridPoint)
    (box : X⊆(squarePoints n).toFinset) (legal : IsAdmissible X.toList) :
    ∃cs : List (SmallRow n),cs.length=n ∧ ColumnsContained (fun p=>p∈X) 0 cs ∧
      points 0 cs=X.image transpose ∧ rowPointsCount cs=X.card := by
  have invol (p : GridPoint) : transpose (transpose p)=p:=by cases p;rfl
  have image_mem (p : GridPoint) : p∈X.image transpose ↔ transpose p∈X := by
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      rwa [invol]
    · intro hp
      exact Finset.mem_image.mpr ⟨transpose p,hp,invol p⟩
  have trbox : X.image transpose⊆(squarePoints n).toFinset := by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    have inq:=mem_rectanglePoints_iff.mp (List.mem_toFinset.mp (box hq))
    apply List.mem_toFinset.mpr
    apply mem_rectanglePoints_iff.mpr
    exact ⟨inq.2.2.1,inq.2.2.2,inq.1,inq.2.1⟩
  have trlegal : IsAdmissible (X.image transpose).toList := by
    refine ⟨Finset.nodup_toList _,?_⟩
    intro p hp q hq r hr s hs bad
    have pX:=image_mem p |>.mp (Finset.mem_toList.mp hp)
    have qX:=image_mem q |>.mp (Finset.mem_toList.mp hq)
    have rX:=image_mem r |>.mp (Finset.mem_toList.mp hr)
    have sX:=image_mem s |>.mp (Finset.mem_toList.mp hs)
    exact legal.2 (transpose p) (Finset.mem_toList.mpr pX) (transpose q) (Finset.mem_toList.mpr qX)
      (transpose r) (Finset.mem_toList.mpr rX) (transpose s) (Finset.mem_toList.mpr sX)
      ((forbidden_transpose p q r s).mpr bad)
  obtain ⟨cs,len,inside,eq,count⟩:=representation (X.image transpose) trbox trlegal
  have predicates : (fun p=>p∈X.image transpose)=(fun p=>transpose p∈X):=
    funext (fun p=>propext (image_mem p))
  rw [predicates] at inside
  refine ⟨cs,len,inside,eq,?_⟩
  rw [count,Finset.card_image_of_injective]
  intro p q eq
  exact (transpose_injective p q).mp eq

/-- A near-extremal sequence uses all but o(n) available horizontal labels. -/
theorem label_saturation (rs : ∀n : ℕ,List (SmallRow n)) (P : ℕ→GridPoint→Prop)
    (legal : ∀n p q r s,P n p→P n q→P n r→P n s→¬Forbidden p q r s)
    (len : ∀n,(rs n).length=n) (inside : ∀n,RowsContained (P n) 0 (rs n))
    (size : Filter.Tendsto (fun n : ℕ=>(rowPointsCount (rs n):ℝ)/(n:ℝ)) Filter.atTop (nhds (5/2:ℝ))) :
    Filter.Tendsto (fun n : ℕ=>((2*n-3-(rowChordSums (rs n)).length:ℕ):ℝ)/(n:ℝ))
      Filter.atTop (nhds (0:ℝ)) := by
  have inv : Filter.Tendsto (fun n : ℕ=>(n:ℝ)⁻¹) Filter.atTop (nhds (0:ℝ)):=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small : Filter.Tendsto (fun n : ℕ=>3/(n:ℝ)) Filter.atTop (nhds (0:ℝ)) := by
    simpa only [div_eq_mul_inv,mul_zero] using inv.const_mul 3
  have upper : Filter.Tendsto (fun n : ℕ=>(5:ℝ)-3/(n:ℝ)-2*((rowPointsCount (rs n):ℝ)/(n:ℝ)))
      Filter.atTop (nhds (0:ℝ)) := by
    have h:=((tendsto_const_nhds (x:=(5:ℝ))).sub small).sub (size.const_mul 2)
    norm_num at h
    exact h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Filter.Eventually.of_forall (fun n=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg n))
  · filter_upwards [Filter.eventually_ge_atTop (2:ℕ)] with n hn
    have bound:=div_le_div_of_nonneg_right
      (unused_labels_bound hn (P n) (legal n) (rs n) (len n) (inside n)) (Nat.cast_nonneg (α:=ℝ) n)
    have nz : (n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
    convert bound using 1
    unfold deficit
    field_simp

/-- The identical o(n) saturation conclusion holds for the vertical labels. -/
theorem column_label_saturation (cs : ∀n : ℕ,List (SmallRow n)) (P : ℕ→GridPoint→Prop)
    (legal : ∀n p q r s,P n p→P n q→P n r→P n s→¬Forbidden p q r s)
    (len : ∀n,(cs n).length=n) (inside : ∀n,ColumnsContained (P n) 0 (cs n))
    (size : Filter.Tendsto (fun n : ℕ=>(rowPointsCount (cs n):ℝ)/(n:ℝ)) Filter.atTop (nhds (5/2:ℝ))) :
    Filter.Tendsto (fun n : ℕ=>((2*n-3-(rowChordSums (cs n)).length:ℕ):ℝ)/(n:ℝ))
      Filter.atTop (nhds (0:ℝ)) := by
  apply label_saturation cs (fun n p=>P n (transpose p)) _ len inside size
  intro n p q r s hp hq hr hs bad
  exact legal n _ _ _ _ hp hq hr hs ((forbidden_transpose p q r s).mpr bad)

end
end NoFourCircle.GeometricChords
