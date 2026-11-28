import NoFourOnACircleV3_2_OuterPositiveCost
import NoFourOnACircleV3_2_OuterTableMass
import NoFourOnACircleV3_2_TableRectangles
import NoFourOnACircleV3_2_SquareLeafComparison

/-! # Domination of both complete outer tables by their tagged positive cylinders -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference RegularDensity
noncomputable section
attribute [local instance] Classical.propDecidable

theorem tableLaw_nonneg {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    {p q U V} (F : @Table (R n) n p q U V) : 0≤tableLaw E F := by
  apply Finset.prod_nonneg
  intro i _
  let r:=demands n p q U V F i
  let N:ℚ:=Fintype.card (line n r.d r.p)
  have hn : (0:ℚ)<n:=by exact_mod_cast E.positive
  have len : Fintype.card (line n r.d r.p)≤n:=by
    rw [Fintype.card_coe]
    exact (List.toFinset_card_le _).trans (line_choice_count r.p r.d (dirs_nonzero _ (demands_heavy n p q U V F i)))
  have len' : N≤(n:ℚ):=by dsimp [N];exact_mod_cast len
  have comp (γ : ℚ) (g1 : γ≤1) : 0≤1-(γ/n)*N:=by
    have h : γ*N≤N:=mul_le_of_le_one_left (Nat.cast_nonneg _) g1
    rw [div_mul_eq_mul_div]
    exact sub_nonneg.mpr ((div_le_one hn).mpr (h.trans len'))
  have pos (u v : line n r.d r.p) : 0≤K n E.H r.d u v:=by
    change 0≤K n E.H (point (direction (R n) i.val.1)) u v
    rw [←ref_kernel E i.val.1 (pivot p q U i.val) u v]
    unfold Model.K
    split
    · exact (AxisAssignments.AllLine.grid_kernel_bounds n E.width _ _ _).1
    · norm_num
  change 0≤FrozenLine.density E.α E.β E.H r.first r.second/(n:ℚ)^size r.first r.second
  apply div_nonneg _ (by positivity)
  cases h:r.first with
  | none=>cases l:r.second with
          | none=>exact mul_nonneg (comp _ α.2) (comp _ β.2)
          | some y=>exact mul_nonneg β.1 (comp _ α.2)
  | some x=>cases l:r.second with
            | none=>exact mul_nonneg α.1 (comp _ β.2)
            | some y=>exact mul_nonneg (mul_nonneg α.1 β.1) (pos x y)

/-- A complete row of the independent experiment is contained in the positive
cylinder specifying its marks. This holds even when the labels name the same site. -/
theorem table_formal_entry {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    {p q U V} (P F : @Table (R n) n p q U V) :
    0≤tableLaw E F ∧ tableLaw E F≤formalEntry E.α E.β E.H (demands n p q U V P) F := by
  refine ⟨tableLaw_nonneg E α β F,?_⟩
  have one : pinsHold F F :=fun _=>⟨fun _ e=>e,fun _ e=>e⟩
  have h:=Finset.single_le_sum (s:=Finset.univ) (f:=fun G=>if pinsHold F G then tableLaw E G else 0)
    (fun G _=>by dsimp only;split <;> first | exact tableLaw_nonneg E α β G | exact le_rfl) (Finset.mem_univ F)
  dsimp only at h
  rw [if_pos one,rectangle_mass] at h
  exact h

private theorem observed_active {c n} (E : Construction c n) {p q U V} (P : @Table (R n) n p q U V)
    (j : E.population.Ω) : active E (demands n p q U V P) j (physicalTable E p q U V j) := by
  let D:=demands n p q U V P
  constructor
  · intro x hx
    obtain ⟨b,hb,hx⟩:=List.mem_flatMap.mp hx
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hb
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
    exact ((observed_hits E (D i).d (D i).p (demands_heavy n p q U V P i) j u).1).mp (Option.mem_toList.mp hu)
  · intro x hx
    obtain ⟨b,hb,hx⟩:=List.mem_flatMap.mp hx
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hb
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
    exact ((observed_hits E (D i).d (D i).p (demands_heavy n p q U V P i) j u).2).mp (Option.mem_toList.mp hu)

/-- Deleting the absence tests and the complete family of old-axis vacancies
leaves exactly the old-colour cylinder on the positive marks of F. -/
theorem table_true_entry {c n} (E : Construction c n) {p q U V} (P F : @Table (R n) n p q U V)
    (A : Finset Axis) :
    0≤recordVacancy E (demands n p q U V F) A ∧
    recordVacancy E (demands n p q U V F) A≤trueEntry E (demands n p q U V P) F := by
  let X:=asExperiment E
  let w (j : X.law.Ω):=∏a∈A,vacancy (heavyB (R n)) (X.first j) (X.second j) a
  have mask (j : X.law.Ω) : 0≤w j ∧ w j≤1:=by
    have elem a : 0≤vacancy (heavyB (R n)) (X.first j) (X.second j) a ∧ vacancy (heavyB (R n)) (X.first j) (X.second j) a≤1:=by
      unfold vacancy;split <;> norm_num
    exact ⟨Finset.prod_nonneg (fun a _=>(elem a).1),Finset.prod_le_one (fun a _=>(elem a).1) (fun a _=>(elem a).2)⟩
  have eq : recordVacancy E (demands n p q U V F) A=
      ∑j∈X.atoms,(X.law.mass j*w j)*(if F=physicalTable E p q U V j then 1 else 0):=by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun v : ℚ=>(X.law.mass j*w j)*v) (entry_gate F (physicalTable E p q U V j))
  rw [eq,cylinder]
  constructor
  · apply Finset.sum_nonneg;intro j _
    exact mul_nonneg (mul_nonneg (X.law.nonneg j) (mask j).1) (by split <;> norm_num)
  · apply Finset.sum_le_sum;intro j _
    by_cases h:F=physicalTable E p q U V j
    · have hit:=h ▸ observed_active E P j
      rw [if_pos h,if_pos hit,mul_one]
      exact mul_le_of_le_one_right (X.law.nonneg j) (mask j).2
    · rw [if_neg h,mul_zero]
      split <;> first | exact X.law.nonneg j | exact le_rfl

private theorem leaf_cap {r n p q U V} (F : @Table r n p q U V) (T : List (Selector r)) (A : List Axis)
    (v : Finset Axis→ℚ) (K : ℚ) (cap : ∀C,|v C|≤K) : |signedLeaves F v T A|≤2^T.length*K := by
  induction T generalizing A with
  | nil=>simpa only [signedLeaves,List.length_nil,pow_zero,one_mul] using cap A.toFinset
  | cons s T ih=>
    rw [signedLeaves,List.length_cons,pow_succ]
    exact (abs_sub ..).trans ((add_le_add (ih A) (ih (A++selectedAxes F s))).trans_eq (by ring))

theorem signed_outer_caps {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    {p q U V} (P F : @Table (R n) n p q U V) (T : List (Selector (R n))) (A : List Axis) :
    |signedLeaves F (recordVacancy E (demands n p q U V F)) T A|≤2^T.length*trueEntry E (demands n p q U V P) F ∧
    |tableLaw E F*signedLeaves F (modelVacancies E) T A|≤2^T.length*formalEntry E.α E.β E.H (demands n p q U V P) F := by
  constructor
  · apply leaf_cap;intro C
    have h:=table_true_entry E P F C
    rw [abs_of_nonneg h.1]
    exact h.2
  · rw [←leaf_linear]
    apply leaf_cap
    intro C
    have h:=table_formal_entry E α β P F
    have g0 : 0≤modelVacancies E C:=Finset.prod_nonneg (fun a _=>sub_nonneg.mpr (trial a).2)
    have g1 : modelVacancies E C≤1:=Finset.prod_le_one (fun a _=>sub_nonneg.mpr (trial a).2) (fun a _=>sub_le_self _ (trial a).1)
    rw [abs_of_nonneg (mul_nonneg h.1 g0)]
    exact (mul_le_of_le_one_right h.1 g1).trans h.2

end
end NoFourCircle.ThirdLayer.MergedRootLines
