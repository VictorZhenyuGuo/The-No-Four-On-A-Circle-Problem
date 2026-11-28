import NoFourOnACircleV3_3_DeletionFinite

/-! Every collinear quadruple of an actual first/first-two-layer sample is
one of the light four-sets counted in the concentration calculation. -/
namespace NoFourCircle.ActualDeletion
open CollinearPairs CollinearBridge SquareDeletion FirstSource
open ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots
open TwoColourPopulation DeletionConcentration JointPattern.Grid RootTestGeometry
noncomputable section
attribute [local instance] Classical.propDecidable

theorem family_line {n r : ℕ} {V : Finset GridPoint} (hv : V ∈ family n r) : OnIntegerLine V := by
  obtain ⟨Z, hz, eqv⟩ := (Finset.mem_image (f:=fun Z => Z.image point) (s:=lightLines n r)).mp hv
  obtain ⟨_, z, eqz, h, _, _, hs⟩ := Finset.mem_filter.mp hz
  obtain ⟨_, _, _, _, pq, qr, rs, aq, ar, _⟩ := hs
  let a := -(z.s.2-z.p.2)
  let b := z.s.1-z.p.1
  refine ⟨a,b,a*z.p.1+b*z.p.2, Or.inr (by dsimp [b]; omega), ?_⟩
  intro p hp
  rw [←eqv, ←eqz] at hp
  obtain ⟨u, hu, equ⟩ := (Finset.mem_image (f:=point) (s:=colKey z)).mp hp
  rw [←equ]
  have al : CollinearEnumeration.aligned z.p z.s u := by
    simp only [colKey, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · unfold CollinearEnumeration.aligned; ring
    · exact aq
    · exact ar
    · unfold CollinearEnumeration.aligned; ring
  dsimp [a,b,point]
  dsimp only [CollinearEnumeration.aligned] at al
  linear_combination al

theorem loc_injective : Function.Injective loc := by
  intro p q eq
  have e := congrArg point eq
  exact e

theorem point_loc_image (V : Finset GridPoint) : (V.image loc).image point = V := by
  rw [Finset.image_image]
  have id : point ∘ loc = id := by funext p; cases p; rfl
  rw [id, Finset.image_id]

theorem board_loc {n : ℕ} {p : GridPoint} (hp : p∈board n) : loc p∈grid n := by
  apply inside_grid
  have h := (mem_rectanglePoints_iff).mp (List.mem_toFinset.mp hp)
  exact h

theorem one_heavy_line {n r : ℕ} {V : Finset GridPoint}
    (good : compatible n (SecondGeometry.directions r) V)
    {d : GridPoint} (hd : d∈SecondGeometry.directions r) (p : GridPoint) :
    (V.filter (parallel d p)).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨xv, px⟩ := Finset.mem_filter.mp hx
  obtain ⟨yv, py⟩ := Finset.mem_filter.mp hy
  by_contra ne
  apply good.2 x xv y yv ne
  refine ⟨good.1 xv,d,hd,?_⟩
  unfold parallel at px py ⊢
  linear_combination py-px

theorem two_heavy_line {n r : ℕ} {I Q : Finset GridPoint} (good : PaperCompatible n r I Q)
    {d : GridPoint} (hd : d∈SecondGeometry.directions r) (p : GridPoint) :
    ((I ∪ Q).filter (parallel d p)).card ≤ 2 := by
  rw [Finset.filter_union]
  have h := Finset.card_union_le (I.filter (parallel d p)) (Q.filter (parallel d p))
  have hi := one_heavy_line good.2.1 hd p
  have hq := one_heavy_line good.2.2.1 hd p
  omega

/-- Completeness of the light family on every two-colour matching outcome. -/
theorem collinear_in_family {n r : ℕ} (hr : 1 ≤ r) {I Q V : Finset GridPoint}
    (good : PaperCompatible n r I Q) (sub : V ⊆ I ∪ Q)
    (four : V.card = 4) (line : OnIntegerLine V) : V∈family n r := by
  let Z := V.image loc
  have zg : Z∈boardFours n := by
    apply Finset.mem_powersetCard.mpr
    constructor
    · intro x hx
      obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp hx
      rw [←eq]
      apply board_loc
      rcases Finset.mem_union.mp (sub hp) with hp | hp
      · exact good.2.1.1 hp
      · exact good.2.2.1.1 hp
    · rw [Finset.card_image_of_injective _ loc_injective, four]
  have straightZ : straight Z := by
    obtain ⟨a,b,c,nz,on⟩ := line
    refine ⟨a,b,c,nz,?_⟩
    intro x hx
    obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp hx
    rw [←eq]
    exact on p hp
  rcases straight_classify hr Z zg straightZ with heavy | light
  · obtain ⟨d,hd,p,all⟩ := heavy
    have dir : point d∈SecondGeometry.directions r := List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨d,Finset.mem_toList.mpr hd,rfl⟩)
    have cap := two_heavy_line good dir (point p)
    have inc : V ⊆ (I ∪ Q).filter (parallel (point d) (point p)) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨sub hx,?_⟩
      have align := all (loc x) (Finset.mem_image_of_mem _ hx)
      exact of_decide_eq_true align
    have bound := (Finset.card_le_card inc).trans cap
    omega
  · exact Finset.mem_image.mpr ⟨Z,light,point_loc_image V⟩

/-- The actual law's support theorem, exposed with its construction argument. -/
theorem actual_support {c n} (E : Construction c n) (i : E.population.Ω) :
    PaperCompatible n (PaperScale.R n) (E.population.outcome i).1.toFinset
      (E.population.outcome i).2.toFinset :=
  joint_support E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support i

def presentFamily (Q : Finset (Finset GridPoint)) (S : Finset GridPoint) := Q.filter (fun V => V⊆S)

theorem count_eq_card (both : Bool) (Q : Finset (Finset GridPoint)) (o : List GridPoint × List GridPoint) :
    count both Q o = ((presentFamily Q (selected both o)).card : ℚ) := by
  simp [count, indicator, presentFamily]

theorem overlaps_eq_card (both : Bool) (Q : Finset (Finset GridPoint)) (o : List GridPoint × List GridPoint) :
    overlapCount both Q o = ((overlaps (presentFamily Q (selected both o))).card : ℚ) := by
  have eq : ((overlaps Q).filter (fun p => p.1 ∪ p.2 ⊆ selected both o)) =
      overlaps (presentFamily Q (selected both o)) := by
    ext p
    simp only [overlaps, presentFamily, Finset.mem_filter, Finset.mem_product, Finset.union_subset_iff]
    tauto
  simp only [overlapCount, indexedCount, indicator]
  rw [Finset.sum_boole, eq]

/-- The deletion number is squeezed between the actual four-set count and
that count minus the actual ordered-overlap count, on every atom. -/
theorem actual_deletion_sandwich {c n} (E : Construction c n) (both : Bool) (i : E.population.Ω) :
    count both (family n (PaperScale.R n)) (E.population.outcome i) -
      overlapCount both (family n (PaperScale.R n)) (E.population.outcome i) ≤
        (PackingLaw.deletionNumber (selected both (E.population.outcome i)).toList : ℚ) ∧
    (PackingLaw.deletionNumber (selected both (E.population.outcome i)).toList : ℚ) ≤
      count both (family n (PaperScale.R n)) (E.population.outcome i) := by
  let S := selected both (E.population.outcome i)
  let Q := presentFamily (family n (PaperScale.R n)) S
  have good := actual_support E i
  have subS : S ⊆ (E.population.outcome i).1.toFinset ∪ (E.population.outcome i).2.toFinset := by
    cases both
    · exact Finset.subset_union_left
    · exact Finset.Subset.refl _
  have sound : ∀V∈Q, V ⊆ S.toList.toFinset ∧ V.card=4 ∧ OnIntegerLine V := by
    intro V hv
    obtain ⟨mem, sub⟩ := Finset.mem_filter.mp hv
    exact ⟨by simpa using sub, family_four mem, family_line mem⟩
  have complete : ∀B∈PackingLaw.blocks S.toList, B.toFinset∈Q := by
    intro B hb
    have bs : B.toFinset ⊆ S := by
      intro p hp
      exact Finset.mem_toList.mp ((PackingLaw.mem_blocks.mp hb).1.subset (List.mem_toFinset.mp hp))
    obtain ⟨four, line⟩ := block_line (PackingLaw.mem_blocks.mp hb).2
    exact Finset.mem_filter.mpr ⟨collinear_in_family E.window.positiveR good (bs.trans subS) four line, bs⟩
  have bounds := deletion_sandwich S.toList S.nodup_toList Q sound complete
  rw [count_eq_card, overlaps_eq_card]
  have lo : (Q.card : ℚ) ≤ PackingLaw.deletionNumber S.toList + (overlaps Q).card := by exact_mod_cast bounds.1
  have hi : (PackingLaw.deletionNumber S.toList : ℚ) ≤ Q.card := by exact_mod_cast bounds.2
  constructor
  · change (Q.card : ℚ)-(overlaps Q).card ≤ PackingLaw.deletionNumber S.toList
    linarith only [lo]
  · exact hi

end
end NoFourCircle.ActualDeletion
