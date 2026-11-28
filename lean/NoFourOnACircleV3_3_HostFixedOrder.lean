import NoFourOnACircleV3_3_HostPhysicalSupport

/-! # Fixed-order actual record and vacancy moments on an arbitrary host -/
namespace NoFourCircle.HostTransfer
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder
open HostPopulation TwoColourPopulation FirstSource FirstDirections FirstLineGraph PaperScale
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- This is the actual common-line record observable, including repeated
ordinary probes at arbitrary roots. No independent-record assumption occurs. -/
theorem fixed_order_common_line {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (d : Direction) (hd : d ∈ angleSet n)
    (p : ThirdLayer.Site) (r : LineRecords.Record ThirdLayer.Site)
    (feasible : supportedRecord ((grid n).filter (fun x => aligned d p x = true)) r)
    (J : List Test) (realDirs : ∀ t ∈ J, t.dir ∈ angleSet n)
    (cap : 2 + 3*J.length ≤ R n) :
    let hb := MomentVacancy.heavyB (R n)
    let F := fixedOrder (grid n) hb (recordPoly ((grid n).filter (fun x => aligned d p x = true)) r) J
    ((|(∑ j ∈ atoms E, E.population.mass j *
        ((J.map (obstruction (grid n) hb (first E j) (second E j))).prod *
          (if actualRecord d p (first E j) (second E j) = r then 1 else 0))) -
      predicted F (leading n host E.α E.β E.H)|:ℚ):ℝ) ≤
      envelope n E.H (2+3*J.length) *
        (((((2+3*J.length+2:ℕ):ℝ)^2)^J.length) * (4/(n:ℝ)^recordSize r)) := by
  intro hb F
  have nz (e : Direction) (mem : e ∈ angleSet n) : e ≠ (0,0) := by
    have lifted : point e ∈ dirs (R n) := by
      exact List.mem_map.mpr ⟨e,List.mem_toFinset.mp mem,rfl⟩
    have val := FirstSource.dirs_nonzero (point e) lifted
    rintro rfl
    exact val.elim (fun h => h rfl) (fun h => h rfl)
  have lengths (t) (ht : t ∈ J) :
      ((grid n).filter (fun u => u ≠ t.root ∧ aligned t.dir t.root u = true)).card ≤ n := by
    apply (Finset.card_le_card (t := ((grid n).filter (fun u => aligned t.dir t.root u = true))) ?_).trans
      (line_card n t.dir (nz t.dir (realDirs t ht)) t.root)
    intro u hu
    obtain ⟨ug,_,al⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨ug,al⟩
  have identity (j : E.population.Ω) : eval (first E j) (second E j) F =
      (J.map (obstruction (grid n) hb (first E j) (second E j))).prod *
        (if actualRecord d p (first E j) (second E j) = r then 1 else 0) := by
    dsimp only [F]
    rw [eval_fixed _ _ _ _ (first_in_grid E j) (second_in_grid E j) (all_axes_unique E j),
      eval_record _ _ _ _ _ (first_in_grid E j) (second_in_grid E j)
        (actual_line_unique _ (support E j).1.2.1 d hd p)
        (actual_line_unique _ (support E j).1.2.2.1 d hd p) r feasible]
  have eq := Finset.sum_congr (s₁ := atoms E) rfl
    (fun j _ => congrArg (E.population.mass j * ·) (identity j))
  rw [←eq]
  have b := signed_order E law hb (recordPoly ((grid n).filter (fun x => aligned d p x = true)) r) 2 J (record_degree ((grid n).filter (fun x => aligned d p x = true)) r) cap lengths
  have co := record_cost_bound ((grid n).filter (fun x => aligned d p x = true)) n E.positive
    (line_card n d (nz d hd) p) r
  have e0 : 0 ≤ envelope n E.H (2+3*J.length) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le
  apply b.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left _ (by positivity)) e0)
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr co

end
end NoFourCircle.HostTransfer
