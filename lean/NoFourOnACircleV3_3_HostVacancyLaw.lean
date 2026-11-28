import NoFourOnACircleV3_3_HostHistory
import NoFourOnACircleV3_3_HostThirdOccupancy

/-! # The actual host-axis vacancy zeroth moment -/
namespace NoFourCircle.HostTransfer
open ThirdLayer ThirdLayer.PopulationTransfer ThirdLayer.AxisVacancy ThirdLayer.TwoAxisRoots ThirdLayer.FixedOrder
open HostPopulation TwoColourPopulation FirstSource FirstDirections FirstLineGraph PaperScale SecondGeometry
open RootTestGeometry RootTestVariance RowConditional JointPattern.Grid
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem atoms_total {c n host} (E : HostPopulation.Construction c n host) :
    (∑ j ∈ atoms E, E.population.mass j) = 1 := by
  unfold atoms
  rw [Finset.sum_filter]
  convert E.population.total using 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hp : 0 < E.population.mass j
  · exact if_pos hp
  · have zero : E.population.mass j = 0 := le_antisymm (le_of_not_gt hp) (E.population.nonneg j)
    simp [zero]

theorem host_pairs_in_grid {c n host} (E : HostPopulation.Construction c n host) (a : Axis) :
    reflectedPairs (modelData E).sites.toFinset (MomentVacancy.heavyB (R n)) a ⊆
      reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a := by
  intro g hg
  obtain ⟨x,y,rest⟩ := (mem_pairs _ _ _ _).mp hg
  apply (mem_pairs _ _ _ _).mpr
  exact ⟨loc_in_grid (point g.1) ((HostThird.mem_sites _ _).mp (List.mem_toFinset.mp x)).1,
    loc_in_grid (point g.2) ((HostThird.mem_sites _ _).mp (List.mem_toFinset.mp y)).1,rest⟩

/-- An axis has at most one occupied oriented old chord in every actual
outcome, so its vacancy is expanded exactly once. -/
theorem vacancy_expansion {c n host} (E : HostPopulation.Construction c n host) (a : Axis) :
    (∑ j ∈ atoms E, E.population.mass j * vacancy (MomentVacancy.heavyB (R n)) (first E j) (second E j) a) =
      1 - ∑ g ∈ reflectedPairs (modelData E).sites.toFinset (MomentVacancy.heavyB (R n)) a,
        cylinder E {g.1} {g.2} := by
  let A := reflectedPairs (modelData E).sites.toFinset (MomentVacancy.heavyB (R n)) a
  have pointwise (j : E.population.Ω) :
      E.population.mass j * vacancy (MomentVacancy.heavyB (R n)) (first E j) (second E j) a =
      E.population.mass j - ∑ g ∈ A, if g.1 ∈ first E j ∧ g.2 ∈ second E j then E.population.mass j else 0 := by
    have vac := one_minus_vacancy (modelData E).sites.toFinset (MomentVacancy.heavyB (R n)) a
      (first E j) (second E j)
      (fun x hx => List.mem_toFinset.mpr (first_in_host E j x hx))
      (fun x hx => List.mem_toFinset.mpr (second_in_host E j x hx))
      (fun e he f hf => all_axes_unique E j a e (host_pairs_in_grid E a he) f (host_pairs_in_grid E a hf))
    have mul := congrArg (E.population.mass j * ·) vac
    dsimp only at mul
    rw [mul_sub,mul_one,Finset.mul_sum] at mul
    simp only [singleHit,mul_ite,mul_one,mul_zero] at mul
    linarith only [mul]
  simp_rw [pointwise]
  rw [Finset.sum_sub_distrib,atoms_total,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mem_singleton,forall_eq]

theorem pair_leading {c n host} (E : HostPopulation.Construction c n host) (a : Axis)
    (g : Chord) (hg : g ∈ reflectedPairs (modelData E).sites.toFinset (MomentVacancy.heavyB (R n)) a) :
    leading n host E.α E.β E.H {g.1} {g.2} =
      (E.α/n) * (E.β/n) * (modelData E).pairKernel g.1 g.2 := by
  have pts := (mem_pairs _ _ _ _).mp hg
  have one := (HostThird.mem_sites _ _).mp (List.mem_toFinset.mp pts.1)
  have two := (HostThird.mem_sites _ _).mp (List.mem_toFinset.mp pts.2.1)
  have legal := singletons_compatible (r:=R n) (point g.1) (point g.2) one.1 two.1
    (fun eq => pts.2.2.1 (point_inj eq))
  have good : QueryCompatible n host {g.1} {g.2} := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Finset.image_singleton] using legal
    · simpa only [Finset.image_singleton,Finset.singleton_subset_iff] using one.2
    · simpa only [Finset.image_singleton,Finset.singleton_subset_iff] using two.2
  have col := HostRegularDensity.single_column_grid n host E.H (directions (R n))
    [point g.1] (point g.2) (fun e => List.mem_toFinset.mpr (dirs_special E.window.positiveR e))
    (by simpa using legal.2.1)
  rw [leading,if_pos good]
  simp only [Finset.card_singleton,pow_one,Finset.toList_singleton,List.map_cons,List.map_nil]
  rw [col]
  simp only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,Finset.prod_singleton]
  rw [HostThird.host_pair_kernel (modelData E) g.1 g.2 one.1]
  rfl

theorem vacancy_law {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (rank : 2 ≤ R n) (a : Axis) :
    ((|(∑ j ∈ atoms E, E.population.mass j * vacancy (MomentVacancy.heavyB (R n)) (first E j) (second E j) a) -
      (1 - (modelData E).occupancy a)|:ℚ):ℝ) ≤ envelope n E.H 2 := by
  let A := reflectedPairs (modelData E).sites.toFinset (MomentVacancy.heavyB (R n)) a
  let w := fun g : Chord => (E.α/n) * (E.β/n) * (modelData E).pairKernel g.1 g.2
  have entry (g : Chord) (hg : g ∈ A) :
      ((|cylinder E {g.1} {g.2} - w g|:ℚ):ℝ) ≤ envelope n E.H 2/(n:ℝ)^2 := by
    have b := physical_leading E law {g.1} {g.2} (k:=2) (by simp) rank
    rw [pair_leading E a g hg] at b
    simpa only [Finset.card_singleton] using b
  have count : (A.card:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (Finset.card_le_card (host_pairs_in_grid E a)).trans
      ((pair_count (grid n) (MomentVacancy.heavyB (R n)) a).trans (grid_card n))
  have non : 0 ≤ envelope n E.H 2/(n:ℝ)^2 := by unfold envelope; positivity
  have np : (0:ℝ) < n := by exact_mod_cast E.positive
  rw [vacancy_expansion]
  change ((|(1 - ∑ g ∈ A, cylinder E {g.1} {g.2}) - (1 - ∑ g ∈ A, w g)|:ℚ):ℝ) ≤ _
  rw [show (1 - ∑ g ∈ A, cylinder E {g.1} {g.2}) - (1 - ∑ g ∈ A, w g) =
      -((∑ g ∈ A, cylinder E {g.1} {g.2}) - ∑ g ∈ A, w g) by ring,abs_neg,←Finset.sum_sub_distrib]
  have triangle := (Rat.cast_le (K:=ℝ)).mpr (Finset.abs_sum_le_sum_abs (fun g => cylinder E {g.1} {g.2} - w g) A)
  rw [Rat.cast_sum] at triangle
  have sumBound := Finset.sum_le_sum entry
  rw [Finset.sum_const,nsmul_eq_mul] at sumBound
  exact triangle.trans (sumBound.trans ((mul_le_mul_of_nonneg_right count non).trans_eq (by field_simp)))

end
end NoFourCircle.HostTransfer
