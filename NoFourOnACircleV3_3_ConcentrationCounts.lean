import NoFourOnACircleV3_3_ConcentrationPatterns

/-! # Actual finite configuration counts, including pair multiplicities -/
namespace NoFourCircle.DeletionConcentration
open TwoColourPopulation PaperScale
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- An indexed count retains multiplicities: distinct pairs of quadruples may
have the same union of sites, but both must be counted in the overlap statistic. -/
def indexedCount {ι : Type} (both : Bool) (Q : Finset ι) (sites : ι → Finset GridPoint)
    (o : List GridPoint × List GridPoint) : ℚ :=
  ∑ j ∈ Q, indicator (selected both o) (sites j)

theorem expected_indexedCount {ι : Type} {c n} (E : Construction c n) (both : Bool)
    (Q : Finset ι) (sites : ι → Finset GridPoint) :
    E.population.average (indexedCount both Q sites) = ∑ j ∈ Q, inclusion E both (sites j) := by
  unfold Population.average indexedCount inclusion
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

theorem indexedCount_large {ι : Type} {c n} (E : Construction c n) (both : Bool)
    (Q : Finset ι) (sites : ι → Finset GridPoint) (t : ℚ) (positive : 0 < t) :
    probability E (fun o => t ≤ indexedCount both Q sites o) ≤
      (∑ j ∈ Q, inclusion E both (sites j)) / t := by
  rw [←expected_indexedCount E both Q sites]
  apply (le_div_iff₀ positive).mpr
  unfold probability Population.average
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have mass := E.population.nonneg i
  dsimp only
  by_cases hit : t ≤ indexedCount both Q sites (E.population.outcome i)
  · rw [if_pos hit,mul_one]
    exact mul_le_mul_of_nonneg_left hit mass
  · rw [if_neg hit,mul_zero,zero_mul]
    apply mul_nonneg mass
    exact Finset.sum_nonneg (fun V _ => by unfold indicator; split <;> norm_num)

/-- The ordered intersecting distinct pairs used to bound deletion loss. -/
def overlaps (Q : Finset (Finset GridPoint)) :=
  (Q ×ˢ Q).filter (fun p => p.1 ≠ p.2 ∧ ¬Disjoint p.1 p.2)

def overlapCount (both : Bool) (Q : Finset (Finset GridPoint)) :=
  indexedCount both (overlaps Q) (fun p => p.1 ∪ p.2)

theorem expected_overlapCount {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) :
    E.population.average (overlapCount both Q) =
      ∑ p ∈ overlaps Q, inclusion E both (p.1 ∪ p.2) :=
  expected_indexedCount E both _ _

theorem overlapCount_large {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) (t : ℚ) (positive : 0 < t) :
    probability E (fun o => t ≤ overlapCount both Q o) ≤
      (∑ p ∈ overlaps Q, inclusion E both (p.1 ∪ p.2)) / t :=
  indexedCount_large E both _ _ t positive

/-- First moments of uniform-size fresh families inherit the single-pattern
error, on the actual law and without any independence premise. -/
theorem fresh_count_error {c n} (E : Construction c n) (law : PatternLaw E)
    (both : Bool) (Q : Finset (Finset GridPoint)) (k : ℕ) (small : k ≤ R n)
    (size : ∀V∈Q,V.card=k)
    (good : ∀V∈Q,JointPattern.Grid.compatible n (SecondGeometry.directions (R n)) V) :
    ((|(n:ℚ)^k * E.population.average (count both Q) -
       Q.card * (if both then E.α+E.β else E.α)^k|:ℚ):ℝ) ≤
      Q.card * (if both then (2:ℝ)^k else 1) *
        ThirdLayer.PopulationTransfer.envelope n E.H k := by
  have each (V) (hv : V∈Q) :
      ((|(n:ℚ)^k * inclusion E both V - (if both then E.α+E.β else E.α)^k|:ℚ):ℝ) ≤
        (if both then (2:ℝ)^k else 1) * ThirdLayer.PopulationTransfer.envelope n E.H k := by
    cases both
    · simpa only [Bool.false_eq_true,if_false,one_mul,size V hv] using
        fresh_first_error E law V ((size V hv) ▸ small) (good V hv)
    · simpa only [if_true,size V hv] using
        fresh_union_error E law V ((size V hv) ▸ small) (good V hv)
  have identity : (n:ℚ)^k * E.population.average (count both Q) -
      Q.card * (if both then E.α+E.β else E.α)^k =
      ∑ V ∈ Q, ((n:ℚ)^k * inclusion E both V - (if both then E.α+E.β else E.α)^k) := by
    rw [expected_count,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp
  rw [identity]
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _V ∈ Q, (if both then (2:ℝ)^k else 1) *
        ThirdLayer.PopulationTransfer.envelope n E.H k := by
      apply Finset.sum_le_sum
      intro V hv
      simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using each V hv
    _ = _ := by simp [mul_assoc]

/-- Coordinate conversion preserves the actual union cylinder probability. -/
theorem inclusion_coordinates {c n} (E : Construction c n) (Z : Finset ThirdLayer.Site) :
    inclusion E true (Z.image FirstSource.point) =
      JointPattern.marginal (ThirdLayer.PopulationTransfer.asExperiment E).atoms
        (ThirdLayer.PopulationTransfer.asExperiment E).law.mass
        (ThirdLayer.PopulationTransfer.oldUnion (ThirdLayer.PopulationTransfer.asExperiment E)) Z := by
  let X := ThirdLayer.PopulationTransfer.asExperiment E
  have mem (g : List GridPoint) (x : ThirdLayer.Site) :
      FirstSource.point x ∈ g ↔ x ∈ g.map ThirdLayer.PopulationTransfer.loc := by
    constructor
    · exact fun h => List.mem_map.mpr ⟨FirstSource.point x,h,rfl⟩
    · rintro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact hp
  have eventEq (i : E.population.Ω) :
      indicator (selected true (E.population.outcome i)) (Z.image FirstSource.point) =
        JointPattern.event (ThirdLayer.PopulationTransfer.oldUnion X i) Z := by
    have membership (x : ThirdLayer.Site) :
        FirstSource.point x ∈ selected true (E.population.outcome i) ↔
          x ∈ ThirdLayer.PopulationTransfer.oldUnion X i := by
      simp only [selected,if_true,ThirdLayer.PopulationTransfer.oldUnion,
        Finset.mem_union,List.mem_toFinset,ThirdLayer.PopulationTransfer.Experiment.first,
        ThirdLayer.PopulationTransfer.Experiment.second,←mem]
      rfl
    have iff : Z.image FirstSource.point ⊆ selected true (E.population.outcome i) ↔
        Z ⊆ ThirdLayer.PopulationTransfer.oldUnion X i := by
      constructor
      · exact fun h x hx => (membership x).mp (h (Finset.mem_image_of_mem _ hx))
      · intro h x hx
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        exact (membership z).mpr (h hz)
    exact if_congr iff rfl rfl
  unfold inclusion Population.average JointPattern.marginal
  simp_rw [eventEq]
  change _ = ∑ i ∈ Finset.univ.filter (fun i => 0 < X.law.mass i), _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases positive : 0 < X.law.mass i
  · rw [if_pos positive]
    rfl
  · have zero : E.population.mass i = 0 := (not_lt.mp positive).antisymm (E.population.nonneg i)
    rw [if_neg positive,zero,zero_mul]

/-- Coarse spread for arbitrary unions of at most 80 prescribed sites, again on
the same population. This supplies the exceptional-pair terms in Section 7. -/
theorem inclusion_coarse {c n} (E : Construction c n)
    (w : ThirdLayer.SquareReference.MomentPaperWindow E)
    (V : Finset GridPoint) (small : V.card ≤ 80) :
    inclusion E true V ≤ 4*(2*SecondGraph.W E.H/(n:ℚ))^V.card := by
  let Z := V.image ThirdLayer.PopulationTransfer.loc
  have inj : Function.Injective ThirdLayer.PopulationTransfer.loc := by
    intro a b h
    exact congrArg FirstSource.point h
  have size : Z.card = V.card := Finset.card_image_of_injective _ inj
  have recover : Z.image FirstSource.point = V := by
    ext x
    simp [Z,Finset.image_image,Function.comp_def,ThirdLayer.PopulationTransfer.loc,FirstSource.point]
  have bound := ThirdLayer.ThirdSpread.old_spread_twenty E w Z (size ▸ small)
  dsimp only at bound
  rw [←inclusion_coordinates,recover,size] at bound
  exact bound

end
end NoFourCircle.DeletionConcentration
