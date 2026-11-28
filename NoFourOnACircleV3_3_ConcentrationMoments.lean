import NoFourOnACircleV3_2_TwoLayerTheorem
import Mathlib.Tactic.LinearCombination

/-! # Count moments on the actual two-layer probability space

All observables below use `Construction.population`, the actual joint sampler.
No replacement distribution or concentration hypothesis is introduced.
-/
namespace NoFourCircle.DeletionConcentration
open TwoColourPopulation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The first matching or its disjoint union with the second matching. -/
def selected (both : Bool) (o : List GridPoint × List GridPoint) : Finset GridPoint :=
  if both then o.1.toFinset ∪ o.2.toFinset else o.1.toFinset

def indicator (S V : Finset GridPoint) : ℚ := if V ⊆ S then 1 else 0

/-- Probability of an event under the actual joint population. -/
def probability {c n} (E : Construction c n)
    (P : (List GridPoint × List GridPoint) → Prop) : ℚ :=
  E.population.average (fun o => if P o then 1 else 0)

def inclusion {c n} (E : Construction c n) (both : Bool) (V : Finset GridPoint) : ℚ :=
  E.population.average (fun o => indicator (selected both o) V)

/-- The number of members of a geometric family that occur in the sample. -/
def count (both : Bool) (Q : Finset (Finset GridPoint))
    (o : List GridPoint × List GridPoint) : ℚ :=
  ∑ V ∈ Q, indicator (selected both o) V

private theorem indicator_mul (S A B : Finset GridPoint) :
    indicator S A * indicator S B = indicator S (A ∪ B) := by
  simp only [indicator, Finset.union_subset_iff]
  by_cases a : A ⊆ S <;> by_cases b : B ⊆ S <;> simp [a,b]

private theorem average_sum {α ι : Type} (P : Population α) (A : Finset ι)
    (f : ι → α → ℚ) : P.average (fun o => ∑ i ∈ A, f i o) = ∑ i ∈ A, P.average (f i) := by
  unfold Population.average
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Exact first moment, with the actual inclusion probabilities. -/
theorem expected_count {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) :
    E.population.average (count both Q) = ∑ V ∈ Q, inclusion E both V := by
  exact average_sum E.population Q (fun V o => indicator (selected both o) V)

/-- Exact second moment. Intersections and diagonals are retained, and the
joint event depends on the union of the two sets of prescribed sites. -/
theorem expected_count_square {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) :
    E.population.average (fun o => (count both Q o)^2) =
      ∑ A ∈ Q, ∑ B ∈ Q, inclusion E both (A ∪ B) := by
  have expand (o : List GridPoint × List GridPoint) : (count both Q o)^2 =
      ∑ A ∈ Q, ∑ B ∈ Q, indicator (selected both o) (A ∪ B) := by
    unfold count
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    exact indicator_mul _ _ _
  simp_rw [expand]
  rw [average_sum]
  apply Finset.sum_congr rfl
  intro A _
  exact average_sum _ Q (fun B o => indicator (selected both o) (A ∪ B))

theorem centered_second_moment {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) (center : ℚ) :
    E.population.average (fun o => (count both Q o - center)^2) =
      (∑ A ∈ Q, ∑ B ∈ Q, inclusion E both (A ∪ B)) -
        2 * center * (∑ V ∈ Q, inclusion E both V) + center^2 := by
  rw [← expected_count_square E both Q, ← expected_count E both Q]
  unfold Population.average
  have total := E.population.total
  calc
    _ = (∑ i, E.population.mass i * (count both Q (E.population.outcome i))^2) -
        2 * center * (∑ i, E.population.mass i * count both Q (E.population.outcome i)) +
        center^2 * (∑ i, E.population.mass i) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [total,mul_one]

/-- Chebyshev's estimate on the actual law, centered at any specified value.
The right hand side consists entirely of observable finite inclusion sums. -/
theorem count_deviation {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) (center t : ℚ) (positive : 0 < t) :
    probability E (fun o => t ≤ |count both Q o - center|) ≤
      ((∑ A ∈ Q, ∑ B ∈ Q, inclusion E both (A ∪ B)) -
        2 * center * (∑ V ∈ Q, inclusion E both V) + center^2) / t^2 := by
  rw [← centered_second_moment E both Q center]
  apply (le_div_iff₀ (sq_pos_of_pos positive)).mpr
  unfold probability Population.average
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have mass := E.population.nonneg i
  dsimp only
  by_cases hit : t ≤ |count both Q (E.population.outcome i) - center|
  · rw [if_pos hit,mul_one]
    apply mul_le_mul_of_nonneg_left _ mass
    have bound := sq_le_sq₀ positive.le (abs_nonneg _) |>.mpr hit
    simpa only [sq_abs] using bound
  · rw [if_neg hit,mul_zero,zero_mul]
    exact mul_nonneg mass (sq_nonneg _)

/-- Markov bound for any family of simultaneous configurations, on the same
actual law. In particular this applies to intersecting pairs of quadruples. -/
theorem count_large {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) (t : ℚ) (positive : 0 < t) :
    probability E (fun o => t ≤ count both Q o) ≤
      (∑ V ∈ Q, inclusion E both V) / t := by
  rw [← expected_count E both Q]
  apply (le_div_iff₀ positive).mpr
  unfold probability Population.average
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have mass := E.population.nonneg i
  dsimp only
  by_cases hit : t ≤ count both Q (E.population.outcome i)
  · rw [if_pos hit,mul_one]
    exact mul_le_mul_of_nonneg_left hit mass
  · rw [if_neg hit,mul_zero,zero_mul]
    apply mul_nonneg mass
    exact Finset.sum_nonneg (fun V _ => by unfold indicator; split <;> norm_num)

end
end NoFourCircle.DeletionConcentration
