import NoFourOnACircleV3_3_ConcentrationActual

/-! # Real deviation events on the actual finite sampler -/
namespace NoFourCircle.DeletionConcentration
open TwoColourPopulation
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem probability_nonneg {c n} (E : Construction c n) (P : (List GridPoint × List GridPoint) → Prop) :
    0≤probability E P := by
  unfold probability Population.average
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (E.population.nonneg i) (by dsimp only;split <;> norm_num))

theorem probability_mono {c n} (E : Construction c n)
    (P Q : (List GridPoint × List GridPoint) → Prop) (inc : ∀o,P o→Q o) :
    probability E P ≤ probability E Q := by
  unfold probability Population.average
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (E.population.nonneg i)
  dsimp only
  by_cases p : P (E.population.outcome i)
  · rw [if_pos p,if_pos (inc _ p)]
  · rw [if_neg p]
    split <;> norm_num

/-- Event containment need only hold on actual atoms of the constructed law. -/
theorem probability_atom_mono {c n} (E : Construction c n)
    (P Q : (List GridPoint × List GridPoint) → Prop)
    (inc : ∀i,P (E.population.outcome i)→Q (E.population.outcome i)) :
    probability E P ≤ probability E Q := by
  unfold probability Population.average
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (E.population.nonneg i)
  dsimp only
  by_cases p : P (E.population.outcome i)
  · rw [if_pos p,if_pos (inc i p)]
  · rw [if_neg p]
    split <;> norm_num

theorem probability_or_le {c n} (E : Construction c n)
    (P Q : (List GridPoint × List GridPoint) → Prop) :
    probability E (fun o => P o ∨ Q o) ≤ probability E P + probability E Q := by
  unfold probability Population.average
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (E.population.nonneg i)
  dsimp only
  by_cases p : P (E.population.outcome i) <;> by_cases q : Q (E.population.outcome i) <;> simp [p,q]

/-- Real thresholds and centers are allowed, so the probability statement can
use the literal π constant in the paper. -/
theorem scaled_count_chebyshev {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) (center : ℚ) (s t : ℝ) (positive : 0<t) :
    (probability E (fun o => t≤|s*(count both Q o:ℝ)-s*(center:ℝ)|):ℝ) ≤
      s^2*(E.population.average (fun o => (count both Q o-center)^2):ℝ)/t^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos positive)).mpr
  unfold probability Population.average
  push_cast
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have mass : (0:ℝ)≤E.population.mass i := by exact_mod_cast E.population.nonneg i
  dsimp only
  by_cases hit : t≤|s*(count both Q (E.population.outcome i):ℝ)-s*(center:ℝ)|
  · simp only [if_pos hit,Rat.cast_one,mul_one]
    have bound := (sq_le_sq₀ positive.le (abs_nonneg _)).mpr hit
    rw [sq_abs,←mul_sub,mul_pow] at bound
    exact (mul_le_mul_of_nonneg_left bound mass).trans_eq (by ring)
  · simp only [if_neg hit,Rat.cast_zero,mul_zero,zero_mul]
    positivity

/-- Markov for the real normalized overlap statistic, retaining all ordered
pair multiplicities. -/
theorem scaled_overlap_markov {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) (s t : ℝ) (s0 : 0≤s) (positive : 0<t) :
    (probability E (fun o => t≤s*(overlapCount both Q o:ℝ)):ℝ) ≤
      s*(E.population.average (overlapCount both Q):ℝ)/t := by
  apply (le_div_iff₀ positive).mpr
  unfold probability Population.average
  push_cast
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have mass : (0:ℝ)≤E.population.mass i := by exact_mod_cast E.population.nonneg i
  dsimp only
  by_cases hit : t≤s*(overlapCount both Q (E.population.outcome i):ℝ)
  · simp only [if_pos hit,Rat.cast_one,mul_one]
    exact (mul_le_mul_of_nonneg_left hit mass).trans_eq (by ring)
  · simp only [if_neg hit,Rat.cast_zero,mul_zero,zero_mul]
    have overlap0 : (0:ℚ)≤overlapCount both Q (E.population.outcome i) :=
      Finset.sum_nonneg (fun _ _ => by unfold indicator;split <;> norm_num)
    have overlapReal : (0:ℝ)≤(overlapCount both Q (E.population.outcome i):ℝ) := by exact_mod_cast overlap0
    exact mul_nonneg s0 (mul_nonneg mass overlapReal)

/-- Moving from the finite sharp center to the literal limiting center costs
only half the requested deviation tolerance. -/
theorem shifted_count_chebyshev {c n} (E : Construction c n) (both : Bool)
    (Q : Finset (Finset GridPoint)) (center : ℚ) (s a t : ℝ) (positive : 0<t)
    (close : |s*(center:ℝ)-a|≤t/2) :
    (probability E (fun o => t≤|s*(count both Q o:ℝ)-a|):ℝ) ≤
      4*s^2*(E.population.average (fun o => (count both Q o-center)^2):ℝ)/t^2 := by
  have inc (o) (hit : t≤|s*(count both Q o:ℝ)-a|) :
      t/2≤|s*(count both Q o:ℝ)-s*(center:ℝ)| := by
    have tri := abs_sub_le (s*(count both Q o:ℝ)) (s*(center:ℝ)) a
    linarith only [hit,tri,close]
  have mono : (probability E (fun o => t≤|s*(count both Q o:ℝ)-a|):ℝ) ≤
      (probability E (fun o => t/2≤|s*(count both Q o:ℝ)-s*(center:ℝ)|):ℝ) := by
    exact_mod_cast probability_mono E _ _ inc
  apply mono.trans
  exact (scaled_count_chebyshev E both Q center s (t/2) (by positivity)).trans_eq (by ring)

end
end NoFourCircle.DeletionConcentration
