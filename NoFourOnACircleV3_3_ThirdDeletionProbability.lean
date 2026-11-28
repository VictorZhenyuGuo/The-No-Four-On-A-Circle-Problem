import NoFourOnACircleV3_3_DeletionOmission

/-! Marginal probability transfer from the actual old union to the actual
three-layer population, and the literal typical-size event in Section 7. -/
namespace NoFourCircle.ActualDeletion
open ThirdGraph ThirdLayer ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open ThirdLayer.ThirdSpread TwoColourPopulation DeletionConcentration FirstSource PaperScale
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

/-- An event under the full conditional sampler is bounded by any old-history
event that it entails, since each last-layer distribution has total mass one. -/
theorem union_probability_le_old {c n} (E : Construction c n) (last : LastLayer E)
    (P : Finset ThirdLayer.Site → Prop) (G : (List GridPoint × List GridPoint) → Prop)
    (implies : ∀i j, P ((unionLaw E last).outcome ⟨i,j⟩) → G (E.population.outcome i)) :
    (unionLaw E last).average (fun Y => if P Y then (1:ℚ) else 0) ≤ probability E G := by
  change (∑ o : (Σi : E.population.Ω,(last i).Ω),
    (E.population.mass o.1*(last o.1).mass o.2)*
      (if P ((unionLaw E last).outcome o) then (1:ℚ) else 0)) ≤
    ∑i, E.population.mass i*(if G (E.population.outcome i) then (1:ℚ) else 0)
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro i _
  simp_rw [mul_assoc]
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (E.population.nonneg i)
  calc
    _ ≤ ∑j, (last i).mass j*(if G (E.population.outcome i) then (1:ℚ) else 0) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ ((last i).nonneg j)
      by_cases hp : P ((unionLaw E last).outcome ⟨i,j⟩)
      · simp [hp,implies i j hp]
      · simp only [hp,if_false]
        split <;> norm_num
    _ = _ := by rw [←Finset.sum_mul,Population.total,one_mul]

def typicalSize (n : ℕ) (ε : ℝ) (Y : Finset ThirdLayer.Site) : Prop :=
  ∀A : Finset GridPoint, A ⊆ Y.image point → IsAdmissible A.toList →
    (A.card:ℝ) ≤ (((5*n-3)/2 : ℕ):ℝ) -
      (16*(7/(10*Real.pi^2))-ε)*(n:ℝ)/(R n:ℝ)

/-- A failed typical-size bound entails a deviation of the actual deletion
number. No independence between the third layer and the first two is used. -/
theorem typical_failure_deletion {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧
      (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)
    (ε : ℝ) (o : (actualUnion E w degrees).Ω)
    (bad : ¬typicalSize n ε ((actualUnion E w degrees).outcome o)) :
    ε ≤ |(R n:ℝ)/(n:ℝ)*(PackingLaw.deletionNumber
      (selected true (E.population.outcome o.1)).toList:ℝ) - 16*(7/(10*Real.pi^2))| := by
  unfold typicalSize at bad
  push_neg at bad
  obtain ⟨A, inside, legal, large⟩ := bad
  have cap := actual_admissible_size E w degrees o A inside legal
  have cap' : (A.card:ℝ)+(PackingLaw.deletionNumber
      (selected true (E.population.outcome o.1)).toList:ℝ) ≤ (((5*n-3)/2:ℕ):ℝ) := by exact_mod_cast cap
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  have rp : (0:ℝ)<R n := by exact_mod_cast E.window.positiveR
  have low : (PackingLaw.deletionNumber (selected true (E.population.outcome o.1)).toList:ℝ) <
      (16*(7/(10*Real.pi^2))-ε)*(n:ℝ)/(R n:ℝ) := by linarith only [large,cap']
  have scaled := mul_lt_mul_of_pos_left low (div_pos rp np)
  have cancel : (R n:ℝ)/(n:ℝ)*((16*(7/(10*Real.pi^2))-ε)*(n:ℝ)/(R n:ℝ)) =
      16*(7/(10*Real.pi^2))-ε := by field_simp
  rw [cancel] at scaled
  have abs := neg_le_abs ((R n:ℝ)/(n:ℝ)*(PackingLaw.deletionNumber
      (selected true (E.population.outcome o.1)).toList:ℝ)-16*(7/(10*Real.pi^2)))
  linarith only [scaled,abs]

theorem typical_failure_probability {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧
      (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n) (ε : ℝ) :
    (actualUnion E w degrees).average (fun Y => if ¬typicalSize n ε Y then (1:ℚ) else 0) ≤
      probability E (fun o => ε ≤ |(R n:ℝ)/(n:ℝ)*(PackingLaw.deletionNumber
        (selected true o).toList:ℝ)-16*(7/(10*Real.pi^2))|) := by
  have bound := union_probability_le_old E (actualLast E w degrees)
    (fun Y => ¬typicalSize n ε Y)
    (fun o => ε ≤ |(R n:ℝ)/(n:ℝ)*(PackingLaw.deletionNumber
      (selected true o).toList:ℝ)-16*(7/(10*Real.pi^2))|)
    (fun i j bad => typical_failure_deletion E w degrees ε ⟨i,j⟩ bad)
  convert bound using 1
  congr 1
  funext Y
  by_cases h : typicalSize n ε Y <;> simp [h]

end
end NoFourCircle.ActualDeletion
