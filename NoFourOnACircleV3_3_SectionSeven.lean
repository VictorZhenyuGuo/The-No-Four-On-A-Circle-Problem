import NoFourOnACircleV3_3_ThirdDeletionProbability
import NoFourOnACircleV3_3_ConcentrationTheorem
import NoFourOnACircleV3_2_ThreeLayerTheorem

/-! # The complete Section 7 theorem for the actual three-layer sampler

Both deletion limits and the resulting typical upper bound for all admissible
subsets are proved on the same populations used in the construction. Neither
CountLimits, an assumed deletion limit, nor an assumed union-size cap occurs
as a premise of the realization theorem below. -/
namespace NoFourCircle.SectionSeven
open Filter TwoColourPopulation PaperScale DeletionConcentration ActualDeletion
open ThirdGraph ThirdLayer.ThirdSpread ThirdLayer.SquareReference
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

/-- The last assertion of Theorem 7.1, uniformly for every actual sampler with
the previously established construction parameters. -/
theorem eventually_typical_size {c : ℝ} (cp : 0<c) (ε η : ℝ) (ep : 0<ε) (hp : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀E : Construction c n, NearUnit E → PatternLaw E →
    ∀w : MomentPaperWindow E,
    ∀degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧
      (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n,
    ((actualUnion E w degrees).average (fun Y => if ¬typicalSize n ε Y then (1:ℚ) else 0):ℝ) < η := by
  filter_upwards [eventually_deletion_concentration cp ε η ep hp] with n bound
  intro E near law w degrees
  have old := bound E near law w true
  have inc := (Rat.cast_le (K:=ℝ)).mpr (typical_failure_probability E w degrees ε)
  apply inc.trans_lt
  simpa only [normalizedDeletion,limitValue,if_true,collinearConstant] using old

/-- All conclusions of the manuscript's deletion theorem, realized by the
same actual three-layer sampler. This sampler also has the already-proved
near-5n/2 expected predeletion size. -/
theorem paper_deletion_theorem : ∃c : ℝ, 0<c ∧ ∀ε η : ℝ, 0<ε → 0<η →
    ∀ᶠ n : ℕ in atTop, ∃(E : Construction c n) (w : MomentPaperWindow E)
    (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧
      (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n),
    NearUnit E ∧ PatternLaw E ∧
    (n:ℚ)*(5/2-12800/(R n:ℚ)) ≤ (actualUnion E w degrees).average (fun Y => (Y.card:ℚ)) ∧
    (probability E (fun o =>
      ε≤|normalizedDeletion n false o-7/(10*Real.pi^2)| ∨
      ε≤|normalizedDeletion n true o-16*(7/(10*Real.pi^2))|):ℝ) < η ∧
    ((actualUnion E w degrees).average (fun Y => if ¬typicalSize n ε Y then (1:ℚ) else 0):ℝ) < η := by
  obtain ⟨c,cp,actual⟩ := three_layer_theorem
  refine ⟨c,cp,?_⟩
  intro ε η ep hp
  filter_upwards [actual,eventually_simultaneous_deletion cp ε η ep hp,
    eventually_typical_size cp ε η ep hp] with n data delete typical
  obtain ⟨E,w,degrees,near,law,_,_,_,size⟩ := data
  exact ⟨E,w,degrees,near,law,size,delete E near law w,typical E near law w degrees⟩

end
end NoFourCircle.SectionSeven
