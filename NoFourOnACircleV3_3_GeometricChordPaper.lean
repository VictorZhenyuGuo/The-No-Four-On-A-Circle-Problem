import NoFourOnACircleV3_3_GeometricChordTheorem
import NoFourOnACircleV3_3_GeometricChordWeights
import NoFourOnACircleV3_3_GeometricChordDeficit

/-! # Finite-set endpoints with the manuscript's literal row-weight formula -/
namespace NoFourCircle.GeometricChords
open Filter
open scoped BigOperators Topology
noncomputable section

/-- The literal definition w_j=sum_{y:(j,y) in X}(r_y-1). -/
def w (X : Finset GridPoint) (j : ℤ) : ℕ :=
  ∑p∈column X j,(rowSize X p.y-1)

theorem w_eq_endpointWeight (X : Finset GridPoint) (j : ℤ) : w X j=endpointWeight X j :=
  (endpointWeight_eq_row_sum X j).symm

/-- Proposition 8.5 with a finite point set, Euclidean admissibility, Q and w_j. -/
theorem paper_length_deficit {n : ℕ} (hn : 3≤n) (X : Finset GridPoint)
    (box : X⊆(squarePoints n).toFinset) (legal : EuclideanSemantics.CapacityAdmissible X.toList)
    (cap : ∀j : ℕ,j<n → w X j≤4) :
    max 0 (Q X-((n:ℝ)-1)*(3*(n:ℝ)-2))/((n:ℝ)-2)^2≤5*(n:ℝ)-3-2*(X.card:ℝ) := by
  apply length_deficit hn X box ((EuclideanSemantics.admissible_iff_capacity _).mpr legal)
  intro j hj
  rw [←w_eq_endpointWeight]
  exact cap j hj

/-- The sufficient condition from the final sentence of the paper's proof. -/
theorem paper_length_deficit_of_sparse_triples {n : ℕ} (hn : 3≤n) (X : Finset GridPoint)
    (box : X⊆(squarePoints n).toFinset) (legal : EuclideanSemantics.CapacityAdmissible X.toList)
    (sparse : SparseTripleIntersections X) :
    max 0 (Q X-((n:ℝ)-1)*(3*(n:ℝ)-2))/((n:ℝ)-2)^2≤5*(n:ℝ)-3-2*(X.card:ℝ) := by
  have admissible:=(EuclideanSemantics.admissible_iff_capacity _).mpr legal
  exact length_deficit hn X box admissible (fun j _=>endpointWeight_le_four X admissible sparse j)

/-- The paper's long-chord asymptotic, with the same literal finite-set w_j. -/
theorem paper_long_chord_asymptotic (θ ε : ℝ) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀X : Finset GridPoint,X⊆(squarePoints n).toFinset →
      EuclideanSemantics.CapacityAdmissible X.toList →
      (∀j : ℕ,j<n → w X j≤4) → θ*(n:ℝ)≤((longChords n X).card:ℝ) →
      (X.card:ℝ)≤(5*(n:ℝ)-3)/2-(θ/2-ε)*(n:ℝ)/Real.log n := by
  filter_upwards [long_chord_asymptotic θ ε ep] with n all
  intro X box legal cap many
  apply all X box ((EuclideanSemantics.admissible_iff_capacity _).mpr legal) _ many
  intro j hj
  rw [←w_eq_endpointWeight]
  exact cap j hj

end
end NoFourCircle.GeometricChords
