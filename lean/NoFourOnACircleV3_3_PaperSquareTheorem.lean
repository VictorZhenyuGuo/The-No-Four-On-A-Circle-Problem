import NoFourOnACircleV3_3_ArithmeticSquareCounting
import NoFourOnACircleV3_2_PaperStatements
import NoFourOnACircleV3_2_NumericalDeficit

/-! # The unconditional square-grid theorem of the manuscript

The geometric power saving is proved on the actual asymmetric four-point
family. No counting or moment premise remains in the declarations below.
The sharper auxiliary diameter exponent is a separate claim.
-/
namespace NoFourCircle.PaperStatements
noncomputable section
open Filter
open scoped Topology

theorem square_theorem : SquareRate ∧ SquareLimit :=
  square_of_power_saving Arithmetic.square_power_saving

theorem square_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      5 * (n : ℝ) / 2 - C * n / Real.log n ≤ (F n : ℝ) ∧
      F n ≤ (5 * n - 3) / 2 := square_theorem.1

theorem square_limit :
    Tendsto (fun n : ℕ => (F n : ℝ) / n) atTop (𝓝 (5 / 2 : ℝ)) := square_theorem.2

theorem numerical_square_deficit : ∀ᶠ n : ℕ in atTop,
    5*(n:ℝ)/2-(2:ℝ)^2161*n/Real.log n≤F n ∧ F n≤(5*n-3)/2 :=
  SquareDeletion.explicit_square_deficit Arithmetic.square_power_saving

end
end NoFourCircle.PaperStatements
