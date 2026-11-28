import NoFourOnACircleV3_2_SquareTheorem

/-!
# Conditional square and rectangular estimates

The estimates use positive real constants, the natural logarithm, and explicit
thresholds. The square-grid lemmas take geometric counting hypotheses, and
`rectangle_of_dense_host` takes the uniform host estimate as an argument.
-/
namespace NoFourCircle.PaperStatements
noncomputable section
open Filter SquareDeletion
open scoped Topology

/-- The rate statement of the manuscript's square-grid theorem.  The right
side uses natural-number subtraction and division, hence the stated floor. -/
def SquareRate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    5 * (n : ℝ) / 2 - C * n / Real.log n ≤ (F n : ℝ) ∧
    F n ≤ (5 * n - 3) / 2

/-- The limit assertion in the same square-grid theorem. -/
def SquareLimit : Prop :=
  Tendsto (fun n : ℕ => (F n : ℝ) / n) atTop (𝓝 (5 / 2 : ℝ))

theorem rateConstant_pos : 0 < rateConstant := by
  have dc : (0 : ℝ) ≤ (deleteCap : ℝ) := by
    exact_mod_cast scalar_caps.2.2
  unfold rateConstant
  push_cast
  positivity

/-- A positive power saving for the asymmetric cyclic quadruples is sufficient
for exactly the square rate and limit.  The counting input remains explicit. -/
theorem square_of_power_saving (counting : squarePowerSaving) :
    SquareRate ∧ SquareLimit := by
  constructor
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (power_saving_square_rate counting)
    exact ⟨rateConstant, rateConstant_pos, N, hN⟩
  · exact power_saving_square_limit counting

/-- Paper square theorem, conditional only on the stated diameter counting
estimate.  This is not an unconditional proof of that counting estimate. -/
theorem square_of_diameter_estimate (counting : diameterEstimate) :
    SquareRate ∧ SquareLimit :=
  square_of_power_saving (square_saving_of_diameter counting)

/-- The exact finite upper bound U(n,m), including its floor. -/
def rectangleUpper (n m : ℕ) : ℕ :=
  min (3 * m) ((2 * n + 3 * m - 3) / 2)

/-- The uniform natural-log rectangular rate for all sufficiently large m,
with no upper restriction on n. -/
def RectangleRate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, m ≤ n →
    0 ≤ (rectangleUpper n m : ℝ) - (rectF n m : ℝ) ∧
    (rectangleUpper n m : ℝ) - (rectF n m : ℝ) ≤ C * m / Real.log m

/-- Convert the existing integer-log rectangular estimate to the natural-log
statement using the uniform host estimate. -/
theorem rectangle_of_dense_host (input : DenseHostInput) : RectangleRate := by
  obtain ⟨C, N, bound⟩ := rectangle_rate_of_dense_host input
  have log2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((C : ℝ) + 1) * Real.log 2, mul_pos (by positivity) log2pos,
    max N 2, ?_⟩
  intro m hm n hn
  have m2 : 2 ≤ m := (le_max_right N 2).trans hm
  have mn : N ≤ m := (le_max_left N 2).trans hm
  have upper : rectF n m ≤ rectangleUpper n m := rectF_upper (m2.trans hn)
  have upperReal : (rectF n m : ℝ) ≤ rectangleUpper n m := by exact_mod_cast upper
  refine ⟨sub_nonneg.mpr upperReal, ?_⟩
  have twiceUpper : 2 * rectangleUpper n m ≤ min (6 * m) (2 * n + 3 * m) := by
    have a : rectangleUpper n m ≤ 3 * m := Nat.min_le_left _ _
    have b : rectangleUpper n m ≤ (2 * n + 3 * m - 3) / 2 := Nat.min_le_right _ _
    omega
  have rawNat : 2 * rectangleUpper n m * logScale m ≤
      2 * rectF n m * logScale m + C * m :=
    (Nat.mul_le_mul_right (logScale m) twiceUpper).trans (bound m mn n hn).2
  have rawReal : (2 * (rectangleUpper n m : ℝ) - 2 * (rectF n m : ℝ)) *
      (logScale m : ℝ) ≤ (C : ℝ) * m := by
    have lifted := (Nat.cast_le (α := ℝ)).mpr rawNat
    push_cast at lifted
    nlinarith only [lifted]
  have oneLog : (1 : ℝ) ≤ logScale m := by
    exact_mod_cast ((Nat.le_log2 (show m ≠ 0 by omega)).2
      (by simpa using m2) : 1 ≤ m.log2)
  have logpos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have floorEq : ⌊Real.logb 2 m⌋₊ = logScale m := by
    simpa [logScale, Nat.log2_eq_log_two] using Real.natFloor_logb_natCast 2 m
  have inc := Nat.lt_floor_add_one (Real.logb 2 m)
  rw [floorEq, Real.logb, div_lt_iff₀ log2pos] at inc
  have logBound : Real.log m ≤ (2 * (logScale m : ℝ)) * Real.log 2 := by
    calc
      _ ≤ ((logScale m : ℝ) + 1) * Real.log 2 := inc.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [oneLog]) log2pos.le
  have multiply := mul_le_mul_of_nonneg_left logBound (sub_nonneg.mpr upperReal)
  have scale := mul_le_mul_of_nonneg_right rawReal log2pos.le
  apply (le_div_iff₀ logpos).mpr
  nlinarith only [multiply, scale, mul_nonneg (Nat.cast_nonneg m) log2pos.le]

/-- The real-valued leading term appearing literally in the manuscript's
rectangular-grid theorem. -/
def rectangleLeading (n m : ℕ) : ℝ :=
  min (3 * (m : ℝ)) ((n : ℝ) + 3 * (m : ℝ) / 2)

/-- The manuscript's uniform rectangular asymptotic, with its error constant
and threshold made explicit. -/
def RectangleAsymptotic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, m ≤ n →
    rectangleLeading n m - C * m / Real.log m ≤ (rectF n m : ℝ) ∧
    (rectF n m : ℝ) ≤ rectangleLeading n m

/-- Exact conversion of the doubled integer leading term to the paper's real
minimum; this introduces no rounding error. -/
theorem rectangleLeading_eq (n m : ℕ) :
    rectangleLeading n m = ((min (6 * m) (2 * n + 3 * m) : ℕ) : ℝ) / 2 := by
  unfold rectangleLeading
  rcases le_total (6 * m) (2 * n + 3 * m) with h | h
  · have hr : 6 * (m : ℝ) ≤ 2 * (n : ℝ) + 3 * (m : ℝ) := by exact_mod_cast h
    have hmin : 3 * (m : ℝ) ≤ (n : ℝ) + 3 * (m : ℝ) / 2 := by linarith only [hr]
    rw [Nat.min_eq_left h, min_eq_left hmin]
    push_cast
    ring
  · have hr : 2 * (n : ℝ) + 3 * (m : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast h
    have hmin : (n : ℝ) + 3 * (m : ℝ) / 2 ≤ 3 * (m : ℝ) := by linarith only [hr]
    rw [Nat.min_eq_right h, min_eq_right hmin]
    push_cast
    ring

/-- The literal real-minimum rectangular statement follows from the existing
uniform host input.  The host construction is still an explicit hypothesis. -/
theorem rectangle_asymptotic_of_dense_host (input : DenseHostInput) :
    RectangleAsymptotic := by
  obtain ⟨C, N, bound⟩ := rectangle_rate_of_dense_host input
  have log2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((C : ℝ) + 1) * Real.log 2, mul_pos (by positivity) log2pos,
    max N 2, ?_⟩
  intro m hm n hn
  have m2 : 2 ≤ m := (le_max_right N 2).trans hm
  have mn : N ≤ m := (le_max_left N 2).trans hm
  obtain ⟨up, low⟩ := bound m mn n hn
  have upReal : 2 * (rectF n m : ℝ) ≤ ((min (6 * m) (2 * n + 3 * m) : ℕ) : ℝ) := by
    exact_mod_cast up
  have rawReal : (2 * rectangleLeading n m - 2 * (rectF n m : ℝ)) *
      (logScale m : ℝ) ≤ (C : ℝ) * m := by
    have lifted : ((min (6 * m) (2 * n + 3 * m) : ℕ) : ℝ) * (logScale m : ℝ) ≤
        2 * (rectF n m : ℝ) * (logScale m : ℝ) + (C : ℝ) * m := by
      exact_mod_cast low
    rw [rectangleLeading_eq]
    nlinarith only [lifted]
  have upper : (rectF n m : ℝ) ≤ rectangleLeading n m := by
    rw [rectangleLeading_eq]
    linarith only [upReal]
  refine ⟨?_, upper⟩
  have oneLog : (1 : ℝ) ≤ logScale m := by
    exact_mod_cast ((Nat.le_log2 (show m ≠ 0 by omega)).2
      (by simpa using m2) : 1 ≤ m.log2)
  have logpos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have floorEq : ⌊Real.logb 2 m⌋₊ = logScale m := by
    simpa [logScale, Nat.log2_eq_log_two] using Real.natFloor_logb_natCast 2 m
  have inc := Nat.lt_floor_add_one (Real.logb 2 m)
  rw [floorEq, Real.logb, div_lt_iff₀ log2pos] at inc
  have logBound : Real.log m ≤ (2 * (logScale m : ℝ)) * Real.log 2 := by
    calc
      _ ≤ ((logScale m : ℝ) + 1) * Real.log 2 := inc.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [oneLog]) log2pos.le
  have multiply := mul_le_mul_of_nonneg_left logBound (sub_nonneg.mpr upper)
  have scale := mul_le_mul_of_nonneg_right rawReal log2pos.le
  have deficit : rectangleLeading n m - (rectF n m : ℝ) ≤
      (((C : ℝ) + 1) * Real.log 2) * m / Real.log m := by
    apply (le_div_iff₀ logpos).mpr
    nlinarith only [multiply, scale, mul_nonneg (Nat.cast_nonneg m) log2pos.le]
  linarith only [deficit]

end
end NoFourCircle.PaperStatements
