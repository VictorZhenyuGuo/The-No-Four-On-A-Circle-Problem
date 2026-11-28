import NoFourOnACircleV3_3_HostKernel

/-! # Normalized line records after reranking an arbitrary host

The occupancy on a line of length N is αN/n or βN/n.  Its value need
not agree with the occupancy on another parallel line.  Normalization and
the root-response identity hold at each individual allowed line length.
-/
namespace NoFourCircle.HostRecords
open HostKernel LineRecords RootTestVariance
noncomputable section

private theorem average_eq_sum (L : List GridPoint) (f : GridPoint → ℚ) :
    LineRecords.average L f = sumF L f / (L.length : ℚ) := rfl

theorem normalized_row (L : List GridPoint) (nd : L.Nodup) (H : ℚ)
    {p : GridPoint} (hp : p ∈ L) :
    LineRecords.average L (rankKernel L H p) = 1 := by
  rw [average_eq_sum, kernel_row L nd H hp]
  exact div_self (Nat.cast_ne_zero.mpr (List.length_pos_of_mem hp).ne')

theorem normalized_column (L : List GridPoint) (nd : L.Nodup) {H : ℚ} (hh : 2 < H)
    {q : GridPoint} (hq : q ∈ L) :
    LineRecords.average L (fun p => rankKernel L H p q) = 1 := by
  rw [average_eq_sum, kernel_column L nd hh hq]
  exact div_self (Nat.cast_ne_zero.mpr (List.length_pos_of_mem hq).ne')

/-- This is a probability-one identity for every individual host line;
no common density of parallel lines is assumed. -/
theorem mass_one (L : List GridPoint) (nd : L.Nodup) (nonempty : L ≠ [])
    (n : ℕ) (α β H : ℚ) :
    expectation L (α * ((L.length : ℚ) / n)) (β * ((L.length : ℚ) / n))
      (rankKernel L H) (fun _ => 1) = 1 :=
  unit_mass L nonempty _ _ _ (fun _ hp => normalized_row L nd H hp)

/-- The line response has exact mean one under the reranked host record
law, including the diagonal term in the two-mark case. -/
theorem response_one (L : List GridPoint) (nd : L.Nodup)
    (n : ℕ) (α β : ℚ) {H : ℚ} (hh : 2 < H) {p : GridPoint} (hp : p ∈ L) :
    expectation L (α * ((L.length : ℚ) / n)) (β * ((L.length : ℚ) / n))
      (rankKernel L H) (response (rankKernel L H p)) = 1 :=
  response_mean L _ _ _ _ (normalized_row L nd H hp)
    (fun _ hu => normalized_row L nd H hu)
    (fun _ hv => normalized_column L nd hh hv)

/-- The shared two-mark dependence retains a convolution term.  It is
not replaced by independent first and second root responses. -/
theorem forced_response (L : List GridPoint) (nd : L.Nodup)
    (n : ℕ) (α β H : ℚ) (p : GridPoint) {u : GridPoint} (hu : u ∈ L) :
    α * forced L (β * ((L.length : ℚ) / n)) (rankKernel L H) (rankKernel L H p) u +
      β * forced L (α * ((L.length : ℚ) / n)) (rankKernel L H) (rankKernel L H p) u =
      (α + β - α * β * ((L.length : ℚ) / n)) * rankKernel L H p u +
        α * β * ((L.length : ℚ) / n) *
          LineRecords.average L (fun v => rankKernel L H u v * rankKernel L H p v) :=
  forced_partner L α β _ _ _ u (normalized_row L nd H hu)

end
end NoFourCircle.HostRecords
