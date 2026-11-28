import NoFourOnACircleV3_3_HostThirdPartition

/-! # The uniform geometric compensation-loss estimate on the host -/
namespace NoFourCircle.HostThird
open CyclicProjection SpecialProjection MaskProjection HostAxisMass HostKernel HostRanks
open RootTestVariance SpecialRanks JointPattern.Grid PaperPattern.Rejection
noncomputable section
open scoped BigOperators

private theorem rank_slice_linear (N : ℕ) (pos : ℕ → ℤ) (s : ℤ)
    (a b : ℚ) (f g : ℤ → ℚ) :
    rankSlice N pos s (fun z => a*f z+b*g z) =
      a*rankSlice N pos s f+b*rankSlice N pos s g := by
  unfold rankSlice
  rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  split <;> simp

def combinedUnwrapped (D : Data) (F : MaskProjection.Fiber) : ℚ :=
  firstCoefficient D F.N * singleUnwrapped F D.H +
    secondCoefficient D F.N * doubleUnwrapped F D.H

theorem rank_combined_decomposition (D : Data) (hh : 2 < D.H) (N : ℕ)
    (pos : ℕ → ℤ) (order : ∀ i j, i<N → j<N → i<j → pos i<pos j) (s : ℤ) :
    rankSlice N pos s (combinedRankWeight D N) =
      combinedUnwrapped D (rankedFiber N pos order s) + combinedWrapped D N pos s := by
  by_cases nz : N=0
  · subst N
    simp [rankSlice, combinedUnwrapped, combinedWrapped, singleUnwrapped, doubleUnwrapped,
      unwrappedMixture, singleWrapped, doubleWrapped, wrappedMass, rankedFiber]
  have np := Nat.pos_of_ne_zero nz
  change rankSlice N pos s (fun z => firstCoefficient D N*Kline N (halfBand N D.H) z+
    secondCoefficient D N*J N (halfBand N D.H) z 0) = _
  rw [rank_slice_linear, single_kernel_slice N np hh pos order s, double_kernel_slice N np hh pos order s]
  unfold combinedUnwrapped combinedWrapped
  change _ = (firstCoefficient D N * _ + secondCoefficient D N * _) + _
  ring

theorem actual_intercept_slice (D : Data) (e : Key) (k : ℕ) (s : ℤ) :
    sumF (HostAxisMass.fiber D.n D.host e k) (fun p => sumF (HostAxisMass.fiber D.n D.host e k) (fun q =>
      if major e p+major e q=s then
        D.prefactor*D.partnerDensity (dir e) p q+D.α*D.β*kernel D.n D.host D.H (dir e) p q else 0)) =
    rankSlice (HostAxisMass.fiber D.n D.host e k).length (interceptPosition D.n D.host e k) s
      (combinedRankWeight D (HostAxisMass.fiber D.n D.host e k).length) := by
  by_cases empty : HostAxisMass.fiber D.n D.host e k = []
  · simp [empty, sumF, rankSlice]
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ empty
  have eq := HostAxisMass.fiber_eq_line hp
  have position_eq : interceptPosition D.n D.host e k = position D.n D.host e p := by
    funext i
    unfold interceptPosition position
    simp only [eq]
  rw [position_eq, eq]
  exact actual_combined_slice D e p s

def wrappedProjection (D : Data) (e : Key) (s : ℤ) : ℚ :=
  (∑ k ∈ Finset.range (2*D.n), combinedWrapped D (HostAxisMass.fiber D.n D.host e k).length
    (interceptPosition D.n D.host e k) (sliceLabel D.n e k s)) / (D.n:ℚ)^2

theorem actual_projection_decomposition (D : Data) (hh : 2 < D.H) (e : Key) (s : ℤ) :
    D.prefactor * D.projected (Pools.axis (dir e) (SpecialProjection.label D.n e s)) +
      D.α*D.β*kernelProjection D e s =
    noWrapProjection D e (fun k => sliceLabel D.n e k s) + wrappedProjection D e s := by
  rw [actual_combined_partition]
  simp_rw [actual_intercept_slice]
  have each (k : ℕ) := rank_combined_decomposition D hh
    (HostAxisMass.fiber D.n D.host e k).length (interceptPosition D.n D.host e k)
    (intercept_position_order D.n D.host e k) (sliceLabel D.n e k s)
  simp_rw [each]
  rw [Finset.sum_add_distrib, add_div]
  rfl

theorem wrapped_projection_nonnegative (D : Data) (np : 0 < D.n) (positive : 0 < D.density)
    (aa : 0 ≤ D.α ∧ D.α ≤ 1) (bb : 0 ≤ D.β ∧ D.β ≤ 1) (e : Key) (s : ℤ) :
    0 ≤ wrappedProjection D e s := by
  apply div_nonneg _ (sq_nonneg _)
  apply Finset.sum_nonneg
  intro k _
  have coeff := coefficient_bounds D np positive aa bb _ (intercept_length_le D.n D.host e k)
  exact add_nonneg (mul_nonneg coeff.1.1 (single_wrapped_nonnegative ..))
    (mul_nonneg coeff.2.1 (double_wrapped_nonnegative ..))

theorem total_projection_excess (D : Data) (np : 0 < D.n) (positive : 0 < D.density)
    (hh : 2 < D.H) (aa : 0 ≤ D.α ∧ D.α ≤ 1) (bb : 0 ≤ D.β ∧ D.β ≤ 1) (e : Key) :
    (∑ s ∈ Finset.range (2*D.n-1), max
      (D.prefactor*D.projected (Pools.axis (dir e) (SpecialProjection.label D.n e s))+
        D.α*D.β*kernelProjection D e s-1) 0) / (D.n:ℚ) ≤ 5/D.H+6*D.H/D.n := by
  have nr : (0:ℚ) < D.n := Nat.cast_pos.mpr np
  have each (s : ℕ) : max
      (D.prefactor*D.projected (Pools.axis (dir e) (SpecialProjection.label D.n e s))+
        D.α*D.β*kernelProjection D e s-1) 0 ≤ 3*D.H/D.n+wrappedProjection D e s := by
    rw [actual_projection_decomposition D hh]
    apply max_le
    · have bound := no_wrap_projection_bound D np positive hh aa bb e (fun k => sliceLabel D.n e k s)
      linarith
    · exact add_nonneg (by positivity) (wrapped_projection_nonnegative D np positive aa bb e s)
  have sum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.range (2*D.n-1)) => each s)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have cardinal : ((2*D.n-1:ℕ):ℚ) ≤ 2*D.n := by exact_mod_cast Nat.sub_le (2*D.n) 1
  have constbound := mul_le_mul_of_nonneg_right cardinal (by positivity : (0:ℚ) ≤ 3*D.H/D.n)
  have constanteq : (2*(D.n:ℚ))*(3*D.H/D.n)=6*D.H := by field_simp; ring
  rw [constanteq] at constbound
  have wrap := total_wrapped_bound D np positive hh aa bb e
  have wrapeq : (∑ s ∈ Finset.range (2*D.n-1), wrappedProjection D e s) / (D.n:ℚ) =
      (∑ s ∈ Finset.range (2*D.n-1), ∑ k ∈ Finset.range (2*D.n), combinedWrapped D
        (HostAxisMass.fiber D.n D.host e k).length (interceptPosition D.n D.host e k)
          (sliceLabel D.n e k s)) / (D.n:ℚ)^3 := by
    unfold wrappedProjection
    simp only [div_eq_mul_inv, ←Finset.sum_mul]
    ring
  rw [←wrapeq] at wrap
  have divided := div_le_div_of_nonneg_right sum nr.le
  have constant := div_le_div_of_nonneg_right constbound nr.le
  rw [add_div] at divided
  linarith

end
end NoFourCircle.HostThird
