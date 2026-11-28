import NoFourOnACircleV3_3_HostThirdNoWrap

/-! # Uniform host no-wrap projection bound

All intercept classes are the actual filtered host lines.  Their lengths
partition the host exactly, and their rank coordinates retain the
original physical reflection equation.
-/
namespace NoFourCircle.HostThird
open RootTestGeometry RootTestVariance SpecialRanks JointPattern.Grid
open HostKernel HostAxisMass HostRanks MaskProjection
noncomputable section
open scoped BigOperators

def interceptPosition (n : ℕ) (host : Finset GridPoint) (e : Key) (k i : ℕ) : ℤ :=
  if h : i < (HostAxisMass.fiber n host e k).length then
    major e ((HostAxisMass.fiber n host e k)[i]) else 0

theorem intercept_position_order (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ) :
    ∀ i j, i < (HostAxisMass.fiber n host e k).length →
      j < (HostAxisMass.fiber n host e k).length → i < j →
      interceptPosition n host e k i < interceptPosition n host e k j := by
  intro i j hi hj lt
  have nonempty : HostAxisMass.fiber n host e k ≠ [] := by intro eq; simp [eq] at hi
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ nonempty
  have eq := HostAxisMass.fiber_eq_line hp
  have board := (HostAxisMass.mem_fiber ..).mp hp |>.1
  have h := HostRanks.position_order n host e p board i j (eq ▸ hi) (eq ▸ hj) lt
  simpa only [HostRanks.position, interceptPosition, eq] using h

def interceptFiber (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ) (s : ℤ) :
    MaskProjection.Fiber :=
  rankedFiber (HostAxisMass.fiber n host e k).length (interceptPosition n host e k)
    (intercept_position_order n host e k) s

theorem intercept_length_le (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ) :
    (HostAxisMass.fiber n host e k).length ≤ n := by
  by_cases empty : HostAxisMass.fiber n host e k = []
  · simp [empty]
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ empty
  have eq := HostAxisMass.fiber_eq_line hp
  rw [eq]
  apply (HostKernel.line_length_le n host (dir e) p).trans
  exact RootTestGeometry.line_choice_count p (dir e) (by cases e <;> simp [dir])

theorem density_bounds (D : Data) : 0 ≤ D.density ∧ D.density ≤ 1 := by
  constructor
  · unfold Data.density
    positivity
  by_cases zero : D.n = 0
  · simp [Data.density, zero]
  have np : (0:ℚ) < D.n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
  apply (div_le_one (sq_pos_of_pos np)).mpr
  have length := List.length_filter_le (fun p => decide (p ∈ D.host)) (squarePoints D.n)
  rw [show squarePoints D.n = rectanglePoints D.n D.n from rfl, length_rectanglePoints] at length
  change ((HostAxisMass.allowed D.n D.host).length : ℚ) ≤ (D.n:ℚ)^2
  exact_mod_cast (show (HostAxisMass.allowed D.n D.host).length ≤ D.n^2 by simpa [pow_two] using length)

theorem prefactor_density_cap (D : Data) (positive : 0 < D.density) :
    D.density * (2*D.prefactor+1)/2 ≤ 1 := by
  have upper : D.prefactor ≤ 1/D.density-1/2 := min_le_right _ _
  have bound := mul_le_mul_of_nonneg_left upper positive.le
  have cancel : D.density*(1/D.density) = 1 := by field_simp
  nlinarith

def noWrapProjection (D : Data) (e : Key) (s : ℕ → ℤ) : ℚ :=
  (∑ k ∈ Finset.range (2*D.n),
    let F := interceptFiber D.n D.host e k (s k)
    let frac := (F.N:ℚ)/D.n
    (D.prefactor*(D.α+D.β-D.α*D.β*frac)+D.α*D.β) * singleUnwrapped F D.H +
      (D.prefactor*D.α*D.β*frac) * doubleUnwrapped F D.H) / (D.n:ℚ)^2

/-- The no-wrap part of fU+a is at most 1+3H/n for every physical
label, uniformly over the host and its density. -/
theorem no_wrap_projection_bound (D : Data) (np : 0 < D.n) (positive : 0 < D.density)
    (hh : 2 < D.H) (aa : 0 ≤ D.α ∧ D.α ≤ 1) (bb : 0 ≤ D.β ∧ D.β ≤ 1)
    (e : Key) (s : ℕ → ℤ) : noWrapProjection D e s ≤ 1 + 3*D.H/D.n := by
  have nr : (0:ℚ) < D.n := Nat.cast_pos.mpr np
  have fb := prefactor_and_mass D positive (density_bounds D).2
  have f0 : 0 ≤ D.prefactor := by linarith [fb.1]
  have coeff : D.prefactor*(D.α+D.β)+D.α*D.β ≤ 2*D.prefactor+1 := by
    have ab := mul_le_mul aa.2 bb.2 bb.1 (by norm_num : (0:ℚ) ≤ 1)
    have sum := mul_le_mul_of_nonneg_left (add_le_add aa.2 bb.2) f0
    linarith
  have linebound (k : ℕ) :
      let F := interceptFiber D.n D.host e k (s k)
      let frac := (F.N:ℚ)/D.n
      (D.prefactor*(D.α+D.β-D.α*D.β*frac)+D.α*D.β) * singleUnwrapped F D.H +
        (D.prefactor*D.α*D.β*frac) * doubleUnwrapped F D.H ≤
      (2*D.prefactor+1)*(((HostAxisMass.fiber D.n D.host e k).length:ℚ)/2+D.H/2) := by
    dsimp only
    have frac0 : 0 ≤ ((interceptFiber D.n D.host e k (s k)).N:ℚ)/D.n := by positivity
    have frac1 : ((interceptFiber D.n D.host e k (s k)).N:ℚ)/D.n ≤ 1 := by
      apply (div_le_one nr).mpr
      exact_mod_cast intercept_length_le D.n D.host e k
    exact (combined_unwrapped_bound _ hh f0 aa.1 aa.2 bb.1 bb.2 frac0 frac1).trans
      (mul_le_mul_of_nonneg_right coeff (by positivity))
  have summed := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (2*D.n)) => linebound k)
  have lengths : (∑ k ∈ Finset.range (2*D.n), ((HostAxisMass.fiber D.n D.host e k).length:ℚ)) =
      ((HostAxisMass.allowed D.n D.host).length:ℚ) := by exact_mod_cast fiber_lengths D.n D.host e
  have total : (∑ k ∈ Finset.range (2*D.n),
      (2*D.prefactor+1)*(((HostAxisMass.fiber D.n D.host e k).length:ℚ)/2+D.H/2)) =
      (2*D.prefactor+1)*(((HostAxisMass.allowed D.n D.host).length:ℚ)/2+D.n*D.H) := by
    rw [←Finset.mul_sum, Finset.sum_add_distrib]
    simp only [div_eq_mul_inv, ←Finset.sum_mul, lengths, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [total] at summed
  have normal := div_le_div_of_nonneg_right summed (sq_nonneg (D.n:ℚ))
  have normalized : (2*D.prefactor+1)*(((HostAxisMass.allowed D.n D.host).length:ℚ)/2+D.n*D.H) /
      (D.n:ℚ)^2 = D.density*(2*D.prefactor+1)/2 + (2*D.prefactor+1)*D.H/D.n := by
    unfold Data.density
    field_simp
  rw [normalized] at normal
  have cap := prefactor_density_cap D positive
  have error := mul_le_mul_of_nonneg_right (show 2*D.prefactor+1 ≤ 3 by linarith [fb.2.1])
    (div_nonneg (by linarith : 0 ≤ D.H) (Nat.cast_nonneg D.n))
  change noWrapProjection D e s ≤ _ at normal
  simp only [←mul_div_assoc] at error
  linarith

end
end NoFourCircle.HostThird
