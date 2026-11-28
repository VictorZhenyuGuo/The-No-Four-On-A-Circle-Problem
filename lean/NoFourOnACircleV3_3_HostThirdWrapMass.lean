import NoFourOnACircleV3_3_HostThirdRankWeights
import NoFourOnACircleV3_3_HostThirdLabels

/-! # Summed boundary loss over the actual host intercepts -/
namespace NoFourCircle.HostThird
open CyclicProjection HostAxisMass RootTestVariance SpecialRanks JointPattern.Grid
noncomputable section
open scoped BigOperators

def firstCoefficient (D : Data) (N : ℕ) : ℚ :=
  D.prefactor*(D.α+D.β-D.α*D.β*((N:ℚ)/D.n))+D.α*D.β

def secondCoefficient (D : Data) (N : ℕ) : ℚ :=
  D.prefactor*D.α*D.β*((N:ℚ)/D.n)

theorem coefficient_bounds (D : Data) (np : 0 < D.n) (positive : 0 < D.density)
    (aa : 0 ≤ D.α ∧ D.α ≤ 1) (bb : 0 ≤ D.β ∧ D.β ≤ 1)
    (N : ℕ) (small : N ≤ D.n) :
    (0 ≤ firstCoefficient D N ∧ firstCoefficient D N ≤ 3) ∧
    (0 ≤ secondCoefficient D N ∧ secondCoefficient D N ≤ 1) := by
  have nr : (0:ℚ) < D.n := Nat.cast_pos.mpr np
  have fb := prefactor_and_mass D positive (density_bounds D).2
  have f0 : 0 ≤ D.prefactor := by linarith [fb.1]
  have frac0 : 0 ≤ (N:ℚ)/D.n := by positivity
  have frac1 : (N:ℚ)/D.n ≤ 1 := (div_le_one nr).mpr (Nat.cast_le.mpr small)
  have ab0 := mul_nonneg aa.1 bb.1
  have ab1 := mul_le_mul aa.2 bb.2 bb.1 (by norm_num : (0:ℚ) ≤ 1)
  have bf := mul_le_mul bb.2 frac1 frac0 (by norm_num : (0:ℚ) ≤ 1)
  have abf := mul_le_mul_of_nonneg_left bf aa.1
  have total := mul_le_mul_of_nonneg_left (add_le_add aa.2 bb.2) f0
  have old : 0 ≤ D.α+D.β-D.α*D.β*((N:ℚ)/D.n) := by nlinarith
  have loss : 0 ≤ D.prefactor*(D.α*D.β*((N:ℚ)/D.n)) := by positivity
  have first0 : 0 ≤ firstCoefficient D N := by unfold firstCoefficient; positivity
  have factor1 : D.prefactor*(D.α*D.β) ≤ 1 := by
    simpa only [mul_one] using mul_le_mul fb.2.1 ab1 ab0 (by norm_num : (0:ℚ) ≤ 1)
  have all1 := mul_le_mul factor1 frac1 frac0 (by norm_num : (0:ℚ) ≤ 1)
  refine ⟨⟨first0, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold firstCoefficient
    nlinarith [fb.2.1]
  · unfold secondCoefficient
    exact mul_nonneg (mul_nonneg (mul_nonneg f0 aa.1) bb.1) frac0
  · unfold secondCoefficient
    nlinarith

def combinedWrapped (D : Data) (N : ℕ) (pos : ℕ → ℤ) (s : ℤ) : ℚ :=
  firstCoefficient D N * singleWrapped N D.H pos s +
    secondCoefficient D N * doubleWrapped N D.H pos s

theorem single_wrapped_nonnegative (N : ℕ) (H : ℚ) (pos : ℕ → ℤ) (s : ℤ) :
    0 ≤ singleWrapped N H pos s := by
  unfold singleWrapped wrappedMass bandWeight width
  positivity

theorem double_wrapped_nonnegative (N : ℕ) (H : ℚ) (pos : ℕ → ℤ) (s : ℤ) :
    0 ≤ doubleWrapped N H pos s := by
  unfold doubleWrapped wrappedMass bandWeight width
  positivity

theorem combined_wrapped_sum (D : Data) (np : 0 < D.n) (positive : 0 < D.density)
    (hh : 2 < D.H) (aa : 0 ≤ D.α ∧ D.α ≤ 1) (bb : 0 ≤ D.β ∧ D.β ≤ 1)
    (e : Key) (k : ℕ) :
    (∑ s ∈ Finset.range (2*D.n-1), combinedWrapped D
      (HostAxisMass.fiber D.n D.host e k).length (interceptPosition D.n D.host e k)
      (sliceLabel D.n e k s)) ≤
      5*((HostAxisMass.fiber D.n D.host e k).length:ℚ)^2/D.H := by
  let N := (HostAxisMass.fiber D.n D.host e k).length
  let pos := interceptPosition D.n D.host e k
  have coeff := coefficient_bounds D np positive aa bb N (intercept_length_le D.n D.host e k)
  rw [sum_sliceLabels]
  unfold combinedWrapped
  rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.mul_sum]
  have a := single_wrapped_sum N hh pos (sliceLabels D.n e k) (sliceLabels_cover D.n D.host e k)
  have b := double_wrapped_sum N hh pos (sliceLabels D.n e k) (sliceLabels_cover D.n D.host e k)
  have a0 := Finset.sum_nonneg (fun s (_ : s ∈ sliceLabels D.n e k) => single_wrapped_nonnegative N D.H pos s)
  have b0 := Finset.sum_nonneg (fun s (_ : s ∈ sliceLabels D.n e k) => double_wrapped_nonnegative N D.H pos s)
  have left := mul_le_mul coeff.1.2 a a0 (by norm_num : (0:ℚ) ≤ 3)
  have right := mul_le_mul coeff.2.2 b b0 (by norm_num : (0:ℚ) ≤ 1)
  exact (add_le_add left right).trans_eq (by dsimp [N]; ring)

theorem intercept_square_sum (D : Data) (e : Key) :
    (∑ k ∈ Finset.range (2*D.n), ((HostAxisMass.fiber D.n D.host e k).length:ℚ)^2) ≤
      (D.n:ℚ)^3 := by
  have linebound (k : ℕ) : ((HostAxisMass.fiber D.n D.host e k).length:ℚ)^2 ≤
      (D.n:ℚ)*((HostAxisMass.fiber D.n D.host e k).length:ℚ) := by
    have small : ((HostAxisMass.fiber D.n D.host e k).length:ℚ) ≤ D.n :=
      Nat.cast_le.mpr (intercept_length_le D.n D.host e k)
    have product := mul_le_mul_of_nonneg_right small
      (Nat.cast_nonneg ((HostAxisMass.fiber D.n D.host e k).length) : (0:ℚ) ≤ _)
    nlinarith only [product]
  have bound := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (2*D.n)) => linebound k)
  rw [←Finset.mul_sum, ←Nat.cast_sum, fiber_lengths] at bound
  have length := List.length_filter_le (fun p => decide (p ∈ D.host)) (squarePoints D.n)
  rw [show squarePoints D.n = rectanglePoints D.n D.n from rfl, length_rectanglePoints] at length
  have board : ((allowed D.n D.host).length:ℚ) ≤ (D.n:ℚ)^2 := by
    exact_mod_cast (show (allowed D.n D.host).length ≤ D.n^2 by simpa [pow_two] using length)
  exact bound.trans ((mul_le_mul_of_nonneg_left board (Nat.cast_nonneg _)).trans_eq (by ring))

theorem total_wrapped_bound (D : Data) (np : 0 < D.n) (positive : 0 < D.density)
    (hh : 2 < D.H) (aa : 0 ≤ D.α ∧ D.α ≤ 1) (bb : 0 ≤ D.β ∧ D.β ≤ 1)
    (e : Key) :
    (∑ s ∈ Finset.range (2*D.n-1), ∑ k ∈ Finset.range (2*D.n), combinedWrapped D
      (HostAxisMass.fiber D.n D.host e k).length (interceptPosition D.n D.host e k)
      (sliceLabel D.n e k s)) / (D.n:ℚ)^3 ≤ 5/D.H := by
  rw [Finset.sum_comm]
  have bound := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (2*D.n)) =>
    combined_wrapped_sum D np positive hh aa bb e k)
  have eq : (∑ k ∈ Finset.range (2*D.n),
      5*((HostAxisMass.fiber D.n D.host e k).length:ℚ)^2/D.H) =
      (5/D.H)*(∑ k ∈ Finset.range (2*D.n), ((HostAxisMass.fiber D.n D.host e k).length:ℚ)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [eq] at bound
  have sumcap := mul_le_mul_of_nonneg_left (intercept_square_sum D e)
    (by positivity : (0:ℚ) ≤ 5/D.H)
  have nr : (0:ℚ) < D.n := Nat.cast_pos.mpr np
  exact (div_le_iff₀ (pow_pos nr 3)).mpr (bound.trans sumcap)

end
end NoFourCircle.HostThird
