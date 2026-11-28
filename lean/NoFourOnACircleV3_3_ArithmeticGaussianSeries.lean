import NoFourOnACircleV3_3_ArithmeticMainCount

/-! # Summability of Gaussian norm powers -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

/-- The Gaussian norm zeta series is summable above exponent one, in the
finite-sum form used to remove the common Gaussian factor. -/
theorem gaussian_norm_negative_power_sum (s : ℝ) (sp : 1<s) :
    ∃ C : ℝ,0<C ∧ ∀ G : Finset GaussianInt,(∀ z∈G,z≠0) →
      (∑ z∈G,(gaussianNorm z:ℝ)^(-s))≤C := by
  let η := (s-1)/2
  have hp : 0<η := by dsimp only [η];linarith
  obtain ⟨K,kp,count⟩ := gaussian_norm_card_subpower η hp
  let f := fun n : ℕ => (n:ℝ)^(η-s)
  have fn (n) : 0≤f n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have summable : Summable f := Real.summable_nat_rpow.mpr (by dsimp only [η];linarith)
  let C := K*(∑' n,f n)+1
  refine ⟨C,by dsimp only [C];have h : 0≤(∑' n,f n) := tsum_nonneg fn;nlinarith only [h,kp],fun G nz => ?_⟩
  classical
  let J := G.image gaussianNorm
  have np (n) (hn : n∈J) : 0<n := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hn
    exact Nat.pos_of_ne_zero ((gaussianNorm_eq_zero z).not.mpr (nz z hz))
  have each (n) (hn : n∈J) : (∑ z∈G.filter (fun z => gaussianNorm z=n),(gaussianNorm z:ℝ)^(-s))≤K*f n := by
    have cb := count n (np n hn).ne' (G.filter (fun z => gaussianNorm z=n))
      (fun z hz => (Finset.mem_filter.mp hz).2)
    have nr : (0:ℝ)<n := by exact_mod_cast np n hn
    calc
      _ = ((G.filter (fun z => gaussianNorm z=n)).card:ℝ)*(n:ℝ)^(-s) := by
        calc
          _ = ∑ _z∈G.filter (fun z => gaussianNorm z=n),(n:ℝ)^(-s) :=
            Finset.sum_congr rfl (fun z hz => by rw [(Finset.mem_filter.mp hz).2])
          _ = _ := by simp
      _ ≤ (K*(n:ℝ)^η)*(n:ℝ)^(-s) := mul_le_mul_of_nonneg_right cb (by positivity)
      _ = K*f n := by rw [mul_assoc,←Real.rpow_add nr];rfl
  have regroup : (∑ n∈J,∑ z∈G.filter (fun z => gaussianNorm z=n),(gaussianNorm z:ℝ)^(-s))=
      ∑ z∈G,(gaussianNorm z:ℝ)^(-s) :=
    Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem gaussianNorm hz) _
  calc
    _ = _ := regroup.symm
    _ ≤ ∑ n∈J,K*f n := Finset.sum_le_sum each
    _ = K*(∑ n∈J,f n) := by rw [Finset.mul_sum]
    _ ≤ K*(∑' n,f n) := mul_le_mul_of_nonneg_left (summable.sum_le_tsum J (fun n _ => fn n)) kp.le
    _ ≤ C := by dsimp only [C];linarith

end
end NoFourCircle.Arithmetic
