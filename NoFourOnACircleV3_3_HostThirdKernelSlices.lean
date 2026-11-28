import NoFourOnACircleV3_3_HostThirdPlain

/-! # Exact no-wrap plus wrap identities for the actual rank kernels -/
namespace NoFourCircle.HostThird
open CyclicProjection SpecialProjection MaskProjection
noncomputable section
open scoped BigOperators

theorem single_kernel_slice (N : ℕ) (np : 0 < N) {H : ℚ} (hh : 2 < H)
    (pos : ℕ → ℤ) (order : ∀ i j, i<N → j<N → i<j → pos i<pos j) (s : ℤ) :
    rankSlice N pos s (Kline N (halfBand N H)) =
      singleUnwrapped (rankedFiber N pos order s) H + singleWrapped N H pos s := by
  have kernel : Kline N (halfBand N H) =
      displacementKernel N (Finset.range (2*halfBand N H+1))
        (bandWeight (halfBand N H)) (bandShift (halfBand N H)) :=
    funext (single_displacement_kernel N (halfBand N H))
  rw [kernel, slice_decomposition N np]
  · rw [single_plain_mass N H pos order s]
    rfl
  · intro i hi
    have bound := band_shift_bound (halfBand N H) hi
    have strict := halfBand_separated N np H hh
    omega

theorem convolution_difference (N l : ℕ) (np : 0 < N) (i j : ℤ) :
    J N l i j = J N l (i-j) 0 := by
  rw [double_displacement_kernel N l np, double_displacement_kernel N l np, sub_zero]

theorem double_kernel_slice (N : ℕ) (np : 0 < N) {H : ℚ} (hh : 2 < H)
    (pos : ℕ → ℤ) (order : ∀ i j, i<N → j<N → i<j → pos i<pos j) (s : ℤ) :
    rankSlice N pos s (fun z => J N (halfBand N H) z 0) =
      doubleUnwrapped (rankedFiber N pos order s) H + doubleWrapped N H pos s := by
  have kernel : (fun z => J N (halfBand N H) z 0) =
      displacementKernel N (Finset.range (2*halfBand N H+1) ×ˢ Finset.range (2*halfBand N H+1))
        (fun ij => bandWeight (halfBand N H) ij.1 * bandWeight (halfBand N H) ij.2)
        (fun ij => bandShift (halfBand N H) ij.1 + bandShift (halfBand N H) ij.2) := by
    funext z
    simpa only [sub_zero] using double_displacement_kernel N (halfBand N H) np z 0
  rw [kernel, slice_decomposition N np]
  · rw [double_plain_mass N H pos order s]
    rfl
  · intro ij hij
    have a := band_shift_bound (halfBand N H) (Finset.mem_product.mp hij).1
    have b := band_shift_bound (halfBand N H) (Finset.mem_product.mp hij).2
    have strict := halfBand_separated N np H hh
    omega

end
end NoFourCircle.HostThird
