import NoFourOnACircleV3_3_HostThirdSlice

/-! # Literal unwrapped pieces of the two rank kernels -/
namespace NoFourCircle.HostThird
open CyclicProjection RootTestVariance MaskProjection FractionalClipping
noncomputable section
open scoped BigOperators

def plainKernel {Ω : Type} (N : ℕ) (xs : Finset Ω) (w : Ω → ℚ)
    (shift : Ω → ℤ) (z : ℤ) : ℚ :=
  (N:ℚ) * ∑ o ∈ xs, w o * if z=shift o then 1 else 0

private theorem band_atom (l : ℕ) (z : ℤ) :
    bandSum (fun x => if x=z then (1:ℤ) else 0) l = if z.natAbs ≤ l then 1 else 0 := by
  induction l with
  | zero => simp only [bandSum]; split <;> split <;> omega
  | succ l ih =>
    rw [bandSum, ih]
    split <;> split <;> split <;> split <;> omega

theorem single_atom_sum (l : ℕ) (z : ℤ) :
    (∑ i ∈ Finset.range (2*l+1), if z=bandShift l i then (1:ℚ) else 0) =
      if z.natAbs ≤ l then 1 else 0 := by
  have h := displacement_sum l (fun x => if x=z then (1:ℤ) else 0)
  rw [band_atom] at h
  have q := congrArg (fun x : ℤ => (x:ℚ)) h
  push_cast at q
  simpa only [eq_comm] using q

theorem single_plain_kernel (N l : ℕ) (z : ℤ) :
    plainKernel N (Finset.range (2*l+1)) (bandWeight l) (bandShift l) z =
      (N:ℚ)/width l * (if z.natAbs ≤ l then 1 else 0) := by
  unfold plainKernel bandWeight
  rw [←Finset.mul_sum, single_atom_sum]
  ring

theorem double_plain_kernel (N l : ℕ) (z : ℤ) :
    plainKernel N (Finset.range (2*l+1) ×ˢ Finset.range (2*l+1))
      (fun ij => bandWeight l ij.1 * bandWeight l ij.2)
      (fun ij => bandShift l ij.1 + bandShift l ij.2) z =
      (N:ℚ) * ∑ i ∈ Finset.range (2*l+1), bandWeight l i / width l *
        (if (z-bandShift l i).natAbs ≤ l then 1 else 0) := by
  unfold plainKernel
  rw [Finset.sum_product]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have same (j : ℕ) : (z=bandShift l i+bandShift l j) ↔ (z-bandShift l i=bandShift l j) := by omega
  simp_rw [same]
  simp only [bandWeight, ←Finset.mul_sum]
  rw [single_atom_sum]
  ring

theorem slice_plain_count {Ω : Type} (N : ℕ) (xs : Finset Ω)
    (w : Ω → ℚ) (shift : Ω → ℤ) (pos : ℕ → ℤ) (s : ℤ) :
    rankSlice N pos s (plainKernel N xs w shift) = plainMass N xs w shift pos s := by
  unfold plainMass plainPairs
  have count {A : Type} (ys : Finset A) (p : A → Prop) [DecidablePred p] :
      ((ys.filter p).card:ℚ) = ∑ y ∈ ys, if p y then 1 else 0 := by simp
  simp_rw [count, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold rankSlice plainKernel
  apply Finset.sum_congr rfl
  intro ij _
  by_cases axis : pos ij.1 + pos ij.2 = s <;> simp [axis, Finset.mul_sum]

theorem offsets_unwrapped (F : MaskProjection.Fiber) (x : ℤ) (l : ℕ) :
    sumF F.offsets (fun z => if (z-x).natAbs ≤ l then (1:ℚ) else 0) =
      (shiftedHits F x l : ℚ) := by
  have test (z : ℤ) : ((z-x).natAbs ≤ l) ↔ interval (x-(l:ℤ)) (2*l+1) z = true := by
    simp only [interval, decide_eq_true_eq]
    omega
  simp_rw [test]
  unfold shiftedHits
  generalize F.offsets = ys
  induction ys with
  | nil => simp [sumF]
  | cons z ys ih =>
    cases h : interval (x-(l:ℤ)) (2*l+1) z <;> simp [sumF, h] at * <;> linarith

theorem single_plain_mass (N : ℕ) (H : ℚ) (pos : ℕ → ℤ)
    (order : ∀ i j, i<N → j<N → i<j → pos i<pos j) (s : ℤ) :
    plainMass N (Finset.range (2*halfBand N H+1))
      (bandWeight (halfBand N H)) (bandShift (halfBand N H)) pos s =
      singleUnwrapped (rankedFiber N pos order s) H := by
  rw [←slice_plain_count]
  have kernel : plainKernel N (Finset.range (2*halfBand N H+1))
      (bandWeight (halfBand N H)) (bandShift (halfBand N H)) =
      (fun z => (N:ℚ)/width (halfBand N H) * (if z.natAbs ≤ halfBand N H then 1 else 0)) :=
    funext (single_plain_kernel N (halfBand N H))
  rw [kernel]
  rw [rank_slice_offsets N pos order s]
  have scale (c : ℚ) (f : ℤ → ℚ) : sumF (rankedFiber N pos order s).offsets (fun z => c*f z) =
      c*sumF (rankedFiber N pos order s).offsets f := List.sum_map_mul_left _ _ _
  rw [scale]
  have count := offsets_unwrapped (rankedFiber N pos order s) 0 (halfBand N H)
  simp only [sub_zero] at count
  rw [count]
  simp only [singleUnwrapped, unwrappedMixture, total, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, one_mul, add_zero]
  dsimp only [rankedFiber]
  ring

private theorem sum_interchange {A B : Type} (ys : List A) (xs : Finset B) (f : A → B → ℚ) :
    sumF ys (fun y => ∑ x ∈ xs, f y x) = ∑ x ∈ xs, sumF ys (fun y => f y x) := by
  induction ys with
  | nil => simp [sumF]
  | cons y ys ih =>
    simp only [sumF, List.map_cons, List.sum_cons] at *
    rw [ih, Finset.sum_add_distrib]

theorem double_plain_mass (N : ℕ) (H : ℚ) (pos : ℕ → ℤ)
    (order : ∀ i j, i<N → j<N → i<j → pos i<pos j) (s : ℤ) :
    let l := halfBand N H
    plainMass N (Finset.range (2*l+1) ×ˢ Finset.range (2*l+1))
      (fun ij => bandWeight l ij.1 * bandWeight l ij.2)
      (fun ij => bandShift l ij.1 + bandShift l ij.2) pos s =
      doubleUnwrapped (rankedFiber N pos order s) H := by
  dsimp only
  rw [←slice_plain_count]
  have kernel : plainKernel N (Finset.range (2*halfBand N H+1) ×ˢ Finset.range (2*halfBand N H+1))
      (fun ij => bandWeight (halfBand N H) ij.1 * bandWeight (halfBand N H) ij.2)
      (fun ij => bandShift (halfBand N H) ij.1 + bandShift (halfBand N H) ij.2) =
      (fun z => (N:ℚ) * ∑ i ∈ Finset.range (2*halfBand N H+1),
        bandWeight (halfBand N H) i / width (halfBand N H) *
          (if (z-bandShift (halfBand N H) i).natAbs ≤ halfBand N H then 1 else 0)) :=
    funext (double_plain_kernel N (halfBand N H))
  rw [kernel, rank_slice_offsets N pos order s]
  have scale (c : ℚ) (f : ℤ → ℚ) : sumF (rankedFiber N pos order s).offsets (fun z => c*f z) =
      c*sumF (rankedFiber N pos order s).offsets f := List.sum_map_mul_left _ _ _
  rw [scale, sum_interchange]
  simp_rw [scale, offsets_unwrapped]
  unfold doubleUnwrapped unwrappedMixture
  congr 1
  change (∑ i ∈ Finset.range (2*halfBand N H+1), _) =
    total (displacements (halfBand N H)) (fun o =>
      (1/width (halfBand N H)) * (shiftedHits (rankedFiber N pos order s) o (halfBand N H):ℚ) /
        width (halfBand N H))
  unfold total displacements
  rw [List.map_map]
  rw [←List.sum_toFinset _ (List.nodup_range (n:=2*halfBand N H+1)), List.toFinset_range]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [Function.comp_def, bandWeight, bandShift]
  ring

end
end NoFourCircle.HostThird
