import NoFourOnACircleV3_3_HostThirdWrap
import NoFourOnACircleV3_2_ProjectionKernel

/-! # Literal displacement laws of the two cyclic rank kernels -/
namespace NoFourCircle.HostThird
open CyclicProjection SpecialProjection RootTestVariance
noncomputable section
open scoped BigOperators

def bandList : ℕ → List ℤ
  | 0 => [0]
  | l+1 => bandList l ++ [-((l:ℤ)+1), (l:ℤ)+1]

theorem mem_bandList (l : ℕ) (z : ℤ) : z ∈ bandList l ↔ z.natAbs ≤ l := by
  induction l with
  | zero => simp [bandList]
  | succ l ih =>
    simp only [bandList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    omega

theorem bandList_nodup (l : ℕ) : (bandList l).Nodup := by
  induction l with
  | zero => simp [bandList]
  | succ l ih =>
    rw [bandList, List.nodup_append]
    refine ⟨ih, by simp; omega, ?_⟩
    intro x hx y hy eq
    have bound := (mem_bandList l x).mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    omega

theorem mem_displacements (l : ℕ) (z : ℤ) : z ∈ displacements l ↔ z.natAbs ≤ l := by
  simp only [displacements, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h
    refine ⟨(z+(l:ℤ)).toNat, ?_, ?_⟩ <;> omega

theorem displacements_perm (l : ℕ) : (displacements l).Perm (bandList l) := by
  apply (List.perm_ext_iff_of_nodup ?_ (bandList_nodup l)).mpr
  · intro z
    rw [mem_displacements, mem_bandList]
  · change ((List.range (2*l+1)).map (fun (i : ℕ) => (i:ℤ)-l)).Nodup
    apply List.Nodup.map
    · intro i j eq
      change (i:ℤ)-l=(j:ℤ)-l at eq
      omega
    · exact List.nodup_range

theorem bandList_sum (l : ℕ) (f : ℤ → ℤ) : ((bandList l).map f).sum = bandSum f l := by
  induction l with
  | zero => simp [bandList, bandSum]
  | succ l ih => simp [bandList, bandSum, ih]; ring

theorem displacement_sum (l : ℕ) (f : ℤ → ℤ) :
    (∑ i ∈ Finset.range (2*l+1), f (bandShift l i)) = bandSum f l := by
  rw [show (∑ i ∈ Finset.range (2*l+1), f (bandShift l i)) =
      ((displacements l).map f).sum by
    simp only [displacements, List.map_map, Function.comp_def]
    simpa only [List.toFinset_range] using
      (List.sum_toFinset (fun i : ℕ => f (bandShift l i)) (List.nodup_range (n:=2*l+1))).symm]
  exact ((displacements_perm l).map f).sum_eq.trans (bandList_sum l f)

def displacementKernel {Ω : Type} (N : ℕ) (xs : Finset Ω) (w : Ω → ℚ)
    (shift : Ω → ℤ) (z : ℤ) : ℚ :=
  (N:ℚ) * ∑ o ∈ xs, w o * if (N:ℤ) ∣ z-shift o then 1 else 0

theorem single_displacement_kernel (N l : ℕ) (z : ℤ) :
    Kline N l z = displacementKernel N (Finset.range (2*l+1)) (bandWeight l) (bandShift l) z := by
  unfold Kline atomNumerator
  rw [←displacement_sum]
  unfold displacementKernel bandWeight residueIndicator
  push_cast
  simp only [←Finset.mul_sum]
  ring

theorem double_displacement_kernel (N l : ℕ) (np : 0 < N) (i j : ℤ) :
    J N l i j = displacementKernel N (Finset.range (2*l+1) ×ˢ Finset.range (2*l+1))
      (fun ij => bandWeight l ij.1 * bandWeight l ij.2)
      (fun ij => bandShift l ij.1 + bandShift l ij.2) (i-j) := by
  rw [SpecialProjection.convolution N l np]
  have conv := cyclic_convolution np l (i-j)
  have eq : (∑ u ∈ Finset.range N, atomNumerator N l u * atomNumerator N l ((i-j)-u)) =
      bandSum (fun x => bandSum (fun y => residueIndicator N (i-j) (x+y)) l) l := by
    change ((List.range N).map (fun u : ℕ =>
      atomNumerator N l u * atomNumerator N l ((i-j)-u))).sum = _ at conv
    rw [←List.sum_toFinset _ (List.nodup_range (n:=N))] at conv
    simpa only [List.toFinset_range] using conv
  rw [eq, ←displacement_sum]
  simp_rw [←displacement_sum]
  unfold displacementKernel bandWeight residueIndicator
  rw [Finset.sum_product]
  push_cast
  simp only [←Finset.mul_sum]
  ring

end
end NoFourCircle.HostThird
