import NoFourOnACircleV3_3_HostThirdDisplacements

/-! # Exact geometric decomposition into unwrapped and wrapped mass -/
namespace NoFourCircle.HostThird
open CyclicProjection RootTestVariance
noncomputable section
open scoped BigOperators

/-- A physical reflection slice of any rank displacement kernel. -/
def rankSlice (N : ℕ) (pos : ℕ → ℤ) (s : ℤ) (f : ℤ → ℚ) : ℚ :=
  ∑ ij ∈ Finset.range N ×ˢ Finset.range N,
    if pos ij.1 + pos ij.2 = s then f ((ij.1:ℤ)-ij.2) else 0

def plainPairs (N : ℕ) (pos : ℕ → ℤ) (s z : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter (fun ij =>
    pos ij.1 + pos ij.2 = s ∧ (ij.1:ℤ)-ij.2=z)

def plainMass {Ω : Type} (N : ℕ) (xs : Finset Ω) (w : Ω → ℚ)
    (shift : Ω → ℤ) (pos : ℕ → ℤ) (s : ℤ) : ℚ :=
  (N:ℚ) * ∑ o ∈ xs, w o * ((plainPairs N pos s (shift o)).card:ℚ)

private theorem count_indicator {A : Type} (xs : Finset A) (p : A → Prop) [DecidablePred p] :
    ((xs.filter p).card:ℚ) = ∑ x ∈ xs, if p x then 1 else 0 := by
  simp

/-- At a displacement of absolute value below N, the two representatives
are distinct and exhaust every modular rank difference. -/
theorem modular_pair_decomposition (N : ℕ) (np : 0 < N) (pos : ℕ → ℤ) (s z : ℤ)
    (small : z.natAbs < N) :
    ((Finset.range N ×ˢ Finset.range N).filter (fun ij =>
      pos ij.1 + pos ij.2 = s ∧ (N:ℤ) ∣ (ij.1:ℤ)-ij.2-z)).card =
      (plainPairs N pos s z).card +
        ((wrappedPairs N z).filter (fun ij => pos ij.1 + pos ij.2 = s)).card := by
  let A := plainPairs N pos s z
  let B := (wrappedPairs N z).filter (fun ij => pos ij.1 + pos ij.2 = s)
  have distinct : z ≠ wrapShift N z := by unfold wrapShift; split <;> omega
  have disjoint : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro ij ha hb
    have plain := (Finset.mem_filter.mp ha).2.2
    have wrap := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    exact distinct (plain.symm.trans wrap)
  have eq : (Finset.range N ×ˢ Finset.range N).filter (fun ij =>
      pos ij.1 + pos ij.2 = s ∧ (N:ℤ) ∣ (ij.1:ℤ)-ij.2-z) = A ∪ B := by
    ext ij
    simp only [A, B, plainPairs, wrappedPairs, Finset.mem_filter, Finset.mem_union]
    by_cases board : ij ∈ Finset.range N ×ˢ Finset.range N
    · obtain ⟨hi,hj⟩ := Finset.mem_product.mp board
      have mod := cyclic_differences np
        (i:=ij.1) (j:=ij.2) (by have := Finset.mem_range.mp hi; omega)
        (by have := Finset.mem_range.mp hj; omega) (by omega : -(N:ℤ)<z ∧ z<N)
      rw [mod]
      tauto
    · tauto
  rw [eq, Finset.card_union_of_disjoint disjoint]

theorem slice_displacement_count {Ω : Type} (N : ℕ) (xs : Finset Ω)
    (w : Ω → ℚ) (shift : Ω → ℤ) (pos : ℕ → ℤ) (s : ℤ) :
    rankSlice N pos s (displacementKernel N xs w shift) =
      (N:ℚ) * ∑ o ∈ xs, w o *
        (((Finset.range N ×ˢ Finset.range N).filter (fun ij =>
          pos ij.1 + pos ij.2 = s ∧ (N:ℤ) ∣ (ij.1:ℤ)-ij.2-shift o)).card:ℚ) := by
  simp_rw [count_indicator]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold rankSlice displacementKernel
  apply Finset.sum_congr rfl
  intro ij _
  by_cases axis : pos ij.1 + pos ij.2 = s
  · simp [axis, Finset.mul_sum]
  · simp [axis]

theorem slice_decomposition {Ω : Type} (N : ℕ) (np : 0 < N) (xs : Finset Ω)
    (w : Ω → ℚ) (shift : Ω → ℤ) (pos : ℕ → ℤ) (s : ℤ)
    (small : ∀ o ∈ xs, (shift o).natAbs < N) :
    rankSlice N pos s (displacementKernel N xs w shift) =
      plainMass N xs w shift pos s + wrappedMass N xs w shift pos s := by
  rw [slice_displacement_count]
  unfold plainMass wrappedMass
  rw [←mul_add, ←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro o ho
  rw [modular_pair_decomposition N np pos s (shift o) (small o ho)]
  push_cast
  ring

/-- This is exactly the original lattice-coordinate double sum after
reindexing the permitted sites by their new ranks. -/
theorem rank_slice_offsets (N : ℕ) (pos : ℕ → ℤ)
    (order : ∀ i j, i < N → j < N → i < j → pos i < pos j)
    (s : ℤ) (f : ℤ → ℚ) :
    rankSlice N pos s f = sumF (MaskProjection.rankedFiber N pos order s).offsets f := by
  rw [rankSlice, Finset.sum_product]
  have reindex : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      if pos i + pos j = s then f ((i:ℤ)-j) else 0) =
      sumF (List.range N) (fun i => sumF (List.range N) (fun j =>
        if pos i + pos j = s then f ((i:ℤ)-j) else 0)) := by
    simp only [sumF, ←List.sum_toFinset _ (List.nodup_range (n:=N)), List.toFinset_range]
  rw [reindex]
  exact HostProjection.geometric_slice_offsets N pos order s f

end
end NoFourCircle.HostThird
