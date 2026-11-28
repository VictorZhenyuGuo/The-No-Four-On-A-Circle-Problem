import NoFourOnACircleV3_3_HostSource
import NoFourOnACircleV3_2_SpecialRanks

/-! # Cyclic rank kernels on arbitrary perforated host lines

The kernel is rebuilt after removing unavailable sites.  These lemmas do not
identify rank differences with lattice-coordinate differences.  Row sums,
column sums, symmetry and the uniform kernel cap are proved directly for the
new enumeration.
-/
namespace NoFourCircle.HostKernel
open RootTestVariance RootTestGeometry CyclicProjection
noncomputable section

section Lists
variable {α : Type} [DecidableEq α]

def rankKernel (L : List α) (H : ℚ) (p q : α) : ℚ :=
  if p ∈ L ∧ q ∈ L then
    Kline L.length (halfBand L.length H) ((L.idxOf p : ℤ) - (L.idxOf q : ℤ))
  else 0

theorem list_ranks (L : List α) (nd : L.Nodup) :
    L.map L.idxOf = List.range L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨off, rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.length_cons, List.range_succ_eq_map,
      List.idxOf_cons_self, ←ih rest, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q hq
    have ne : a ≠ q := by intro eq; exact off (eq ▸ hq)
    simp [ne]

theorem kernel_bounds (L : List α) {H : ℚ} (hh : 2 < H) (p q : α) :
    0 ≤ rankKernel L H p q ∧ rankKernel L H p q ≤ H := by
  unfold rankKernel
  split
  · rename_i h
    exact kernel_range (List.length_pos_of_mem h.1) hh
      (List.idxOf_lt_length_of_mem h.1) (List.idxOf_lt_length_of_mem h.2)
  · constructor <;> linarith only [hh]

theorem kernel_symmetric (L : List α) {H : ℚ} (hh : 2 < H) (p q : α) :
    rankKernel L H p q = rankKernel L H q p := by
  by_cases on : p ∈ L ∧ q ∈ L
  · rw [rankKernel, rankKernel, if_pos on, if_pos on.symm]
    have npos := List.length_pos_of_mem on.1
    have i := List.idxOf_lt_length_of_mem on.1
    have j := List.idxOf_lt_length_of_mem on.2
    unfold Kline atomNumerator residueIndicator
    rw [manuscript_kernel_indicator _ npos H hh i j,
      manuscript_kernel_indicator _ npos H hh j i]
    rw [show ((L.idxOf p : ℤ) - L.idxOf q).natAbs =
      ((L.idxOf q : ℤ) - L.idxOf p).natAbs by omega]
  · have rev : ¬(q ∈ L ∧ p ∈ L) := fun h => on h.symm
    simp only [rankKernel, if_neg on, if_neg rev]

theorem kernel_row (L : List α) (nd : L.Nodup) (H : ℚ) {p : α} (hp : p ∈ L) :
    sumF L (rankKernel L H p) = (L.length : ℚ) := by
  have pointwise (q : α) (hq : q ∈ L) : rankKernel L H p q =
      Kline L.length (halfBand L.length H) ((L.idxOf p : ℤ) - (L.idxOf q : ℤ)) := by
    simp [rankKernel, hp, hq]
  calc
    sumF L (rankKernel L H p) = sumF L (fun q =>
        Kline L.length (halfBand L.length H) ((L.idxOf p : ℤ) - (L.idxOf q : ℤ))) :=
      congrArg List.sum (List.map_congr_left pointwise)
    _ = sumF (L.map L.idxOf) (fun i =>
        Kline L.length (halfBand L.length H) ((L.idxOf p : ℤ) - (i : ℤ))) := by
      simp only [sumF, List.map_map, Function.comp_def]
    _ = sumF (List.range L.length) (fun i =>
        Kline L.length (halfBand L.length H) ((L.idxOf p : ℤ) - (i : ℤ))) := by
      rw [list_ranks L nd]
    _ = _ := kernel_row_sum (List.length_pos_of_mem hp) _ _

theorem kernel_column (L : List α) (nd : L.Nodup) {H : ℚ} (hh : 2 < H)
    {q : α} (hq : q ∈ L) :
    sumF L (fun p => rankKernel L H p q) = (L.length : ℚ) := by
  simp_rw [kernel_symmetric L hh _ q]
  exact kernel_row L nd H hq
end Lists

/-- Retain the original geometric order but rerank the surviving sites. -/
def line (n : ℕ) (host : Finset GridPoint) (d p : GridPoint) : List GridPoint :=
  (lineSites n d p).filter (fun q => decide (q ∈ host))

@[simp] theorem mem_line (n : ℕ) (host : Finset GridPoint) (d p q : GridPoint) :
    q ∈ line n host d p ↔ q ∈ squarePoints n ∧ parallel d p q ∧ q ∈ host := by
  simp only [line, lineSites, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, c⟩

theorem line_nodup (n : ℕ) (host : Finset GridPoint) (d p : GridPoint) :
    (line n host d p).Nodup :=
  ((gridRows_nodup n 0 n).sublist List.filter_sublist).sublist List.filter_sublist

theorem line_length_le (n : ℕ) (host : Finset GridPoint) (d p : GridPoint) :
    (line n host d p).length ≤ (lineSites n d p).length := List.length_filter_le _ _

theorem same_line {n : ℕ} {host : Finset GridPoint} {d p q : GridPoint}
    (hq : q ∈ line n host d p) : line n host d q = line n host d p := by
  have along := ((mem_line n host d p q).mp hq).2.1
  unfold line lineSites
  congr 1
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold parallel at *
  constructor <;> intro h <;> linarith only [along, h]

def kernel (n : ℕ) (host : Finset GridPoint) (H : ℚ) (d p q : GridPoint) : ℚ :=
  rankKernel (line n host d p) H p q

theorem host_kernel_bounds (n : ℕ) (host : Finset GridPoint) {H : ℚ} (hh : 2 < H)
    (d p q : GridPoint) : 0 ≤ kernel n host H d p q ∧ kernel n host H d p q ≤ H :=
  kernel_bounds _ hh p q

theorem host_kernel_row (n : ℕ) (host : Finset GridPoint) (H : ℚ) (d p : GridPoint)
    (board : p ∈ squarePoints n) (allowed : p ∈ host) :
    sumF (line n host d p) (kernel n host H d p) = ((line n host d p).length : ℚ) := by
  apply kernel_row _ (line_nodup n host d p) H
  exact (mem_line n host d p p).mpr ⟨board, by simp [parallel], allowed⟩

/-- Changing the chosen root on a host line does not change its enumeration.
Consequently the physical, reranked kernel is symmetric on that line. -/
theorem host_kernel_symmetric {n : ℕ} {host : Finset GridPoint} {H : ℚ} (hh : 2 < H)
    {d base p q : GridPoint} (hp : p ∈ line n host d base) (hq : q ∈ line n host d base) :
    kernel n host H d p q = kernel n host H d q p := by
  unfold kernel
  rw [same_line hp, same_line hq]
  exact kernel_symmetric _ hh p q

end
end NoFourCircle.HostKernel
