import NoFourOnACircleV3_3_HostRanks

/-! # Exact geometric slice mass for a perforated line

The previous rank-gap estimate is connected here to the actual double
sum over geometric reflection pairs.  Thus the estimate is for the real
lattice-coordinate equation, not a substituted equation in the ranks.
-/
namespace NoFourCircle.HostProjection
open RootTestVariance CyclicProjection MaskProjection
noncomputable section
open scoped BigOperators

private theorem unique_coordinate {N : ℕ} (pos : ℕ → ℤ)
    (order : ∀ i j, i < N → j < N → i < j → pos i < pos j)
    {i j : ℕ} (hi : i < N) (hj : j < N) (eq : pos i = pos j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := order i j hi hj h; omega
  · exact h
  · have := order j i hj hi h; omega

private theorem row_slice (N : ℕ) (pos : ℕ → ℤ)
    (order : ∀ i j, i < N → j < N → i < j → pos i < pos j)
    (s : ℤ) (i : ℕ) (f : ℕ → ℚ) :
    sumF (List.range N) (fun j => if pos i + pos j = s then f j else 0) =
      (partner N pos s i).elim 0 f := by
  cases result : partner N pos s i with
  | none =>
    have absent := List.find?_eq_none.mp result
    have zeros : ∀ j ∈ List.range N, (if pos i + pos j = s then f j else 0) = 0 := by
      intro j hj
      have hn := absent j hj
      have ne : pos i + pos j ≠ s := by simpa using hn
      simp only [if_neg ne]
    simp only [Option.elim_none, sumF]
    rw [List.map_congr_left zeros]
    simp
  | some j =>
    have jn := List.mem_range.mp (List.mem_of_find?_eq_some result)
    have jeq := of_decide_eq_true (List.find?_some (p := fun j => decide (pos i + pos j = s)) result)
    simp only [Option.elim_some]
    rw [show sumF (List.range N) (fun j => if pos i + pos j = s then f j else 0) =
        ∑ j ∈ Finset.range N, if pos i + pos j = s then f j else 0 by
      simpa only [List.toFinset_range] using (List.sum_toFinset _ (List.nodup_range (n := N))).symm]
    calc
      _ = if pos i + pos j = s then f j else 0 := by
        apply Finset.sum_eq_single j
        · intro k hk kn
          have ne : pos i + pos k ≠ s := by
            intro keq
            apply kn
            exact unique_coordinate pos order (Finset.mem_range.mp hk) jn (by omega)
          simp only [if_neg ne]
        · intro off
          exact (off (Finset.mem_range.mpr jn)).elim
      _ = f j := if_pos jeq

private theorem sum_filterMap {α β : Type} (xs : List α) (g : α → Option β) (f : β → ℚ) :
    sumF xs (fun i => (g i).elim 0 f) = sumF (xs.filterMap g) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : g x <;> simp [sumF, eq] at * <;> exact ih

/-- Every ordered allowed pair appears in this sum, including the diagonal
when the reflection axis passes through a permitted site. -/
def sliceMass (N : ℕ) (pos : ℕ → ℤ) (s : ℤ) (H : ℚ) : ℚ :=
  sumF (List.range N) (fun i => sumF (List.range N) (fun j =>
    if pos i + pos j = s then Kline N (halfBand N H) ((i : ℤ) - j) else 0))

private theorem slice_offsets (N : ℕ) (pos : ℕ → ℤ)
    (order : ∀ i j, i < N → j < N → i < j → pos i < pos j) (s : ℤ) (H : ℚ) :
    sliceMass N pos s H =
      sumF (rankedFiber N pos order s).offsets (Kline N (halfBand N H)) := by
  unfold sliceMass
  simp_rw [row_slice N pos order]
  have pointwise (i : ℕ) :
      (partner N pos s i).elim 0 (fun j => Kline N (halfBand N H) ((i : ℤ) - j)) =
      (offset N pos s i).elim 0 (Kline N (halfBand N H)) := by
    unfold offset
    cases partner N pos s i <;> rfl
  simp_rw [pointwise]
  exact sum_filterMap _ _ _

private theorem sum_hits (xs : List ℤ) (N l : ℕ) (c : ℚ) :
    sumF xs (fun x => if hits N l x then c else 0) =
      c * ((xs.filter (hits N l)).length : ℚ) := by
  induction xs with
  | nil => simp [sumF]
  | cons x xs ih =>
    cases h : hits N l x <;> simp [sumF, h] at * <;> linarith

/-- Exact identification of the geometric double sum with the separated
rank-offset contribution used in the uniform host bound. -/
theorem slice_eq_contribution (N : ℕ) (pos : ℕ → ℤ)
    (order : ∀ i j, i < N → j < N → i < j → pos i < pos j)
    (s : ℤ) {H : ℚ} (hh : 2 < H) :
    sliceMass N pos s H = contribution (rankedFiber N pos order s) H := by
  rw [slice_offsets N pos order s H]
  have pointwise (x : ℤ) (hx : x ∈ (rankedFiber N pos order s).offsets) :
      Kline N (halfBand N H) x =
      if hits N (halfBand N H) x then (N : ℚ) / width (halfBand N H) else 0 := by
    obtain ⟨i, hi, heq⟩ := List.mem_filterMap.mp hx
    have hin := List.mem_range.mp hi
    unfold offset at heq
    cases eq : partner N pos s i with
    | none => simp [eq] at heq
    | some j =>
      have jn := List.mem_range.mp (List.mem_of_find?_eq_some eq)
      have xe : x = (i : ℤ) - j := by simpa [eq] using heq.symm
      rw [xe]
      unfold Kline atomNumerator residueIndicator
      rw [manuscript_kernel_indicator N (by omega) H hh hin jn]
      simp only [hits]
      split <;> simp_all
  rw [show sumF (rankedFiber N pos order s).offsets (Kline N (halfBand N H)) =
      sumF (rankedFiber N pos order s).offsets (fun x =>
        if hits N (halfBand N H) x then (N : ℚ) / width (halfBand N H) else 0) from
      congrArg List.sum (List.map_congr_left pointwise)]
  exact sum_hits _ _ _ _

/-- A uniform bound on the actual geometric reflection mass of an
arbitrary perforated line, with no assumptions on the gaps. -/
theorem slice_bound (N : ℕ) (pos : ℕ → ℤ)
    (order : ∀ i j, i < N → j < N → i < j → pos i < pos j)
    (s : ℤ) {H : ℚ} (hh : 2 < H) : sliceMass N pos s H ≤ (N : ℚ) + 2 * H := by
  rw [slice_eq_contribution N pos order s hh]
  exact MaskProjection.fiber_bound _ H (le_of_lt hh)

open HostKernel HostRanks SpecialRanks JointPattern.Grid

/-- The actual lattice-coordinate sum on one allowed special line. -/
def hostSlice (n : ℕ) (host : Finset GridPoint) (e : Key) (base : GridPoint)
    (s : ℤ) (H : ℚ) : ℚ :=
  let L := line n host (dir e) base
  sumF L (fun p => sumF L (fun q =>
    if major e p + major e q = s then rankKernel L H p q else 0))

/-- Reindexing does not replace the physical reflection equation by an
arithmetic progression in the new ranks. -/
theorem hostSlice_eq (n : ℕ) (host : Finset GridPoint) (e : Key) (base : GridPoint)
    (s : ℤ) (H : ℚ) :
    hostSlice n host e base s H =
      sliceMass (line n host (dir e) base).length (position n host e base) s H := by
  have ranks := list_ranks (line n host (dir e) base) (line_nodup n host (dir e) base)
  unfold sliceMass hostSlice
  simp_rw [←ranks]
  simp only [sumF, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  rw [position_at_site hp, position_at_site hq]
  unfold rankKernel
  simp only [hp, hq, and_self, if_true]

/-- This bound applies directly to all ordered permitted lattice pairs
on the prescribed axis, including an allowed diagonal pair. -/
theorem hostSlice_bound (n : ℕ) (host : Finset GridPoint) (e : Key) (base : GridPoint)
    (board : base ∈ squarePoints n) (s : ℤ) {H : ℚ} (hh : 2 < H) :
    hostSlice n host e base s H ≤ ((line n host (dir e) base).length : ℚ) + 2 * H := by
  rw [hostSlice_eq]
  exact slice_bound _ _ (position_order n host e base board) s hh

/-- Reindex any displacement weight by the exact geometric reflection
partners.  The statement includes fixed pairs. -/
theorem geometric_slice_offsets (N : ℕ) (pos : ℕ → ℤ)
    (order : ∀ i j, i < N → j < N → i < j → pos i < pos j)
    (s : ℤ) (f : ℤ → ℚ) :
    sumF (List.range N) (fun i => sumF (List.range N) (fun j =>
      if pos i + pos j = s then f ((i:ℤ)-j) else 0)) =
      sumF (rankedFiber N pos order s).offsets f := by
  simp_rw [row_slice N pos order]
  have pointwise (i : ℕ) :
      (partner N pos s i).elim 0 (fun j => f ((i:ℤ)-j)) =
      (offset N pos s i).elim 0 f := by
    unfold offset
    cases partner N pos s i <;> rfl
  simp_rw [pointwise]
  exact sum_filterMap _ _ _

end
end NoFourCircle.HostProjection
