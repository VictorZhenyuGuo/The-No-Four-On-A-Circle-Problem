import NoFourOnACircleV3_3_HostAxisMass
import NoFourOnACircleV3_3_HostTests
import NoFourOnACircleV3_2_ReflectionCount

/-! # Capacity of the actual compulsory-reflection resource

The host projection estimate is connected to the exact pair list used by
the second-layer sampler.  This list omits fixed points; including them in
the comparison slice only increases its nonnegative mass.
-/
namespace NoFourCircle.HostCapacity
open RootTestVariance RootTestGeometry AxisAssignments SpecialRanks JointPattern.Grid
open HostKernel HostProjection HostAxisMass HostTests
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1200000

private theorem same_sum (e : Key) {c : ℤ} {p u q v : GridPoint}
    (a : Reflected (dir e) c u p) (b : Reflected (dir e) c v q)
    (along : parallel (dir e) p q) : major e p + major e u = major e q + major e v := by
  obtain ⟨x, y⟩ := a
  obtain ⟨z, w⟩ := b
  cases e <;> simp [dir, parallel, major] at * <;> omega

private theorem pair_contribution (L : List GridPoint) (nd : L.Nodup) (e : Key) (s : ℤ)
    (H : ℚ) (hh : 2 < H) (P : Finset RootPair)
    (inside : ∀ a ∈ P, a.1 ∈ L ∧ a.2 ∈ L ∧ major e a.1 + major e a.2 = s) :
    (∑ a ∈ P, rankKernel L H a.1 a.2) ≤
      sumF L (fun p => sumF L (fun q => if major e p + major e q = s then rankKernel L H p q else 0)) := by
  let f : RootPair → ℚ := fun a =>
    if major e a.1 + major e a.2 = s then rankKernel L H a.1 a.2 else 0
  have sub : P ⊆ L.toFinset ×ˢ L.toFinset := by
    intro a ha
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (inside a ha).1, List.mem_toFinset.mpr (inside a ha).2.1⟩
  have nn (a : RootPair) : 0 ≤ f a := by
    dsimp only [f]
    split
    · exact (kernel_bounds L hh a.1 a.2).1
    · rfl
  calc
    _ = ∑ a ∈ P, f a := Finset.sum_congr rfl (fun a ha => (if_pos (inside a ha).2.2).symm)
    _ ≤ ∑ a ∈ L.toFinset ×ˢ L.toFinset, f a :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => nn a)
    _ = _ := by
      rw [Finset.sum_product]
      simp_rw [List.sum_toFinset _ nd]
      rfl

private theorem one_line (n : ℕ) (host : Finset GridPoint) (e : Key) (c : ℤ) (k : ℕ)
    {H : ℚ} (hh : 2 < H) :
    let P := (pairs n (dir e) c).toFinset.filter (fun a => a.1 ∈ host ∧ a.2 ∈ host ∧ key n e a.1 = k)
    (∑ a ∈ P, kernel n host H (dir e) a.1 a.2) ≤
      ((HostAxisMass.fiber n host e k).length : ℚ) + 2 * H := by
  classical
  let P := (pairs n (dir e) c).toFinset.filter (fun a => a.1 ∈ host ∧ a.2 ∈ host ∧ key n e a.1 = k)
  change (∑ a ∈ P, kernel n host H (dir e) a.1 a.2) ≤ _
  by_cases ne : P.Nonempty
  · obtain ⟨b, bb⟩ := ne
    have pair {a : RootPair} (ha : a ∈ P) := ReflectionCount.pair_mem (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
    have tags {a : RootPair} (ha : a ∈ P) : key n e a.1 = key n e b.1 :=
      (Finset.mem_filter.mp ha).2.2.2.trans (Finset.mem_filter.mp bb).2.2.2.symm
    have first {a : RootPair} (ha : a ∈ P) : a.1 ∈ HostAxisMass.fiber n host e k :=
      (HostAxisMass.mem_fiber ..).mpr ⟨(pair ha).1, (Finset.mem_filter.mp ha).2.1, (Finset.mem_filter.mp ha).2.2.2⟩
    have eq := HostAxisMass.fiber_eq_line (first bb)
    let L := line n host (dir e) b.1
    have mem {a : RootPair} (ha : a ∈ P) : a.1 ∈ L ∧ a.2 ∈ L := by
      have pa := (key_eq_iff n e (pair ha).1 (pair bb).1).mp (tags ha)
      have reflected :=  (pair ha).2.2.2.1
      constructor
      · exact (mem_line ..).mpr ⟨(pair ha).1, by unfold parallel at *; linarith only [pa],
          (Finset.mem_filter.mp ha).2.1⟩
      · exact (mem_line ..).mpr ⟨(pair ha).2.1, by unfold parallel at *; linarith only [pa, reflected],
          (Finset.mem_filter.mp ha).2.2.1⟩
    let s := major e b.1 + major e b.2
    have mass := pair_contribution L (line_nodup n host (dir e) b.1) e s H hh P (by
      intro a ha
      exact ⟨(mem ha).1, (mem ha).2, same_sum e (pair ha).2.2.2 (pair bb).2.2.2
        ((key_eq_iff n e (pair ha).1 (pair bb).1).mp (tags ha))⟩)
    have same (a : RootPair) (ha : a ∈ P) : kernel n host H (dir e) a.1 a.2 = rankKernel L H a.1 a.2 := by
      unfold kernel
      rw [HostKernel.same_line (mem ha).1]
    calc
      _ = ∑ a ∈ P, rankKernel L H a.1 a.2 := Finset.sum_congr rfl same
      _ ≤ hostSlice n host e b.1 s H := mass
      _ ≤ ((line n host (dir e) b.1).length : ℚ) + 2 * H := hostSlice_bound n host e b.1 (pair bb).1 s hh
      _ = _ := by rw [←eq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    simp only [Finset.sum_empty]
    positivity

/-- Actual kernel-weighted compulsory reflections in an arbitrary host,
using the exact pair list from the resource graph. -/
theorem special_capacity (n : ℕ) (host : Finset GridPoint) (e : Key) (c : ℤ)
    {H : ℚ} (hh : 2 < H) :
    sumF (pairs n (dir e) c)
      (axisOwn host (fun a => kernel n host H (dir e) a.1 a.2)) ≤
      ((HostAxisMass.allowed n host).length : ℚ) + 4 * n * H := by
  classical
  let P := (pairs n (dir e) c).toFinset.filter (fun a => a.1 ∈ host ∧ a.2 ∈ host)
  have maps : ∀ a ∈ P, key n e a.1 ∈ Finset.range (2 * n) := by
    intro a ha
    exact Finset.mem_range.mpr (key_lt n e (ReflectionCount.pair_mem
      (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)).1)
  have sum_eq : sumF (pairs n (dir e) c)
      (axisOwn host (fun a => kernel n host H (dir e) a.1 a.2)) =
      ∑ a ∈ P, kernel n host H (dir e) a.1 a.2 := by
    rw [Finset.sum_filter, List.sum_toFinset _ (ReflectionCount.nodup n (dir e) c)]
    rfl
  rw [sum_eq, ←Finset.sum_fiberwise_of_maps_to maps]
  have per (k : ℕ) :
      (∑ a ∈ P with key n e a.1 = k, kernel n host H (dir e) a.1 a.2) ≤
      ((HostAxisMass.fiber n host e k).length : ℚ) + 2 * H := by
    have eq : P.filter (fun a => key n e a.1 = k) =
        (pairs n (dir e) c).toFinset.filter (fun a => a.1 ∈ host ∧ a.2 ∈ host ∧ key n e a.1 = k) := by
      ext a
      simp only [P, Finset.mem_filter]
      tauto
    rw [eq]
    exact one_line n host e c k hh
  have lengths : (∑ k ∈ Finset.range (2 * n), ((HostAxisMass.fiber n host e k).length : ℚ)) =
      ((HostAxisMass.allowed n host).length : ℚ) := by exact_mod_cast fiber_lengths n host e
  calc
    _ ≤ ∑ k ∈ Finset.range (2 * n), (((HostAxisMass.fiber n host e k).length : ℚ) + 2 * H) :=
      Finset.sum_le_sum (fun k _ => per k)
    _ = _ := by rw [Finset.sum_add_distrib, lengths]; simp; ring

end
end NoFourCircle.HostCapacity
