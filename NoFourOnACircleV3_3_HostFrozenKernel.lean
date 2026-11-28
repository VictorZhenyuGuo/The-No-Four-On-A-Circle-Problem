import NoFourOnACircleV3_3_HostPairKernel

/-! # Doubly stochastic frozen-line kernels on the surviving host ranks -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance AxisAssignments.AllLine JointPattern.Grid FirstSource
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def line (n : ℕ) (host : Finset GridPoint) (d p : GridPoint) :=
  (HostKernel.line n host d p).toFinset

def K (n : ℕ) (host : Finset GridPoint) (H : ℚ) (d u v : GridPoint) :=
  if ∃ e : Dir, d = dir e then HostKernel.kernel n host H d v u else 1

theorem size_sum {n host d p} (f : GridPoint → ℚ) :
    (∑ u : line n host d p, f u) = sumF (HostKernel.line n host d p) f := by
  rw [Finset.sum_coe_sort]
  exact List.sum_toFinset f (HostKernel.line_nodup n host d p)

theorem line_card {n host d p} :
    Fintype.card (line n host d p) = (HostKernel.line n host d p).length := by
  rw [Fintype.card_coe]
  exact List.toFinset_card_of_nodup (HostKernel.line_nodup n host d p)

theorem row {n host d p} (H : ℚ) (hp : 2 < H) (u : line n host d p) :
    ∑ v : line n host d p, K n host H d u v = (Fintype.card (line n host d p):ℚ) := by
  by_cases sp : ∃ e : Dir, d = dir e
  · simp only [K,if_pos sp]
    rw [size_sum (n:=n) (host:=host) (d:=d) (p:=p) (fun z => HostKernel.kernel n host H d z u),line_card]
    have um : u.val ∈ HostKernel.line n host d p := List.mem_toFinset.mp u.property
    have eq (z) (hz : z ∈ HostKernel.line n host d p) :
        HostKernel.kernel n host H d z u = HostKernel.rankKernel (HostKernel.line n host d p) H z u := by
      unfold HostKernel.kernel
      rw [HostKernel.same_line hz]
    unfold sumF
    rw [List.map_congr_left eq]
    exact HostKernel.kernel_column _ (HostKernel.line_nodup n host d p) hp um
  · simp [K,sp]

theorem col {n host d p} (H : ℚ) (hp : 2 < H) (v : line n host d p) :
    ∑ u : line n host d p, K n host H d u v = (Fintype.card (line n host d p):ℚ) := by
  rw [← row H hp v]
  apply Finset.sum_congr rfl
  intro u _
  by_cases sp : ∃ e : Dir, d = dir e
  · simp only [K,if_pos sp]
    exact HostKernel.host_kernel_symmetric hp (List.mem_toFinset.mp v.property) (List.mem_toFinset.mp u.property)
  · simp [K,sp]

theorem diagonal {n host d p} (H : ℚ) (hp : 2 < H) (u : line n host d p) :
    0 ≤ K n host H d u u ∧ K n host H d u u ≤ H := by
  by_cases sp : ∃ e : Dir, d = dir e
  · simp only [K,if_pos sp]
    exact HostKernel.host_kernel_bounds n host hp _ _ _
  · simp [K,sp]
    linarith

end
end NoFourCircle.HostFrozenLine
