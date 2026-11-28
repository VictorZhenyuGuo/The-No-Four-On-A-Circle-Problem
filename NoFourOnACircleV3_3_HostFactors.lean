import NoFourOnACircleV3_3_HostSamplerWeights
import NoFourOnACircleV3_3_HostTests
import NoFourOnACircleV3_2_FrozenFactors

/-! # Exact masked moments for the host sampler's four factors -/
namespace NoFourCircle.HostFactors
open FirstLineGraph FirstSource RootTestGeometry RootTestVariance AxisAssignments AxisAssignments.AllLine
open JointPattern JointPattern.Grid SecondGraph HostTests
noncomputable section
open scoped BigOperators

def dirFactor {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H : ℚ) (p : Site n) (e : GridPoint) :=
  HostSecondSampler.rootFactor host H old p (e.x, e.y)

theorem factor_moment {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (o : List GridPoint)
    (image : old.image label = o.toFinset) (inside : o.toFinset ⊆ host)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (sp : ∀ e, dir e ∈ ds)
    (p : Site n) (e : GridPoint) (he : e ∈ four) (H : ℚ) (u : GridPoint) :
    dirFactor host old H p e =
      1 + lineMoment n (fun r => maskedKernel n host H r.1) o (label p, u) e := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
  have t := HostSamplerWeights.factor_poly host old _ image inside ds legal H p a (sp a)
  rw [show dirFactor host old H p (dir a) = HostSecondSampler.rootFactor host H old p (vector a) from rfl, t]
  congr 1
  let L := lineSites n (dir a) (label p)
  let A := fun x : GridPoint => maskedKernel n host H (label p) (dir a) x - 1
  have hd : L.Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
  have eq (x) : (if x ∈ host then if x = label p then 0 else
      HostKernel.kernel n host H (dir a) (label p) x - 1 else 0) * event o.toFinset {x} =
      if x ≠ label p then A x * occurs [x] o else 0 := by
    by_cases hp : x = label p <;> by_cases ho : x ∈ o <;> by_cases hx : x ∈ host <;>
      simp [hp, ho, hx, event, occurs, A, maskedKernel]
  change (∑ x ∈ L.toFinset, (if x ∈ host then if x = label p then 0 else
    HostKernel.kernel n host H (dir a) (label p) x - 1 else 0) * event o.toFinset {x}) = _
  simp_rw [eq]
  rw [List.sum_toFinset _ hd]
  change _ = ((L.filter (fun x => decide (x ≠ label p))).map (fun x => A x * occurs [x] o)).sum
  generalize L = rs
  induction rs with
  | nil => simp
  | cons x xs ih => by_cases h : x = label p <;> simp [h] at ih ⊢ <;> exact ih

theorem factored_root {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (o : List GridPoint)
    (image : old.image label = o.toFinset) (inside : o.toFinset ⊆ host)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (sp : ∀ e, dir e ∈ ds)
    (p : Site n) (d : GridPoint) (H : ℚ) (u : GridPoint) :
    HostSecondSampler.rootWeight host H old p = (if d ∈ four then dirFactor host old H p d else 1) *
      products (fun e => 1 + lineMoment n (fun r => maskedKernel n host H r.1) o (label p, u) e) (free d) := by
  change products (dirFactor host old H p) four = _
  rw [divide_direction]
  congr 1
  have agree (fs : List GridPoint) (sub : ∀ e ∈ fs, e ∈ four) :
      products (dirFactor host old H p) fs =
        products (fun e => 1 + lineMoment n (fun r => maskedKernel n host H r.1) o (label p, u) e) fs := by
    induction fs with
    | nil => rfl
    | cons e es ih =>
      exact congrArg₂ (· * ·) (factor_moment host old o image inside ds legal sp p e (sub _ (.head _)) H u)
        (ih (fun x hx => sub x (.tail _ hx)))
  exact agree _ (fun e he => (List.mem_filter.mp he).1)

theorem free_nonneg {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (o : List GridPoint)
    (image : old.image label = o.toFinset) (inside : o.toFinset ⊆ host)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (sp : ∀ e, dir e ∈ ds)
    (p : GridPoint) (board : p ∈ squarePoints n) (d : GridPoint) (H : ℚ) (hh : 2 < H) (u : GridPoint) :
    0 ≤ products (fun e => 1 + lineMoment n (fun r => maskedKernel n host H r.1) o (p, u) e) (free d) := by
  obtain ⟨x, rfl⟩ := (board_label n p).mp board
  have fact (e : GridPoint) (he : e ∈ four) :
      0 ≤ 1 + lineMoment n (fun r => maskedKernel n host H r.1) o (label x, u) e := by
    rw [←factor_moment host old o image inside ds legal sp _ e he H u]
    unfold dirFactor HostSecondSampler.rootFactor
    split
    · norm_num
    · exact (HostKernel.host_kernel_bounds n host hh _ _ _).1
  generalize eq : free d = xs
  have sub : ∀ e ∈ xs, e ∈ four := eq ▸ (fun e he => (List.mem_filter.mp he).1)
  clear eq
  induction xs with
  | nil => exact zero_le_one
  | cons e xs ih => exact mul_nonneg (fact e (sub _ (.head _))) (ih (fun x hx => sub x (.tail _ hx)))

end
end NoFourCircle.HostFactors
