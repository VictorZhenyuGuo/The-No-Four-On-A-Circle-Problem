import NoFourOnACircleV3_3_HostLineLoad
import NoFourOnACircleV3_3_HostCenters
import NoFourOnACircleV3_3_HostCapacity
import NoFourOnACircleV3_2_ResourceCenters

/-! # Host clipping centers fit the actual resource quotas -/
namespace NoFourCircle.HostResourceCenters
open FirstLineGraph FirstSource RootTestGeometry RootTestVariance AxisAssignments AxisAssignments.AllLine
open JointPattern.Grid SecondGraph OldHistoryClipping HostKernel HostTests HostLineLoad
noncomputable section
set_option maxHeartbeats 1200000

private theorem masked_sum {α : Type} [DecidableEq α] (xs : List α) (host : Finset α) (f : α → ℚ) :
    sumF xs (fun p => if p ∈ host then f p else 0) =
      sumF (xs.filter (fun p => decide (p ∈ host))) f := by
  induction xs with
  | nil => rfl
  | cons p xs ih => by_cases h : p ∈ host <;> simp [sumF, h] at ih ⊢ <;> exact ih

/-- Empty and occupied host-line records have the same own-factor mass:
the number of permitted sites on that line, including the diagonal. -/
theorem line_own_mass (n : ℕ) (host : Finset GridPoint) (d base : GridPoint)
    (mark : Option GridPoint) {H : ℚ} (hh : 2 < H)
    (record : ∀ u, mark = some u → u ∈ line n host d base) :
    sumF (lineSites n d base) (lineOwn host (HostLineLoad.ownMark n host H d mark)) =
      ((line n host d base).length : ℚ) := by
  unfold lineOwn
  rw [masked_sum]
  change sumF (line n host d base) (HostLineLoad.ownMark n host H d mark) = _
  cases mark with
  | none =>
    change sumF (line n host d base) (fun _ => (1 : ℚ)) = _
    simp [sumF]
  | some u =>
    have hu := record u rfl
    have eq (p : GridPoint) (hp : p ∈ line n host d base) :
        HostLineLoad.ownMark n host H d (some u) p = rankKernel (line n host d base) H p u := by
      unfold HostLineLoad.ownMark kernel
      rw [HostKernel.same_line hp]
    rw [show sumF (line n host d base) (HostLineLoad.ownMark n host H d (some u)) =
        sumF (line n host d base) (fun p => rankKernel (line n host d base) H p u) from
        congrArg List.sum (List.map_congr_left eq)]
    exact kernel_column _ (line_nodup n host d base) hh hu

/-- A frozen or empty line resource fits the original primitive-direction
quota; deleting host sites cannot increase its leading mass. -/
theorem line_center (n : ℕ) (host : Finset GridPoint) (d base : GridPoint)
    (frame : FreeDirections d) (heavy : List GridPoint) (mark : Option GridPoint)
    (μ H : ℚ) (hh : 2 < H) (mp : 0 ≤ μ) (nm : (n : ℚ) * μ ≤ 1) (small : μ * H ≤ 1)
    (nz : ∀ g ∈ heavy, g.x ≠ 0 ∨ g.y ≠ 0)
    (special : ∀ e ∈ frame.factors, ∃ a : JointPattern.Grid.Dir, e = dir a)
    (primitive : Int.gcd d.x d.y = 1) (low : 1 ≤ heightOf d) (high : heightOf d ≤ n)
    (record : ∀ u, mark = some u → u ∈ line n host d base) :
    (HostTests.Test.line base d frame (HostLineLoad.ownMark n host H d mark)
      (ownMark_bounds n host hh d mark)).center n host heavy μ ≤
      lineQuota d * n + centerError heavy H := by
  have center := HostCenters.line_center_upper n host base d frame heavy
    (HostLineLoad.ownMark n host H d mark) hh mp nm small nz special (ownMark_bounds n host hh d mark)
  rw [line_own_mass n host d base mark hh record] at center
  have len : ((line n host d base).length : ℚ) ≤ ((lineSites n d base).length : ℚ) := by
    exact_mod_cast line_length_le n host d base
  have capacity := length_capacity base d primitive low high
  have err := center_error_dominates heavy.length hh
  have extra : 0 ≤ (heavy.length : ℚ) * H^5 := by positivity
  unfold centerError
  linarith only [center, len, capacity, err, extra, sq_nonneg H, show 0 ≤ H by linarith]

private theorem allowed_length_le (n : ℕ) (host : Finset GridPoint) :
    (HostAxisMass.allowed n host).length ≤ n * n := by
  have length := List.length_filter_le (fun p : GridPoint => decide (p ∈ host)) (squarePoints n)
  have full : (squarePoints n).length = n * n := length_gridRowsFrom n 0 n
  exact length.trans_eq full

private theorem sum_le {α : Type} (xs : List α) (f g : α → ℚ) (h : ∀ x ∈ xs, f x ≤ g x) :
    sumF xs f ≤ sumF xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact add_le_add (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

/-- Both ordinary and special actual host reflection resources fit the
original axis quota.  The special leading mass uses the proved reranked
host reflection count, not the square-grid kernel count. -/
theorem axis_center (n : ℕ) (host : Finset GridPoint) (d : GridPoint) (c : ℤ)
    (frame : FreeDirections d) (heavy : List GridPoint) (μ H : ℚ)
    (hh : 2 < H) (mp : 0 ≤ μ) (nm : (n : ℚ) * μ ≤ 1) (small : μ * H ≤ 1)
    (nz : ∀ g ∈ heavy, g.x ≠ 0 ∨ g.y ≠ 0)
    (special : ∀ e ∈ frame.factors, ∃ a : JointPattern.Grid.Dir, e = dir a)
    (primitive : Int.gcd d.x d.y = 1) (size : (heightOf d)^2 ≤ n)
    (own : RootPair → ℚ) (bounded : ∀ r, 0 ≤ own r ∧ own r ≤ H)
    (canonical : (own = fun _ => 1) ∨ ∃ e : JointPattern.Grid.Dir,
      d = dir e ∧ own = fun r => kernel n host H d r.1 r.2) :
    (HostTests.Test.axis d c frame own bounded).center n host heavy μ ≤
      axisQuota d * n + centerError heavy H := by
  have center := HostCenters.axis_center_upper n host d c frame heavy own hh mp nm small nz special bounded
  have pos : 0 ≤ axisQuota d := by unfold axisQuota; positivity
  have capacity : μ * sumF (pairs n d c) (axisOwn host own) ≤ axisQuota d * n + 4 * H := by
    rcases canonical with rfl | ⟨e, rfl, rfl⟩
    · have count : sumF (pairs n d c) (axisOwn host (fun _ => 1)) ≤ ((pairs n d c).length : ℚ) := by
        calc
          _ ≤ sumF (pairs n d c) (fun _ => 1) := sum_le _ _ _ (by
            intro r _; unfold axisOwn; split <;> norm_num)
          _ = _ := by simp [sumF]
      have a := mul_le_mul_of_nonneg_left (ReflectionCount.ordinary_capacity d c primitive size) mp
      change μ * _ ≤ μ * (axisQuota d * (n : ℚ)^2) at a
      have b := mul_le_mul_of_nonneg_left count mp
      have g := mul_le_mul_of_nonneg_right nm (mul_nonneg pos (Nat.cast_nonneg n))
      linarith only [a, b, g, show 0 ≤ H by linarith]
    · have quota : axisQuota (dir e) = 1 := by cases e <;> norm_num [axisQuota, heightOf, height, dir]
      rw [quota]
      have a := mul_le_mul_of_nonneg_left (HostCapacity.special_capacity n host e c hh) mp
      have len : ((HostAxisMass.allowed n host).length : ℚ) ≤ (n : ℚ)^2 := by
        have h := allowed_length_le n host
        exact_mod_cast (show (HostAxisMass.allowed n host).length ≤ n^2 by simpa [pow_two] using h)
      have b := mul_le_mul_of_nonneg_left len mp
      have g := mul_le_mul_of_nonneg_right nm (show (0 : ℚ) ≤ n by positivity)
      have h := mul_le_mul_of_nonneg_right nm (show 0 ≤ H by linarith)
      nlinarith only [a, b, g, h]
  have hh1 : 1 ≤ H := by linarith
  have lin := le_self_pow₀ hh1 (by decide : (5 : ℕ) ≠ 0)
  have extra : 0 ≤ (heavy.length : ℚ) * H^5 := by positivity
  unfold centerError
  linarith only [center, capacity, lin, extra, show 0 ≤ H^5 by positivity]

end
end NoFourCircle.HostResourceCenters
