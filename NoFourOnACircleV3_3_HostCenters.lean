import NoFourOnACircleV3_3_HostTests
import NoFourOnACircleV3_3_HostFreePattern

/-! # Deterministic centers of masked resource tests

Only an upper bound is needed for overload clipping.  The full untruncated
center is at most its own-factor mass: each free host factor lies in [0,1].
The existing geometric restoration theorem then bounds the effect of
removing invalid monomials, without assuming any host center estimate.
-/
namespace NoFourCircle.HostCenters
open RootTestVariance RootTestGeometry AxisAssignments AxisAssignments.AllLine RowConditional
open OldHistoryClipping HostKernel HostTests JointPattern.Grid
noncomputable section
set_option maxHeartbeats 1200000
open scoped BigOperators

private theorem masked_factor_sum (n : ℕ) (host : Finset GridPoint) (H : ℚ) (p : GridPoint) (e : Dir) :
    sumF (sites n p (dir e)) (fun q => maskedKernel n host H p (dir e) q - 1) =
      ∑ q ∈ (HostFreePattern.slot n host H ⟨p,e⟩).line,
        (HostFreePattern.slot n host H ⟨p,e⟩).coeff q := by
  change _ = ∑ q ∈ (lineSites n (dir e) p).toFinset,
    if q ∈ host then if q = p then 0 else kernel n host H (dir e) p q - 1 else 0
  have nd : (lineSites n (dir e) p).Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
  rw [List.sum_toFinset _ nd]
  unfold sites
  generalize lineSites n (dir e) p = L
  induction L with
  | nil => rfl
  | cons q L ih =>
    by_cases eq : q = p <;> by_cases allowed : q ∈ host <;>
      simp [sumF, eq, allowed, maskedKernel] at ih ⊢ <;> exact ih

theorem free_factor (n : ℕ) (host : Finset GridPoint) {p : GridPoint}
    (board : p ∈ squarePoints n) (allowed : p ∈ host) (e : Dir)
    {H μ : ℚ} (hh : 2 < H) (mp : 0 ≤ μ) (small : μ * H ≤ 1) :
    let a := 1 + μ * sumF (sites n p (dir e)) (fun q => maskedKernel n host H p (dir e) q - 1)
    0 ≤ a ∧ a ≤ 1 := by
  dsimp only
  rw [masked_factor_sum]
  have h := HostFreePattern.slot_factor n host ⟨p,e⟩ board allowed hh mp
  exact ⟨by linarith only [h.1, small], h.2⟩

private theorem product_bounds (D : List GridPoint) (f : GridPoint → ℚ)
    (hyp : ∀ e ∈ D, 0 ≤ f e ∧ f e ≤ 1) : 0 ≤ products f D ∧ products f D ≤ 1 := by
  induction D with
  | nil => simp [products]
  | cons e D ih =>
    obtain ⟨a, b⟩ := hyp e (.head _)
    obtain ⟨c, d⟩ := ih (fun x hx => hyp x (.tail _ hx))
    exact ⟨mul_nonneg a c, by simpa only [products, mul_one] using mul_le_mul b d c zero_le_one⟩

private theorem sum_mono {α : Type} (xs : List α) (f g : α → ℚ) (h : ∀ x ∈ xs, f x ≤ g x) :
    sumF xs f ≤ sumF xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact add_le_add (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

private theorem abs_floor {x y C : ℚ} (h : absRat (x - y) ≤ C) : x ≤ y + C := by
  unfold absRat at h
  split at h <;> linarith

/-- Upper center of every line resource, expressed in terms of its actual
masked own-factor mass.  The sole error is restored invalid monomials. -/
theorem line_center_upper (n : ℕ) (host : Finset GridPoint) (base d : GridPoint)
    (frame : FreeDirections d) (heavy : List GridPoint) (own : GridPoint → ℚ)
    {H μ : ℚ} (hh : 2 < H) (mp : 0 ≤ μ) (nm : (n : ℚ) * μ ≤ 1) (small : μ * H ≤ 1)
    (hnz : ∀ g ∈ heavy, g.x ≠ 0 ∨ g.y ≠ 0)
    (special : ∀ e ∈ frame.factors, ∃ a : Dir, e = dir a)
    (bounded : ∀ p, 0 ≤ own p ∧ own p ≤ H) :
    (Test.line base d frame own bounded).center n host heavy μ ≤
      sumF (lineSites n d base) (lineOwn host own) + 256 * (heavy.length : ℚ) * H^5 := by
  have ownBound (p : GridPoint) : 0 ≤ lineOwn host own p ∧ lineOwn host own p ≤ H := by
    unfold lineOwn; split
    · exact bounded p
    · constructor <;> linarith
  have restoration := abs_floor (restore_line_proxy n base d frame.factors heavy
    (maskedKernel n host H) (lineOwn host own) (by linarith) mp nm frame.nonzero frame.dim
    frame.independent frame.nz hnz (masked_bounds n host hh) ownBound)
  have full : proxy (linePolynomial n base d frame.factors (maskedKernel n host H)
      (lineOwn host own) (fun _ => true)) μ ≤ sumF (lineSites n d base) (lineOwn host own) := by
    rw [full_line_center]
    apply sum_mono
    intro p hp
    by_cases allowed : p ∈ host
    · have product := product_bounds frame.factors
        (fun e => 1 + μ * sumF (sites n p e) (fun q => maskedKernel n host H p e q - 1)) (by
          intro e he
          obtain ⟨a, rfl⟩ := special e he
          exact free_factor n host (List.mem_filter.mp hp).1 allowed a hh mp small)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left product.2 (ownBound p).1
    · simp [lineOwn, allowed]
  change proxy _ μ ≤ _
  linarith only [restoration, full]

/-- The same center estimate for a true axis resource, retaining its
compulsory reflected old mark in the leading masked mass. -/
theorem axis_center_upper (n : ℕ) (host : Finset GridPoint) (d : GridPoint) (c : ℤ)
    (frame : FreeDirections d) (heavy : List GridPoint) (own : RootPair → ℚ)
    {H μ : ℚ} (hh : 2 < H) (mp : 0 ≤ μ) (nm : (n : ℚ) * μ ≤ 1) (small : μ * H ≤ 1)
    (hnz : ∀ g ∈ heavy, g.x ≠ 0 ∨ g.y ≠ 0)
    (special : ∀ e ∈ frame.factors, ∃ a : Dir, e = dir a)
    (bounded : ∀ r, 0 ≤ own r ∧ own r ≤ H) :
    (Test.axis d c frame own bounded).center n host heavy μ ≤
      μ * sumF (pairs n d c) (axisOwn host own) + 320 * (heavy.length : ℚ) * H^5 := by
  have ownBound (r : RootPair) : 0 ≤ axisOwn host own r ∧ axisOwn host own r ≤ H := by
    unfold axisOwn; split
    · exact bounded r
    · constructor <;> linarith
  have restoration := abs_floor (restore_axis_proxy n d c frame.factors heavy
    (fun r => maskedKernel n host H r.1) (axisOwn host own) (by linarith) mp nm
    frame.nonzero frame.dim frame.independent frame.transverse frame.nz hnz
    (fun r => masked_bounds n host hh r.1) ownBound)
  have full : proxy (axisPolynomial n d c frame.factors (fun r => maskedKernel n host H r.1)
      (axisOwn host own) (fun _ => true)) μ ≤ μ * sumF (pairs n d c) (axisOwn host own) := by
    rw [full_axis_center]
    have scalar : μ * sumF (pairs n d c) (axisOwn host own) =
        sumF (pairs n d c) (fun r => μ * axisOwn host own r) := by
      induction pairs n d c with
      | nil => simp [sumF]
      | cons r rs ih => simpa only [sumF, List.map_cons, List.sum_cons, mul_add] using congrArg (μ * axisOwn host own r + ·) ih
    rw [scalar]
    apply sum_mono
    intro r hr
    have board : r.1 ∈ squarePoints n := by
      obtain ⟨p, hp, pair⟩ := List.mem_flatMap.mp hr
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp pair
      exact hp
    by_cases allowed : r.1 ∈ host ∧ r.2 ∈ host
    · have product := product_bounds frame.factors
        (fun e => 1 + μ * sumF (sites n r.1 e) (fun q => maskedKernel n host H r.1 e q - 1)) (by
          intro e he
          obtain ⟨a, rfl⟩ := special e he
          exact free_factor n host board allowed.1 a hh mp small)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left product.2 (mul_nonneg mp (ownBound r).1)
    · simp [axisOwn, allowed]
  change proxy _ μ ≤ _
  linarith only [restoration, full]

end
end NoFourCircle.HostCenters
