import NoFourOnACircleV3_3_HostThirdWrapMass

/-! # Connecting the actual host axis tables to their intercept slices -/
namespace NoFourCircle.HostThird
open RootTestGeometry RootTestVariance SpecialRanks JointPattern.Grid
open HostAxisMass HostKernel HostRanks PaperPattern.Rejection
open ThirdLayer
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem sum_key_filter {A : Type} (xs : List A) (key : A → ℕ) (m : ℕ)
    (f : A → ℚ) (bounds : ∀ x ∈ xs, key x < m) :
    (∑ k ∈ Finset.range m, sumF (xs.filter (fun x => decide (key x=k))) f) = sumF xs f := by
  induction xs with
  | nil => simp [sumF]
  | cons x xs ih =>
    have xm := bounds x (by simp)
    have rest := ih (fun y hy => bounds y (List.mem_cons_of_mem _ hy))
    have step (k : ℕ) : sumF ((x::xs).filter (fun x => decide (key x=k))) f =
        (if key x=k then f x else 0) + sumF (xs.filter (fun x => decide (key x=k))) f := by
      by_cases eq : key x=k <;> simp [eq, sumF]
    simp_rw [step]
    rw [Finset.sum_add_distrib, rest]
    have delta : (∑ k ∈ Finset.range m, if key x=k then f x else 0) = f x := by simp [xm]
    rw [delta]
    rfl

theorem sum_intercept_fibers (D : Data) (e : Key) (f : GridPoint → ℚ) :
    (∑ k ∈ Finset.range (2*D.n), sumF (HostAxisMass.fiber D.n D.host e k) f) =
      sumF (allowed D.n D.host) f := by
  apply sum_key_filter
  intro p hp
  exact key_lt D.n e (List.mem_filter.mp hp).1

theorem projected_block (D : Data) (e : Key) (s : ℤ) :
    D.projected (Pools.axis (dir e) (SpecialProjection.label D.n e s)) =
      sumF (allowed D.n D.host) (fun p => sumF (line D.n D.host (dir e) p) (fun q =>
        if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then
          D.partnerDensity (dir e) p q else 0)) / (D.n:ℚ)^2 := by
  let B (v : Key) := sumF (allowed D.n D.host) (fun p => sumF (line D.n D.host (dir v) p) (fun q =>
    if Pools.polar (dir v) p q=SpecialProjection.label D.n e s then D.partnerDensity (dir v) p q else 0))
  let W (v : Key) := sumF (allowed D.n D.host) (fun p => sumF (line D.n D.host (dir v) p) (fun q =>
    if Pools.axis (dir v) (Pools.polar (dir v) p q)=Pools.axis (dir e) (SpecialProjection.label D.n e s) then
      D.partnerDensity (dir v) p q else 0))
  have cut (v : Key) : W v = if v=e then B v else 0 := by
    unfold W B
    simp only [SpecialProjection.axis_identity]
    by_cases eq : v=e <;> simp [eq, sumF]
  change ((([.row, .column, .rising, .falling] : List Key).map W).sum / (D.n:ℚ)^2) = B e/(D.n:ℚ)^2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cut]
  cases e <;> simp

/-- The all-pairs kernel projection includes fixed pairs, as required in
U.  It dominates the occupancy's non-fixed pair table. -/
def kernelProjection (D : Data) (e : Key) (s : ℤ) : ℚ :=
  sumF (allowed D.n D.host) (fun p => sumF (line D.n D.host (dir e) p) (fun q =>
    if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then
      kernel D.n D.host D.H (dir e) p q else 0)) / (D.n:ℚ)^2

theorem physical_partition (D : Data) (e : Key) (s : ℤ) (f : GridPoint → GridPoint → ℚ) :
    sumF (allowed D.n D.host) (fun p => sumF (line D.n D.host (dir e) p) (fun q =>
      if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then f p q else 0)) =
    ∑ k ∈ Finset.range (2*D.n), sumF (HostAxisMass.fiber D.n D.host e k) (fun p =>
      sumF (HostAxisMass.fiber D.n D.host e k) (fun q =>
        if major e p+major e q=sliceLabel D.n e k s then f p q else 0)) := by
  rw [←sum_intercept_fibers D e]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [←HostAxisMass.fiber_eq_line hp]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp only [physical_label_iff D.n D.host e k hp hq s]

theorem actual_combined_partition (D : Data) (e : Key) (s : ℤ) :
    D.prefactor * D.projected (Pools.axis (dir e) (SpecialProjection.label D.n e s)) +
      D.α*D.β*kernelProjection D e s =
    (∑ k ∈ Finset.range (2*D.n), sumF (HostAxisMass.fiber D.n D.host e k) (fun p =>
      sumF (HostAxisMass.fiber D.n D.host e k) (fun q =>
        if major e p+major e q=sliceLabel D.n e k s then
          D.prefactor*D.partnerDensity (dir e) p q+D.α*D.β*kernel D.n D.host D.H (dir e) p q
        else 0))) / (D.n:ℚ)^2 := by
  rw [projected_block]
  unfold kernelProjection
  have combine :
      D.prefactor * sumF (allowed D.n D.host) (fun p => sumF (line D.n D.host (dir e) p) (fun q =>
        if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then D.partnerDensity (dir e) p q else 0)) +
      D.α*D.β * sumF (allowed D.n D.host) (fun p => sumF (line D.n D.host (dir e) p) (fun q =>
        if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then kernel D.n D.host D.H (dir e) p q else 0)) =
      sumF (allowed D.n D.host) (fun p => sumF (line D.n D.host (dir e) p) (fun q =>
        if Pools.polar (dir e) p q=SpecialProjection.label D.n e s then
          D.prefactor*D.partnerDensity (dir e) p q+D.α*D.β*kernel D.n D.host D.H (dir e) p q else 0)) := by
    unfold sumF
    rw [←List.sum_map_mul_left, ←List.sum_map_mul_left, ←List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    rw [←List.sum_map_mul_left, ←List.sum_map_mul_left, ←List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q _
    split <;> simp
  rw [←mul_div_assoc, ←mul_div_assoc, ←add_div, combine, physical_partition]

end
end NoFourCircle.HostThird
