import NoFourOnACircleV3_3_HostThirdKernelSlices
import NoFourOnACircleV3_3_HostThirdNoWrapMass

/-! # The actual host partner response in rank coordinates -/
namespace NoFourCircle.HostThird
open CyclicProjection SpecialProjection HostKernel HostRanks RootTestVariance
open RootTestGeometry JointPattern.Grid SpecialRanks
noncomputable section
open scoped BigOperators

theorem kernel_on_line (D : Data) (d base : GridPoint) {p q : GridPoint}
    (hp : p ∈ line D.n D.host d base) (hq : q ∈ line D.n D.host d base) :
    kernel D.n D.host D.H d p q =
      Kline (line D.n D.host d base).length (halfBand (line D.n D.host d base).length D.H)
        (((line D.n D.host d base).idxOf p:ℤ)-(line D.n D.host d base).idxOf q) := by
  unfold kernel
  rw [same_line hp]
  exact if_pos ⟨hp,hq⟩

theorem convolution_on_line (D : Data) (d base : GridPoint) {p q : GridPoint}
    (hp : p ∈ line D.n D.host d base) (hq : q ∈ line D.n D.host d base) :
    sumF (line D.n D.host d base) (fun v =>
      kernel D.n D.host D.H d p v * kernel D.n D.host D.H d v q) /
        ((line D.n D.host d base).length:ℚ) =
      J (line D.n D.host d base).length (halfBand (line D.n D.host d base).length D.H)
        ((line D.n D.host d base).idxOf p) ((line D.n D.host d base).idxOf q) := by
  unfold J
  congr 1
  rw [←List.toFinset_range, List.sum_toFinset _ List.nodup_range,
    ←list_ranks (line D.n D.host d base) (line_nodup D.n D.host d base), List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  rw [kernel_on_line D d base hp hv, kernel_on_line D d base hv hq]
  rfl

def combinedRankWeight (D : Data) (N : ℕ) (z : ℤ) : ℚ :=
  let frac := (N:ℚ)/D.n
  (D.prefactor*(D.α+D.β-D.α*D.β*frac)+D.α*D.β) * Kline N (halfBand N D.H) z +
    (D.prefactor*D.α*D.β*frac) * J N (halfBand N D.H) z 0

theorem actual_combined_rank_weight (D : Data) (d base : GridPoint) {p q : GridPoint}
    (hp : p ∈ line D.n D.host d base) (hq : q ∈ line D.n D.host d base) :
    D.prefactor * D.partnerDensity d p q + D.α*D.β*kernel D.n D.host D.H d p q =
      combinedRankWeight D (line D.n D.host d base).length
        (((line D.n D.host d base).idxOf p:ℤ)-(line D.n D.host d base).idxOf q) := by
  unfold Data.partnerDensity
  rw [same_line hp]
  dsimp only
  rw [kernel_on_line D d base hp hq, convolution_on_line D d base hp hq]
  rw [convolution_difference _ _ (List.length_pos_of_mem hp)]
  unfold combinedRankWeight
  ring

/-- The geometric equation uses the actual major coordinates; the kernel
uses their ranks after the host has been filtered. -/
theorem actual_combined_slice (D : Data) (e : Key) (base : GridPoint) (s : ℤ) :
    let L := line D.n D.host (dir e) base
    sumF L (fun p => sumF L (fun q =>
      if major e p+major e q=s then
        D.prefactor*D.partnerDensity (dir e) p q + D.α*D.β*kernel D.n D.host D.H (dir e) p q
      else 0)) =
      rankSlice L.length (position D.n D.host e base) s (combinedRankWeight D L.length) := by
  dsimp only
  have ranks := list_ranks (line D.n D.host (dir e) base) (line_nodup D.n D.host (dir e) base)
  have reindex (f : ℕ → ℚ) :
      (∑ i ∈ Finset.range (line D.n D.host (dir e) base).length, f i) =
        sumF (line D.n D.host (dir e) base) (fun p => f ((line D.n D.host (dir e) base).idxOf p)) := by
    rw [←List.toFinset_range, List.sum_toFinset _ List.nodup_range, ←ranks, List.map_map]
    rfl
  rw [rankSlice, Finset.sum_product]
  simp_rw [reindex]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  dsimp only [Function.comp_def]
  rw [position_at_site hp, position_at_site hq]
  split
  · exact actual_combined_rank_weight D (dir e) base hp hq
  · rfl

end
end NoFourCircle.HostThird
