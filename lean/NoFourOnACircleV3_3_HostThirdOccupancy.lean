import NoFourOnACircleV3_3_HostThirdProjectionLoss
import NoFourOnACircleV3_3_HostPairKernel
import NoFourOnACircleV3_2_ModelOccupancy

/-! # Comparing actual host occupancy with its inclusive projection -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.PopulationTransfer
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid SpecialRanks PaperPattern PaperPattern.Rejection
open HostKernel HostAxisMass
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem host_pair_kernel (D : Data) (u q : ThirdLayer.Site)
    (on : point u ∈ squarePoints D.n) :
    D.pairKernel u q = HostRegularDensity.pairKernel D.n D.host D.H (point u) (point q) := by
  unfold Data.pairKernel HostRegularDensity.pairKernel rootLines
  simp only [List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro e _
  unfold HostRegularDensity.singleFactor
  have board : point u ∈ JointPattern.Grid.board D.n := List.mem_toFinset.mpr on
  simp only [mem_carrier, board, true_and]

theorem line_eq_allowed (n : ℕ) (host : Finset GridPoint) (d p : GridPoint) :
    line n host d p = (allowed n host).filter (fun q => decide (parallel d p q)) := by
  unfold line allowed lineSites
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro q _
  simp only [Bool.and_comm]

def pairProjectionWeight (D : Data) (e : Key) (s : ℤ) (pq : GridPoint × GridPoint) : ℚ :=
  if parallel (dir e) pq.1 pq.2 ∧ Pools.polar (dir e) pq.1 pq.2=SpecialProjection.label D.n e s then
    kernel D.n D.host D.H (dir e) pq.1 pq.2 else 0

theorem kernel_projection_sum (D : Data) (e : Key) (s : ℤ) :
    kernelProjection D e s =
      (∑ pq ∈ (allowed D.n D.host).toFinset ×ˢ (allowed D.n D.host).toFinset,
        pairProjectionWeight D e s pq) / (D.n:ℚ)^2 := by
  have nd : (allowed D.n D.host).Nodup := (gridRows_nodup D.n 0 D.n).sublist List.filter_sublist
  unfold kernelProjection
  rw [Finset.sum_product]
  simp_rw [List.sum_toFinset _ nd]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [line_eq_allowed]
  unfold pairProjectionWeight
  generalize allowed D.n D.host = xs
  induction xs with
  | nil => simp [sumF]
  | cons q xs ih =>
    by_cases par : parallel (dir e) p q <;> simp [sumF, par] at * <;> exact ih

theorem special_index (n : ℕ) (rp : 1 ≤ PaperScale.R n) (e : Key) :
    ∃ i : SecondGraph.Dir (PaperScale.R n), point (direction (PaperScale.R n) i) = dir e := by
  obtain ⟨v,hv,h⟩ := List.mem_map.mp (dirs_special rp e)
  exact ⟨⟨_,List.idxOf_lt_length_of_mem hv⟩, by simpa [direction, List.get_eq_getElem] using h⟩

/-- The occupancy is computed on the actual restricted reflection pairs;
its inclusive comparison adds only nonnegative fixed-pair contributions. -/
theorem occupancy_le_projection (D : Data) (rp : 1 ≤ PaperScale.R D.n) (hh : 2 < D.H)
    (aa : 0 ≤ D.α) (bb : 0 ≤ D.β) (e : Key) (s : ℤ) :
    D.occupancy (Pools.axis (dir e) (SpecialProjection.label D.n e s)) ≤
      D.α*D.β*kernelProjection D e s := by
  obtain ⟨i,di⟩ := special_index D.n rp e
  let axis := Pools.axis (dir e) (SpecialProjection.label D.n e s)
  let A := reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (PaperScale.R D.n)) axis
  let B := (allowed D.n D.host).toFinset ×ˢ (allowed D.n D.host).toFinset
  let mapPair := fun g : ThirdLayer.Site × ThirdLayer.Site => (point g.1, point g.2)
  have injective : Function.Injective mapPair := by
    intro g h eq
    exact Prod.ext (point_inj (congrArg Prod.fst eq)) (point_inj (congrArg Prod.snd eq))
  have pairData (g : ThirdLayer.Site × ThirdLayer.Site) (hg : g ∈ A) :
      mapPair g ∈ B ∧ g.1 ≠ g.2 ∧
      (point g.1, point g.2) ∈ AxisAssignments.pairs D.n (dir e) (SpecialProjection.label D.n e s) := by
    have pts := (mem_pairs ..).mp hg
    have u := (mem_sites D g.1).mp (List.mem_toFinset.mp pts.1)
    have v := (mem_sites D g.2).mp (List.mem_toFinset.mp pts.2.1)
    have chars := MomentVacancy.pair_character i (SpecialProjection.label D.n e s) (point g.1) (point g.2) u.1 v.1
    rw [di] at chars
    refine ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (List.mem_filter.mpr ⟨u.1,by simpa using u.2⟩),
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨v.1,by simpa using v.2⟩)⟩, pts.2.2.1, chars.mpr ?_⟩
    exact ⟨fun eq => pts.2.2.1 (point_inj eq.symm), pts.2.2.2.2⟩
  have weight (g : ThirdLayer.Site × ThirdLayer.Site) (hg : g ∈ A) :
      D.pairKernel g.1 g.2 = pairProjectionWeight D e s (mapPair g) := by
    have data := pairData g hg
    have real := ReflectionCount.pair_mem data.2.2
    have along : parallel (dir e) (point g.1) (point g.2) := by
      have par := real.2.2.2.1
      unfold parallel at par ⊢
      linarith
    rw [host_pair_kernel D g.1 g.2 real.1]
    rw [HostRegularDensity.special_pair D.n D.host D.H (point g.1) (point g.2)
      (List.mem_toFinset.mpr real.1) (fun eq => data.2.1 (point_inj eq)) e real.2.2.2.1]
    have hp : point g.1 ∈ line D.n D.host (dir e) (point g.1) := by
      apply (mem_line ..).mpr
      exact ⟨real.1, by simp [parallel], ((mem_sites D g.1).mp
        (List.mem_toFinset.mp ((mem_pairs ..).mp hg).1)).2⟩
    have hq : point g.2 ∈ line D.n D.host (dir e) (point g.1) := by
      apply (mem_line ..).mpr
      exact ⟨real.2.1, along, ((mem_sites D g.2).mp
        (List.mem_toFinset.mp ((mem_pairs ..).mp hg).2.1)).2⟩
    rw [host_kernel_symmetric hh hq hp]
    exact (if_pos ⟨along, real.2.2.2.2⟩).symm
  have sub : A.image mapPair ⊆ B := by
    intro p hp
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hp
    exact (pairData g hg).1
  have nn (p : GridPoint × GridPoint) : 0 ≤ pairProjectionWeight D e s p := by
    unfold pairProjectionWeight
    split
    · exact (host_kernel_bounds D.n D.host hh _ _ _).1
    · rfl
  have sum : (∑ g ∈ A, D.pairKernel g.1 g.2) ≤ ∑ p ∈ B, pairProjectionWeight D e s p := by
    calc
      _ = ∑ g ∈ A, pairProjectionWeight D e s (mapPair g) := Finset.sum_congr rfl weight
      _ = ∑ p ∈ A.image mapPair, pairProjectionWeight D e s p :=
        (Finset.sum_image (fun _ _ _ _ eq => injective eq)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => nn p)
  have coef : 0 ≤ (D.α/D.n)*(D.β/D.n) := by positivity
  have bound := mul_le_mul_of_nonneg_left sum coef
  rw [kernel_projection_sum]
  unfold Data.occupancy
  rw [←Finset.mul_sum]
  convert bound using 1
  dsimp only [A,B,axis]
  ring

/-- The actual occupancy table now replaces the inclusive comparison.
This is the per-direction dense-host compensation defect in the paper. -/
theorem actual_projection_excess (D : Data) (np : 0 < D.n) (positive : 0 < D.density)
    (rp : 1 ≤ PaperScale.R D.n) (hh : 2 < D.H)
    (aa : 0 ≤ D.α ∧ D.α ≤ 1) (bb : 0 ≤ D.β ∧ D.β ≤ 1) (e : Key) :
    (∑ s ∈ Finset.range (2*D.n-1), max
      (D.prefactor*D.projected (Pools.axis (dir e) (SpecialProjection.label D.n e s))+
        D.occupancy (Pools.axis (dir e) (SpecialProjection.label D.n e s))-1) 0) / (D.n:ℚ) ≤
      5/D.H+6*D.H/D.n := by
  apply le_trans _ (total_projection_excess D np positive hh aa bb e)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro s _
  apply max_le_max_right 0
  have bound := occupancy_le_projection D rp hh aa.1 bb.1 e s
  linarith

def directionExcess (D : Data) (e : Key) : ℚ :=
  ∑ s ∈ Finset.range (2*D.n-1), max
    (D.prefactor*D.projected (Pools.axis (dir e) (SpecialProjection.label D.n e s))+
      D.occupancy (Pools.axis (dir e) (SpecialProjection.label D.n e s))-1) 0

theorem four_direction_excess (D : Data) (np : 0 < D.n) (positive : 0 < D.density)
    (rp : 1 ≤ PaperScale.R D.n) (hh : 2 < D.H)
    (aa : 0 ≤ D.α ∧ D.α ≤ 1) (bb : 0 ≤ D.β ∧ D.β ≤ 1) :
    (directionExcess D .row + directionExcess D .column +
      directionExcess D .rising + directionExcess D .falling) / (D.n:ℚ) ≤
      20/D.H+24*D.H/D.n := by
  have r := actual_projection_excess D np positive rp hh aa bb .row
  have c := actual_projection_excess D np positive rp hh aa bb .column
  have d := actual_projection_excess D np positive rp hh aa bb .rising
  have a := actual_projection_excess D np positive rp hh aa bb .falling
  change directionExcess D .row / (D.n:ℚ) ≤ _ at r
  change directionExcess D .column / (D.n:ℚ) ≤ _ at c
  change directionExcess D .rising / (D.n:ℚ) ≤ _ at d
  change directionExcess D .falling / (D.n:ℚ) ≤ _ at a
  simp only [add_div]
  exact (add_le_add (add_le_add (add_le_add r c) d) a).trans_eq (by ring)

end
end NoFourCircle.HostThird
