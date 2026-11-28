import NoFourOnACircleV3_3_HostThirdGeometry
import NoFourOnACircleV3_2_SquareDenominator

/-! # Ordinary reflection density on the actual restricted host -/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.AxisVacancy ThirdLayer.PopulationTransfer ThirdLayer.FixedOrder
open FirstSource FirstDirections FirstLineGraph RootTestGeometry RootTestVariance
open JointPattern.Grid PaperScale SecondGraph HostKernel
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

theorem site_grid (D : Data) {p : ThirdLayer.Site} (hp : p ∈ D.sites) : p ∈ grid D.n := by
  have box := mem_rectanglePoints_iff.mp ((mem_sites D p).mp hp).1
  apply Finset.mem_product.mpr
  constructor
  · exact Finset.mem_image.mpr ⟨p.1.toNat, Finset.mem_range.mpr (by change 0≤p.1 ∧ p.1<D.n ∧ 0≤p.2 ∧ p.2<D.n at box; omega), by
      change 0≤p.1 ∧ p.1<D.n ∧ 0≤p.2 ∧ p.2<D.n at box; omega⟩
  · exact Finset.mem_image.mpr ⟨p.2.toNat, Finset.mem_range.mpr (by change 0≤p.1 ∧ p.1<D.n ∧ 0≤p.2 ∧ p.2<D.n at box; omega), by
      change 0≤p.1 ∧ p.1<D.n ∧ 0≤p.2 ∧ p.2<D.n at box; omega⟩

theorem reflected_subset (D : Data) (a : Axis) :
    reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (R D.n)) a ⊆
      reflectedPairs (grid D.n) (MomentVacancy.heavyB (R D.n)) a := by
  intro e he
  have h := (mem_pairs ..).mp he
  exact (mem_pairs ..).mpr ⟨site_grid D (List.mem_toFinset.mp h.1),
    site_grid D (List.mem_toFinset.mp h.2.1), h.2.2⟩

theorem pair_density_bound (D : Data) (i : SecondGraph.Dir (R D.n)) (s : ℤ) :
    D.model.pairDensity (commonAxis i s) ≤
      ((AxisAssignments.pairs D.n (point (direction (R D.n) i)) s).length:ℚ)/(D.n:ℚ)^2 := by
  have count := Finset.card_le_card (reflected_subset D (commonAxis i s))
  have same := congrArg Finset.card (SquareReference.physical_pairs (n:=D.n) i s)
  have norm : (reflectedPairs (grid D.n) (MomentVacancy.heavyB (R D.n)) (commonAxis i s)).card =
      (AxisAssignments.pairs D.n (point (direction (R D.n) i)) s).length := by
    rw [Finset.card_image_of_injOn] at same
    · simpa only [List.toFinset_card_of_nodup (ReflectionCount.nodup ..)] using same
    · intro x _ y _ xy
      change (point x.1,point x.2)=(point y.1,point y.2) at xy
      exact Prod.ext (point_inj (congrArg Prod.fst xy)) (point_inj (congrArg Prod.snd xy))
  rw [norm] at count
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (sq_nonneg _)

theorem pair_ratio (D : Data) (win : Window D.n) (np : 0 < D.n)
    (i : SecondGraph.Dir (R D.n)) (s : ℤ) :
    D.model.pairDensity (commonAxis i s) ≤ min 1 (8/(height (direction (R D.n) i):ℚ)^2) := by
  let d := direction (R D.n) i
  have member := direction_mem (R D.n) i
  have hr : height d ≤ R D.n := (FirstDirections.mem_box ..).mp (Finset.mem_filter.mp member).1
  have nr : (1:ℝ) ≤ D.n := by exact_mod_cast np
  have bn : B D.n ≤ D.n := by
    exact_mod_cast win.lower.trans (Real.rpow_le_self_of_one_le nr (by norm_num : (1/100000:ℝ) ≤ 1))
  have size : (height d)^2 ≤ D.n := (Nat.pow_le_pow_left hr _).trans
    ((by have := win.rank; omega : (R D.n)^2 ≤ B D.n).trans bn)
  have cap := ReflectionCount.ordinary_capacity (point d) s (Finset.mem_filter.mp member).2.2 size
  exact (pair_density_bound D i s).trans
    ((div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr np : (0:ℚ)<D.n))).mpr cap)

theorem chord_ratio (D : Data) (win : Window D.n) (np : 0 < D.n) (d p u : ThirdLayer.Site)
    (hd : d ∈ inventory (R D.n)) (hp : p ∈ D.sites) (hu : u ∈ D.sites)
    (hne : p≠u) (al : aligned d p u=true) :
    D.model.pairDensity (ProbeGraph.axisOf p u) ≤ min 1 (8/(height d:ℚ)^2) := by
  obtain ⟨i,s,rfl,eq⟩ := SquareReference.axis_along d p u hd (site_grid D hp) (site_grid D hu) hne al
  rw [eq]
  exact pair_ratio D win np i s

def prunedHostLine (D : Data) (d p : ThirdLayer.Site) :=
  (D.model.line d p).filter (fun u => decide (u≠p))

theorem pruned_host_length (D : Data) (d p : ThirdLayer.Site) (hp : p ∈ D.sites)
    (prim : Int.gcd d.1 d.2=1) : (prunedHostLine D d p).length*height d ≤ D.n := by
  have sub : (prunedHostLine D d p).toFinset ⊆ (SquareReference.prunedLine D.n d p).toFinset := by
    intro u hu
    obtain ⟨line, ne⟩ := List.mem_filter.mp (List.mem_toFinset.mp hu)
    obtain ⟨site, along⟩ := List.mem_filter.mp line
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨Finset.mem_toList.mpr (site_grid D site), along⟩, ne⟩)
  have nd : (prunedHostLine D d p).Nodup := (model_line_nodup D d p).filter _
  have full : (SquareReference.prunedLine D.n d p).Nodup := ((grid D.n).nodup_toList.filter _).filter _
  have len := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup full] at len
  exact (Nat.mul_le_mul_right _ len).trans (SquareReference.pruned_length d p (site_grid D hp) prim)

end
end NoFourCircle.HostThird
