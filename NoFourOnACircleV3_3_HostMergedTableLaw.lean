import NoFourOnACircleV3_3_HostTablePartnerMass
import NoFourOnACircleV3_3_HostTableBounds
import NoFourOnACircleV3_3_HostCleanModelComparison

/-! # The normalized independent law on the actual merged host carriers -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
set_option maxHeartbeats 400000
attribute [local instance] Classical.propDecidable

def tableLaw {c n host} (E : HostPopulation.Construction c n host) {p q U V}
    (F : @Table (R n) n host p q U V) : ℚ :=
  ∏k,independent (demands n host p q U V F k) E.α E.β E.H

def pinsHold {r n host p q U V} (D F : @Table r n host p q U V) :=
  ∀k,slotConstraint (D k).1 (D k).2 (F k).1 (F k).2

abbrev modelVacancies {c n host} (E : HostPopulation.Construction c n host) (A : Finset Axis) :=
  HostFrozenLine.Local.modelVacancies E A

theorem rectangle_mass {c n host} (E : HostPopulation.Construction c n host) {p q U V}
    (D : @Table (R n) n host p q U V) :
    (∑F : Table n host p q U V,if pinsHold D F then tableLaw E F else 0)=
      ∏k,HostFrozenLine.atom E.α E.β E.H (D k).1 (D k).2 :=
by
  let w (k : Slots p q U V) (u : Option (carrier n host p q U k.val)×Option (carrier n host p q U k.val)) :=
    if slotConstraint (D k).1 (D k).2 u.1 u.2 then independent (atLine (direction (R n) k.val.1) (pivot p q U k.val) u.1 u.2) E.α E.β E.H else 0
  have mask (F) : (if pinsHold D F then tableLaw E F else 0)=∏k,w k (F k) := by
    by_cases h:pinsHold D F
    · rw [if_pos h];apply Finset.prod_congr rfl;intro k _;exact (if_pos (h k)).symm
    · rw [if_neg h];apply Eq.symm;unfold pinsHold at h;push_neg at h;obtain ⟨k,h⟩:=h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg h)
  simp_rw [mask,←Fintype.prod_sum]
  apply Finset.prod_congr rfl;intro k _;rw [Fintype.sum_prod_type]
  exact HostFrozenLine.positive_rectangle _ _ E.α E.β E.H E.width (D k).1 (D k).2

theorem formal_entry_upper {c n host} (E : HostPopulation.Construction c n host)
    (aa : 0≤E.α ∧ E.α≤1) (bb : 0≤E.β ∧ E.β≤1) (i : Index (R n)) (p : Site)
    (x y : Option (line n host (point (direction (R n) i)) (point p))) :
    0≤HostFrozenLine.atom E.α E.β E.H x y ∧
      HostFrozenLine.atom E.α E.β E.H x y≤(E.H/(n:ℚ))^(size x y) :=
  HostFrozenLine.formal_entry_upper E aa bb _ _ x y

theorem rectangle_upper {c n host} (E : HostPopulation.Construction c n host)
    (aa : 0≤E.α ∧ E.α≤1) (bb : 0≤E.β ∧ E.β≤1) {p q U V}
    (D : @Table (R n) n host p q U V) :
    (∑F : Table n host p q U V,if pinsHold D F then tableLaw E F else 0)≤
      (E.H/(n:ℚ))^(∑k,size (D k).1 (D k).2) :=
by
  rw [rectangle_mass,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun k _=>(formal_entry_upper E aa bb k.val.1 (pivot p q U k.val) (D k).1 (D k).2).1)
    (fun k _=>(formal_entry_upper E aa bb k.val.1 (pivot p q U k.val) (D k).1 (D k).2).2)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
