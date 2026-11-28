import NoFourOnACircleV3_3_HostCleanPartnerTemplate
import NoFourOnACircleV3_3_HostOuterDirtyTables

/-! # Both compulsory labels in the actual and reference exceptional table sums -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

/-- With the two forced partners and any of the four label choices,
positive table failures cost n⁻³ per ordered regular pair of reflected roots.
Both signed fixed-order integrals are included. -/
theorem regular_partner_excess {c n host} (E : HostPopulation.Construction c n host) (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1)
    (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eh : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fh : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (regular : ¬Exceptional (inventory (R n)).toFinset e f) (U V : Finset (Index (R n)))
    (h : Forced n host e.1 f.1 U V e) (t : Forced n host e.1 f.1 U V f) (x y : Bool)
    (rank : 2*Fintype.card (Slots e.1 f.1 U V)≤R n)
    (Y : Finset (Table n host e.1 f.1 U V)) (mem : ∀F∈Y,tagged h.partner F x ∧ tagged t.partner F y)
    (bad : ∀F∈Y,¬CleanDemands (demands n host e.1 f.1 U V F))
    (T : List (Selector (R n))) (A : Table n host e.1 f.1 U V→List Axis) (v w : Table n host e.1 f.1 U V→ℚ)
    (K : ℚ) (K0 : 0≤K) (av : ∀F∈Y,|v F|≤K) (aw : ∀F∈Y,|w F|≤K) :
    let m:=Fintype.card (Slots e.1 f.1 U V)
    let d:=(SecondGeometry.directions (R n)).card
    ∑F∈Y,(|v F*signedLeaves F (recordVacancy E (demands n host e.1 f.1 U V F)) T (A F)|+
      |w F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|)≤
      (K*2^T.length)*(((m+familyCount m 2 d:ℕ):ℚ)*((actualRate E.H m 2+referenceRate E.H m)/(n:ℚ)^3)) := by
  let P:=partnersTemplate h.partner t.partner x y
  have clean:=clean_partner_template i z e f eh fh regular U V h t x y
  have result:=dirty_outer_budget E ai bi trial P clean rank Y
    (fun F memF=>extends_partners h.partner t.partner x y F (mem F memF).1 (mem F memF).2) bad T A v w K K0 av aw
  have size:=prescribed_partners h.partner t.partner (distinct_partner_slots h t regular) x y
  dsimp only at result
  simpa only [P,size] using result

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
