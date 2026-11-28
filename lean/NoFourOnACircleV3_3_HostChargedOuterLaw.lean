import NoFourOnACircleV3_3_HostMovingGeometry


/-! # The complete inverse-side-length error for moving root axes -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine HostFrozenLine.Local
open PopulationTransfer LocalProbeLoss MomentVacancy SquareReference SecondGraph FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The entire moving-axis contribution, including the joint signed vacancy
law and the complete independent table, has no remaining geometric
hypothesis beyond membership in the classified exceptional set. -/
theorem charged_outer_law {c n host} (E : HostPopulation.Construction c n host) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(HostTransfer.modelData E).occupancy a ∧ (HostTransfer.modelData E).occupancy a≤1)
    {p q U V} (P : @Table (R n) n host p q U V) (clean : CleanDemands (demands n host p q U V P))
    (rank : 2*Fintype.card (Slots p q U V)≤R n) (Y : Finset (Table n host p q U V))
    (ext : ∀F∈Y,extendsRecord P F) (bad : ∀F∈Y,charged P F)
    (T : List (Selector (R n))) (A : Table n host p q U V→List Axis) (v w : Table n host p q U V→ℚ) (K : ℚ) (K0 : 0≤K)
    (av : ∀F∈Y,|v F|≤K) (aw : ∀F∈Y,|w F|≤K) :
    let m:=Fintype.card (Slots p q U V);let s:=prescribed (demands n host p q U V P)
    ∑F∈Y,(|v F*signedLeaves F (recordVacancy E (demands n host p q U V F)) T (A F)|+
      |w F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|)≤
      (K*2^T.length)*((m+16*((m+1)^4*(s+2)^4):ℕ):ℚ)*((actualRate E.H m s+referenceRate E.H m)/(n:ℚ)^(s+1)):=by
  intro m s
  let D:=demands n host p q U V P
  let L:=inventoryCells n p q U V (desired D)
  have covered (F) (hF : F∈Y) : ∃C∈L,C.found (desired D) (needed D F):=by
    obtain ⟨holes,addr,anchor,non,anchors,hit⟩:=bad F hF
    rw [ambient_desired] at anchors
    exact inventory_found P F holes addr anchor non anchors hit
  have bnd:=moving_outer_budget E α β trial P clean rank Y ext L covered T A v w K K0 av aw
  have len:=inventory_length n p q U V (desired D)
  rw [demand_size D E.window.positiveR clean] at len
  have pos:=E.width
  have ratio : 0≤(actualRate E.H m s+referenceRate E.H m)/(n:ℚ)^(s+1):=by unfold actualRate referenceRate;positivity
  apply bnd.trans;apply mul_le_mul_of_nonneg_right _ ratio;apply mul_le_mul_of_nonneg_left _ (mul_nonneg K0 (by positivity))
  exact_mod_cast Nat.add_le_add_left len m

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
