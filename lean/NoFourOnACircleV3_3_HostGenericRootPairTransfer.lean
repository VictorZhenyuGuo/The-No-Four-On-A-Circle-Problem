import NoFourOnACircleV3_3_HostMovingGeometry
import NoFourOnACircleV3_3_HostGenericChargedTables

/-! # The complete-table comparison at the manuscript bandwidth for actual root families -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy HostFrozenLine PopulationTransfer
open PaperScale HostFrozenLine.Local MomentVacancy TwoColourPopulation SquareReference FixedOrder LocalProbeLoss SecondGraph BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

theorem complete_root_pair_transfer {c n host p q U V} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (k : ℕ) (window : Window E) (dim0 : 68+4*k≤R n)
    (b : Direction) (pg : p∈grid n) (qg : q∈grid n)
    (left : ∀i∈indexes (R n) (keepForced b),i∈U) (right : ∀i∈indexes (R n) (keepForced b),i∈V)
    (P : Table n host p q U V) (clean : CleanDemands (demands n host p q U V P)) (size : prescribed (demands n host p q U V P)≤2)
    (Y : Finset (Table n host p q U V)) (extend : ∀F∈Y,extendsRecord P F)
    (A : Table n host p q U V→List Axis) (base : ∀F∈Y,∀a∈A F,query F a)
    (T : List (Selector (R n))) (ord : T.length≤k) (roots : ∀s∈T,s.root=p ∨s.root=q)
    (covered : ∀s∈T,key s.root s.i∈merged p q U V) (i0 : Index (R n))
    (axes : ∀F∈Y,∀a∈A F,physicalAxis n a) (Q : ℕ) (count : ∀F∈Y,(A F).length+T.length≤Q)
    (rank : 2*Fintype.card (Slots p q U V)+2*Q≤68+4*k)
    (w : Table n host p q U V→ℚ) (cap : ∀F∈Y,|w F|≤MergedRootLines.outerRootCap E.H) :
    let r:=demands n host p q U V;let d:=(SecondGeometry.directions (R n)).card
    MergedRootLines.selectionCount (k) d*((|∑F∈Y,w F*(signedLeaves F (recordVacancy E (r F)) T (A F)-
      tableLaw E F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F))|:ℚ):ℝ)≤
      sourceError n E.H k/(n:ℝ)^prescribed (r P) :=by
  have dim:=demand_size (demands n host p q U V P) E.window.positiveR clean
  have gridOk s (hs : s∈T) : s.root∈grid n:= (roots s hs).elim (fun h=>h.symm ▸pg) (fun h=>h.symm ▸qg)
  apply paper_charged_outer_at E law k window dim0 P clean Y extend A T ord gridOk covered i0 axes Q count rank _ w cap
  intro F hF bad
  by_contra no
  apply bad
  intro cleanF C hc
  exact (clean_leaf_dichotomy rfl E.window.positiveR b P F pg qg left right cleanF (dim.le.trans size)
    T roots (A F) (base F hF) C hc).resolve_right no


end
end NoFourCircle.ThirdLayer.HostGenericTransfer
