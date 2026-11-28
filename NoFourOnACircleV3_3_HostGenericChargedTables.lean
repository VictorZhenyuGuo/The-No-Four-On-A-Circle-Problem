import NoFourOnACircleV3_3_HostGenericMovingTables
import NoFourOnACircleV3_3_HostMovingGeometry


/-! # The classified moving geometry at the manuscript bandwidth -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

theorem paper_charged_outer_at {c n host p q U V} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (k : ℕ) (window : Window E) (dim0 : 68+4*k≤R n)
    (P : @Table (R n) n host p q U V) (clean : CleanDemands (demands n host p q U V P)) (Y : Finset (Table n host p q U V))
    (extend : ∀F∈Y,extendsRecord P F) (A : Table n host p q U V→List Axis)
    (T : List (Selector (R n))) (ord : T.length≤k)
    (inGrid : ∀s∈T,s.root∈grid n) (covered : ∀s∈T,key s.root s.i∈merged p q U V)
    (i0 : Index (R n)) (axes : ∀F∈Y,∀a∈A F,physicalAxis n a)
    (Q : ℕ) (count : ∀F∈Y,(A F).length+T.length≤Q)
    (rank : 2*Fintype.card (Slots p q U V)+2*Q≤68+4*k)
    (bad : ∀F∈Y,¬goodLeaves F T (A F)→charged P F)
    (w : Table n host p q U V→ℚ) (cap : ∀F∈Y,|w F|≤MergedRootLines.outerRootCap E.H) :
    let r:=demands n host p q U V
    let d:=(SecondGeometry.directions (R n)).card
    MergedRootLines.selectionCount (k) d*((|∑F∈Y,w F*(signedLeaves F (recordVacancy E (r F)) T (A F)-
      tableLaw E F*signedLeaves F (HostMergedRootLines.modelVacancies E) T (A F))|:ℚ):ℝ)≤
      sourceError n E.H k/(n:ℝ)^prescribed (r P) :=by
  let D:=demands n host p q U V P
  let L:=inventoryCells n p q U V (desired D)
  have len:=inventory_length n p q U V (desired D)
  rw [demand_size D E.window.positiveR clean] at len
  have witness (F) (h : F∈Y) (broken : ¬goodLeaves F T (A F)) :
      ∃C∈L,C.found (desired D) (needed D F):=by
    obtain ⟨holes,addr,anchor,non,anchors,hit⟩:=bad F h broken
    rw [ambient_desired] at anchors
    exact inventory_found P F holes addr anchor non anchors hit
  exact paper_moving_outer_at E law k window dim0 P clean Y extend A T ord inGrid covered i0 axes Q count rank L witness
    (by simpa only [Nat.mul_assoc] using len) w cap

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
