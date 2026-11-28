import NoFourOnACircleV3_3_HostRegularTrialReadout

/-! # Independent per-table readout with no compulsory axis removed -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

theorem all_policy {r n host p q U V} (m : Model) (F : @Table r n host p q U V) (x : Site) (D : List (Index r)) :
    policyProduct m F x D (fun _=>none)=lineResponse m F x D*(((tableAxes F x D).map (fun a=>1-m.occupancy a)).prod):=by
  rw [policy_product];unfold policyAxes tableAxes;simp_rw [unforced_axes]

theorem model_leaf_pull {c n host p q U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p q U V) (T : List (Selector (R n))) (A : List Axis)
    (reg : regularTestAxes F A T) (nd : A.Nodup) :
    signedLeaves F (modelVacancies E) T A=(A.map (fun a=>1-(HostTransfer.modelData E).model.occupancy a)).prod*(T.map (hitValue (HostTransfer.modelData E).model F)).prod:=by
  rw [regular_leaf_value E F T A reg,modelVacancies,HostFrozenLine.Local.modelVacancies,List.prod_toFinset _ nd];congr 2
  exact List.map_congr_left (fun s _=>regular_leaf_slot E F s)

theorem dual_no_shared {c n host p q U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p q U V)
    (D : List (Index (R n))) (T : List (Selector (R n))) :
    let A:=tableAxes F p D++tableAxes F q D
    regularTestAxes F A T→A.Nodup→lineResponse (HostTransfer.modelData E).model F p D*lineResponse (HostTransfer.modelData E).model F q D*signedLeaves F (modelVacancies E) T A=
      policyProduct (HostTransfer.modelData E).model F p D (fun _=>none)*policyProduct (HostTransfer.modelData E).model F q D (fun _=>none)*(T.map (hitValue (HostTransfer.modelData E).model F)).prod:=by
  intro A reg nd
  rw [model_leaf_pull E F T A reg nd,all_policy,all_policy]
  simp only [A,List.map_append,List.prod_append];ring

theorem single_no_shared {c n host p q U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p q U V)
    (D : List (Index (R n))) (T : List (Selector (R n))) :
    let A:=tableAxes F p D
    regularTestAxes F A T→A.Nodup→lineResponse (HostTransfer.modelData E).model F p D*signedLeaves F (modelVacancies E) T A=
      policyProduct (HostTransfer.modelData E).model F p D (fun _=>none)*(T.map (hitValue (HostTransfer.modelData E).model F)).prod:=by
  intro A reg nd;rw [model_leaf_pull E F T A reg nd,all_policy];dsimp only [A];ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
