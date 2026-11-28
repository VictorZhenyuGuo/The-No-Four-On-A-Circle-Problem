import NoFourOnACircleV3_2_RegularTrialReadout

/-! # Independent per-table readout with no compulsory axis removed -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

theorem all_policy {r n p q U V} (m : Model) (F : @Table r n p q U V) (x : Site) (D : List (Index r)) :
    policyProduct m F x D (fun _=>none)=lineResponse m F x D*(((tableAxes F x D).map (fun a=>1-m.occupancy a)).prod):=by
  rw [policy_product];unfold policyAxes tableAxes;simp_rw [unforced_axes]

theorem model_leaf_pull {c n p q U V} (E : Construction c n) (F : @Table (R n) n p q U V) (T : List (Selector (R n))) (A : List Axis)
    (reg : regularTestAxes F A T) (nd : A.Nodup) :
    signedLeaves F (modelVacancies E) T A=(A.map (fun a=>1-(model E).occupancy a)).prod*(T.map (hitValue (model E) F)).prod:=by
  rw [regular_leaf_value E F T A reg,modelVacancies,List.prod_toFinset _ nd];congr 2
  exact List.map_congr_left (fun s _=>regular_leaf_slot E F s)

theorem dual_no_shared {c n p q U V} (E : Construction c n) (F : @Table (R n) n p q U V)
    (D : List (Index (R n))) (T : List (Selector (R n))) :
    let A:=tableAxes F p D++tableAxes F q D
    regularTestAxes F A T→A.Nodup→lineResponse (model E) F p D*lineResponse (model E) F q D*signedLeaves F (modelVacancies E) T A=
      policyProduct (model E) F p D (fun _=>none)*policyProduct (model E) F q D (fun _=>none)*(T.map (hitValue (model E) F)).prod:=by
  intro A reg nd
  rw [model_leaf_pull E F T A reg nd,all_policy,all_policy]
  simp only [A,List.map_append,List.prod_append];ring

theorem single_no_shared {c n p q U V} (E : Construction c n) (F : @Table (R n) n p q U V)
    (D : List (Index (R n))) (T : List (Selector (R n))) :
    let A:=tableAxes F p D
    regularTestAxes F A T→A.Nodup→lineResponse (model E) F p D*signedLeaves F (modelVacancies E) T A=
      policyProduct (model E) F p D (fun _=>none)*(T.map (hitValue (model E) F)).prod:=by
  intro A reg nd;rw [model_leaf_pull E F T A reg nd,all_policy];dsimp only [A];ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
