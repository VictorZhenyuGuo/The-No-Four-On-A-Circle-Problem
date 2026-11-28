import NoFourOnACircleV3_3_HostCleanTrialConditions
import NoFourOnACircleV3_3_HostCleanPartnerTemplate

/-! # All regularity inputs for the signed leaf and the shared vacancy, on the manuscript's table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine HostFrozenLine.Local
open PopulationTransfer LocalProbeLoss MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem compulsory_axis_mem {r n host p q U V} (F : @Table r n host p q U V) (h : @Hook r n host p q U V) (x : Bool)
    (hit : tagged h F x) (non : h.mark≠h.root) :
    ProbeGraph.axisOf h.root h.mark∈selectedAxes F ⟨h.root,h.i,x⟩ :=by
  apply List.mem_map.mpr
  exact ⟨h.mark,List.mem_filter.mpr ⟨Option.mem_toList.mpr (tag_read h F x hit),decide_eq_true non⟩,rfl⟩

theorem paper_trial_conditions {c n host} {e f : Chord} {U V} (E : HostPopulation.Construction c n host)
    (h : @Forced (R n) n host e.1 f.1 U V e) (l : Forced n host e.1 f.1 U V f)
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) (own : l.i=h.i) (ne : e.2≠e.1)
    (u v : Bool) (F : Table n host e.1 f.1 U V) (hu : tagged h.partner F u) (hv : tagged l.partner F v)
    (clean : CleanDemands (demands n host e.1 f.1 U V F)) (safe : ¬charged (partnersTemplate h.partner l.partner u v) F)
    (T : List (Selector (R n))) (sub : T.Sublist (MergedRootLines.allSelectors (R n) e f (direction (R n) h.i))) :
    let D:=indexes (R n) (keepForced (direction (R n) h.i))
    let L:=policyAxes F e.1 D (compulsory h.i u)++policyAxes F f.1 D (compulsory l.i v)
    regularTestAxes F (tableAxes F e.1 D++tableAxes F f.1 D) T ∧ L.Nodup ∧ ProbeGraph.axisOf e.1 e.2∉L :=by
  intro D L
  let P:=partnersTemplate h.partner l.partner u v
  let demand:=demands n host e.1 f.1 U V F
  have geometric : regular demand F:=by by_contra bad;exact clean.positiveMarks (irregular_witness demand F E.window.positiveR bad)
  have pins : desired (demands n host e.1 f.1 U V P)⊆{e.2,f.2}:=desired_partners h.partner l.partner u v
  have law : TicketLaw F h.i u v:=by
    intro s t sr tr a asel bsel
    exact ticket_rigidity E h l own P F reg pins geometric safe u v hu hv s t sr tr asel bsel
  obtain ⟨nd,roots,ord⟩:=MergedRootLines.ordinary_subset reg _ T sub
  have keepped:=retained_axis_conditions F h.i u v reg law D ((List.nodup_finRange _).filter _)
    (ProbeGraph.axisOf e.1 e.2) (compulsory_axis_mem F h.partner u hu ne)
  rw [show L=policyAxes F e.1 D (compulsory h.i u)++policyAxes F f.1 D (compulsory h.i v) by dsimp only [L];rw [own]]
  exact ⟨disjoint_ordinary_tests F h.i u v law T nd roots ord,keepped⟩

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
