import NoFourOnACircleV3_3_HostTrialAxisWitnesses
import NoFourOnACircleV3_3_HostSameRootTrials
import NoFourOnACircleV3_2_OriginalSelectors

/-! # Recovering the unique ticket of every unforced trial axis -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy MomentVacancy
open PaperScale HostFrozenLine TwoColourPopulation RootTestVariance FixedOrder SquareReference LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable
export MergedRootLines (ticket)

def ownTicket {r} (e f : Chord) (own : Index r) (u v : Bool) (s : Selector r) :=
  s.i=own ∧ ((s.root=e.1 ∧ s.label=u) ∨ (s.root=f.1 ∧ s.label=v))

theorem selected_point {r n host p q U V} (F : @Table r n host p q U V) (s : Selector r) {a : Axis} (ha : a∈selectedAxes F s) :
    ∃z,z≠s.root ∧ hasSite s.label (readLine F s.root s.i) z ∧ ProbeGraph.axisOf s.root z=a :=by
  obtain ⟨z,h,e⟩:=List.mem_map.mp ha;obtain ⟨hit,diff⟩:=List.mem_filter.mp h
  exact ⟨z,of_decide_eq_true diff,Option.mem_toList.mp hit,e⟩

theorem ticket_rigidity {c n host} {e f : Chord} {U V} (E : HostPopulation.Construction c n host)
    (h : @Forced (R n) n host e.1 f.1 U V e) (l : Forced n host e.1 f.1 U V f) (own : l.i=h.i)
    (P F : @Table (R n) n host e.1 f.1 U V) (reg : ¬Exceptional (inventory (R n)).toFinset e f)
    (pins : desired (demands n host e.1 f.1 U V P)⊆{e.2,f.2}) (clean : regular (demands n host e.1 f.1 U V P) F) (safe : ¬charged P F)
    (u v : Bool) (hu : tagged h.partner F u) (hv : tagged l.partner F v) (s t : Selector (R n))
    (sR : s.root=e.1 ∨ s.root=f.1) (tR : t.root=e.1 ∨ t.root=f.1)
    {a : Axis} (sa : a∈selectedAxes F s) (ta : a∈selectedAxes F t) :
    ticket s=ticket t ∨ (ownTicket e f h.i u v s ∧ ownTicket e f h.i u v t) :=by
  obtain ⟨z,nz,sz,zax⟩:=selected_point F s sa;obtain ⟨w,nw,tw,wax⟩:=selected_point F t ta
  have ax:=zax.trans wax.symm
  have same (eq : s.root=t.root) : ticket s=ticket t :=by
    rw [←eq] at ax tw
    have g:=same_root_trials E P F s.root z w s.i t.i s.label t.label nz sz tw ax
    exact Prod.ext (congrArg₂ (key (r:=R n)) eq g.2.1) (g.2.2.resolve_right (not_not_intro clean))
  by_cases joint:s.root=t.root
  · exact Or.inl (same joint)
  apply Or.inr
  have cross (s t : Selector (R n)) (z w : Site) (sr : s.root=e.1) (tr : t.root=f.1)
      (nz : z≠s.root) (nw : w≠t.root)
      (sz : hasSite s.label (readLine F s.root s.i) z) (tw : hasSite t.label (readLine F t.root t.i) w)
      (ax : ProbeGraph.axisOf s.root z=ProbeGraph.axisOf t.root w) :
      ownTicket e f h.i u v s ∧ ownTicket e f h.i u v t :=by
    rw [sr] at nz sz ax;rw [tr] at nw tw ax
    obtain ⟨rfl,rfl⟩:=(cross_axis_or_compulsory E P F reg pins z w ⟨_,by simpa only [ambient_read] using hasSite_mem sz⟩ ⟨_,by simpa only [ambient_read] using hasSite_mem tw⟩ ax).resolve_right safe
    have left:=same_root_trials E P F e.1 e.2 e.2 s.i h.i s.label u nz sz (tag_read h.partner F u hu) rfl
    have right:=same_root_trials E P F f.1 f.2 f.2 t.i l.i t.label v nw tw (tag_read l.partner F v hv) rfl
    exact ⟨⟨left.2.1,Or.inl ⟨sr,left.2.2.resolve_right (not_not_intro clean)⟩⟩,
      ⟨right.2.1.trans own,Or.inr ⟨tr,right.2.2.resolve_right (not_not_intro clean)⟩⟩⟩
  rcases sR with se|sf <;> rcases tR with te|tf
  · exact (joint (se.trans te.symm)).elim
  · exact cross s t z w se tf nz nw sz tw ax
  · exact (cross t s w z te sf nw nz tw sz ax.symm).symm
  · exact (joint (sf.trans tf.symm)).elim

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
