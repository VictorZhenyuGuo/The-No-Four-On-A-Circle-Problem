import NoFourOnACircleV3_3_HostMovingGeometry

/-! # Unintended coincidences of actual host query axes -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy MomentVacancy
open PaperScale HostFrozenLine RootTestVariance FixedOrder SquareReference LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

theorem charge_cross {r n host p q U V} (P F : @Table r n host p q U V) (z w : Site)
    (pq : p≠q) (sz : sourced F p z) (sw : sourced F q w) (ax : ProbeGraph.axisOf p z=ProbeGraph.axisOf q w)
    (fresh : z∉desired (demands n host p q U V P) ∨w∉desired (demands n host p q U V P)) : charged P F := by
  exact MergedRootLines.charge_cross (ambientTable P) (ambientTable F) z w pq sz sw ax
    (by simpa only [ambient_desired] using fresh)

theorem cross_axis_or_compulsory {c n host} {e f : Chord} {U V} (E : HostPopulation.Construction c n host)
    (P F : @Table (R n) n host e.1 f.1 U V) (reg : ¬Exceptional (inventory (R n)).toFinset e f)
    (pins : desired (demands n host e.1 f.1 U V P)⊆{e.2,f.2}) (z w : Site) (sz : sourced F e.1 z) (sw : sourced F f.1 w)
    (ax : ProbeGraph.axisOf e.1 z=ProbeGraph.axisOf f.1 w) : (z=e.2 ∧ w=f.2) ∨ charged P F :=by
  by_cases forced:z=e.2 ∧ w=f.2
  · exact Or.inl forced
  apply Or.inr;apply charge_cross P F z w (fun h=>reg ⟨false,false,Or.inl h⟩) sz sw ax
  by_contra! both
  have a:=pins both.1;have b:=pins both.2
  simp only [Finset.mem_insert,Finset.mem_singleton] at a b
  obtain ⟨i,si⟩:=sz;obtain ⟨j,sj⟩:=sw
  have zi:= (read_mark E F e.1 i z (by simpa only [ambient_read] using si)).2
  have wj:= (read_mark E F f.1 j w (by simpa only [ambient_read] using sj)).2
  have zf:z≠f.2:=by rintro rfl;exact regular_endpoints reg false true i zi
  have we:w≠e.2:=by rintro rfl;exact regular_endpoints reg true false j ((intercept_iff ..).mp ((intercept_iff ..).mpr wj).symm)
  tauto

theorem cross_frozen_line {r n host p q U V} (P F : @Table r n host p q U V) (M : Finset Site) (b : Index r)
    (along : aligned (direction r b) p q=true) (marks : ∀u∈M,aligned (direction r b) p u=true)
    (reg : ¬TwoLineRoots.bad M p q) (pins : desired (demands n host p q U V P)⊆M)
    (z w : Site) (sz : sourced F p z) (sw : sourced F q w) (ax : ProbeGraph.axisOf p z=ProbeGraph.axisOf q w) : charged P F := by
  exact MergedRootLines.cross_frozen_line (ambientTable P) (ambientTable F) M b along marks reg
    (by simpa only [ambient_desired] using pins) z w sz sw ax

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
