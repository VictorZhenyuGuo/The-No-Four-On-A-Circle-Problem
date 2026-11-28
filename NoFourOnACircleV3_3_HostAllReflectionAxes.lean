import NoFourOnACircleV3_3_HostReflectionAxis
import NoFourOnACircleV3_2_AllReflectionAxes

/-! # Every resource axis from the statement of the manuscript -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section

export MergedRootLines (lattice_axis_eq)

theorem full_axis_second {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*truncationOrder n≤R n) (omissions : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs) (p u : Site) (along : aligned b p u=true) (neq : u≠p) :
    let a:=ProbeGraph.axisOf p u
    |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤(realWidth c n)^(-20:ℝ):=by
  obtain ⟨i,hs⟩:=List.mem_iff_get.mp hb
  change direction (R n) i=b at hs
  subst b
  dsimp only;rw [lattice_axis_eq i p u neq along]
  exact axis_second_at E law w load rank omissions i _

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
