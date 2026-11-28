import NoFourOnACircleV3_3_HostGenericPhysicalMoments

/-! # Literal zeroth, first and second moment formulations -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def lineReadout {c n host} (E : HostPopulation.Construction c n host)
    (b : Direction) (x : Site) (F : LineRecords.Record Site) (j : ℕ) : ℚ :=
  let m:=(HostTransfer.modelData E).model
  ∑o∈HostTransfer.atoms E,E.population.mass o*
    (if actualRecord b x (HostTransfer.first E o) (HostTransfer.second E o)=F then
      (FractionalClipping.total (m.line b x) (m.actual (HostTransfer.first E o) (HostTransfer.second E o))/(n:ℚ))^j else 0)

def axisReadout {c n host} (E : HostPopulation.Construction c n host)
    (a : Axis) (j : ℕ) : ℚ :=
  let m:=(HostTransfer.modelData E).model
  ∑o∈HostTransfer.atoms E,E.population.mass o*
    (axisLoad m.heavy (HostTransfer.first E o) (HostTransfer.second E o)
      m.grid (m.raw (HostTransfer.first E o) (HostTransfer.second E o)) a/(n:ℚ))^j

theorem PhysicalMoments.line {c n host} {E : HostPopulation.Construction c n host} {ε : ℝ}
    (h : PhysicalMoments E ε) (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs)
    (x : Site) (F : LineRecords.Record Site)
    (sup : supportedRecord ((HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true)) F)
    (valid : distinctRecord F) (j : ℕ) (hj : j≤2) :
    |(lineReadout E b x F j:ℝ)-(((HostTransfer.modelData E).model.recordDensity b x F/(n:ℚ)^recordSize F*((HostTransfer.modelData E).model.lineReference b x F)^j:ℚ):ℝ)|≤
      ε/(n:ℝ)^recordSize F := by
  interval_cases j
  · simpa only [lineReadout,pow_zero,mul_one] using h.lineZero b hb x F sup valid
  · simpa only [lineReadout,pow_one] using h.lineFirst b hb x F sup valid
  · exact h.lineSecond b hb x F sup valid

theorem PhysicalMoments.axis {c n host} {E : HostPopulation.Construction c n host} {ε : ℝ}
    (h : PhysicalMoments E ε) (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs)
    (p u : Site) (along : aligned b p u=true) (ne : u≠p) (j : ℕ) (lo : 1≤j) (hi : j≤2) :
    let a:=ProbeGraph.axisOf p u
    |(axisReadout E a j:ℝ)-(((1-(HostTransfer.modelData E).model.occupancy a)*((HostTransfer.modelData E).model.axisReference b a)^j:ℚ):ℝ)|≤ε := by
  interval_cases j
  · simpa only [axisReadout,pow_one] using h.axisFirst b hb p u along ne
  · exact h.axisSecond b hb p u along ne

/-- The literal rank-3k range follows from the uniform all-order estimate. -/
theorem paper_physical_moments : ∀ᶠ n : ℕ in atTop,
    ∀c host (E : HostPopulation.Construction c n host),HostPopulation.PatternLaw E→
    Window E→HostThird.LoadWindow (HostTransfer.modelData E)→
    ∀k : ℕ,1≤k→68+3*k≤R n→PhysicalMoments E (momentError n E.H k) := by
  filter_upwards [physical_moments_all_orders] with n transfer
  intro c host E law w load k _ _
  exact transfer c host E law w load k

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
