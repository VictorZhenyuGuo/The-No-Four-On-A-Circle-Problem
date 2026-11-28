import NoFourOnACircleV3_3_HostGenericErrorBudget
import NoFourOnACircleV3_3_HostGenericFirstMoments
import NoFourOnACircleV3_3_HostGenericFrozenLineSecond
import NoFourOnACircleV3_3_HostGenericZeroReadouts
import NoFourOnACircleV3_3_HostGenericAllReflectionAxes

/-! # All physical moments of the normalized host model at every cutoff order

The model in this theorem has prefactor 1/2. On the full square this is the
actual manuscript weight; for a general host its actual weight is 2f times
this normalized model. No rate or discrepancy assumption is a premise. -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable

structure PhysicalMoments {c n host} (E : HostPopulation.Construction c n host) (ε : ℝ) : Prop where
  point : ∀p∈(HostTransfer.modelData E).sites,|(pointMoment E p:ℝ)-((HostTransfer.modelData E).model.reference p .free:ℝ)|≤ε
  lineZero : ∀b∈(HostTransfer.modelData E).model.dirs,∀x (F : LineRecords.Record Site),
    supportedRecord ((HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true)) F → distinctRecord F →
    |(HostMergedRootLines.lineZero E b x F:ℝ)-(((HostTransfer.modelData E).model.recordDensity b x F/(n:ℚ)^recordSize F:ℚ):ℝ)|≤ε/(n:ℝ)^recordSize F
  lineFirst : ∀b∈(HostTransfer.modelData E).model.dirs,∀x (F : LineRecords.Record Site),
    supportedRecord ((HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true)) F → distinctRecord F →
    |(lineFirstMoment E b x F:ℝ)-(((HostTransfer.modelData E).model.recordDensity b x F/(n:ℚ)^recordSize F*(HostTransfer.modelData E).model.lineReference b x F:ℚ):ℝ)|≤ε/(n:ℝ)^recordSize F
  lineSecond : ∀b∈(HostTransfer.modelData E).model.dirs,∀x (F : LineRecords.Record Site),
    supportedRecord ((HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true)) F → distinctRecord F →
    |(frozenMoment E b x F:ℝ)-(frozenPrediction E b x F:ℝ)|≤ε/(n:ℝ)^recordSize F
  axisVacancy : ∀a : Axis,|(vacancyMoment E a:ℝ)-(1-((HostTransfer.modelData E).model.occupancy a:ℝ))|≤ε
  axisFirst : ∀b∈(HostTransfer.modelData E).model.dirs,∀p u : Site,aligned b p u=true→u≠p→
    let a:=ProbeGraph.axisOf p u
    |(axisFirstMoment E a:ℝ)-((((1-(HostTransfer.modelData E).model.occupancy a)*(HostTransfer.modelData E).model.axisReference b a):ℚ):ℝ)|≤ε
  axisSecond : ∀b∈(HostTransfer.modelData E).model.dirs,∀p u : Site,aligned b p u=true→u≠p→
    let a:=ProbeGraph.axisOf p u
    |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤ε

private theorem raw_scalar_bounds (n k : ℕ) (H : ℝ) (hp : 0≤H) :
    7*sourceError n H k≤rawError n H k ∧
    firstError n H k≤rawError n H k ∧
    firstError n H k+2*H^2600/n≤rawError n H k ∧
    3*sourceError n H k+20000*H^(2000:ℝ)*256^k/(k.factorial:ℝ)+5*H^2600/n≤rawError n H k := by
  have src:=source_nonnegative n H k
  have tail : 0≤20000*H^(2000:ℝ)*256^k/(k.factorial:ℝ):=by positivity
  have poly : 0≤H^2600/(n:ℝ):=by positivity
  unfold rawError firstError
  simp only [mul_div_assoc] at tail ⊢
  constructor
  · linarith only [src,tail,poly]
  constructor
  · linarith only [src,tail,poly]
  constructor <;> linarith only [src,tail,poly]

theorem raw_physical_moments {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (k : ℕ) (w : Window E)
    (load : HostThird.LoadWindow (HostTransfer.modelData E)) (rank : 68+4*k≤R n) :
    PhysicalMoments E (rawError n E.H k) := by
  have first:=paper_first_at E law k w load rank
  have bounds:=raw_scalar_bounds n k E.H (by linarith only [w.width])
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp;exact (first.point p hp).trans bounds.2.1
  · intro b hb x F sup valid
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hb
    change direction (R n) i=b at hi
    subst b
    have z:=line_zero_at E _ (records_at E law k w (by omega)) i x F sup valid
    have q:=z.trans (div_le_div_of_nonneg_right bounds.1 (pow_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) _))
    simpa only [Rat.cast_abs,Rat.cast_sub] using q
  · intro b hb x F sup valid
    exact (first.line b hb x F sup valid).trans (div_le_div_of_nonneg_right bounds.2.2.1 (by positivity))
  · intro b hb x F sup valid
    exact (frozen_second_at E law k w load rank b hb x F sup valid).trans
      (div_le_div_of_nonneg_right bounds.2.2.2 (by positivity))
  · intro a
    have src:=source_nonnegative n (E.H:ℝ) k
    exact (vacancy_at E law k w (by omega) a).trans (by linarith only [bounds.1,src])
  · intro b hb p u along ne
    exact (first.axis b hb p u along ne).trans bounds.2.1
  · intro b hb p u along ne
    exact full_axis_second E law k w load rank b hb p u along ne

/-- Uniform in the actual host, source law, and every cutoff order. The
manuscript's 68+3k rank window is a special case. -/
theorem physical_moments_all_orders : ∀ᶠ n : ℕ in atTop,
    ∀c host (E : HostPopulation.Construction c n host),HostPopulation.PatternLaw E→
    Window E→HostThird.LoadWindow (HostTransfer.modelData E)→
    ∀k : ℕ,PhysicalMoments E (momentError n E.H k) := by
  filter_upwards [all_order_transfer] with n transfer
  intro c host E law w load k
  have extend:=transfer (E.H:ℝ) w.width E.bandwidth.1
  have raw:=fun k rank=>raw_physical_moments E law k w load rank
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    have h:=extend 1 (by norm_num) _ (fun j rank=>by simpa only [div_one] using (raw j rank).point p hp) k
    simpa only [div_one] using h
  · intro b hb x F sup valid
    exact extend _ (by positivity) _ (fun j rank=>(raw j rank).lineZero b hb x F sup valid) k
  · intro b hb x F sup valid
    exact extend _ (by positivity) _ (fun j rank=>(raw j rank).lineFirst b hb x F sup valid) k
  · intro b hb x F sup valid
    exact extend _ (by positivity) _ (fun j rank=>(raw j rank).lineSecond b hb x F sup valid) k
  · intro a
    have h:=extend 1 (by norm_num) _ (fun j rank=>by simpa only [div_one] using (raw j rank).axisVacancy a) k
    simpa only [div_one] using h
  · intro b hb p u along ne
    have h:=extend 1 (by norm_num) _ (fun j rank=>by simpa only [div_one] using (raw j rank).axisFirst b hb p u along ne) k
    simpa only [div_one] using h
  · intro b hb p u along ne
    have h:=extend 1 (by norm_num) _ (fun j rank=>by simpa only [div_one] using (raw j rank).axisSecond b hb p u along ne) k
    simpa only [div_one] using h

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
