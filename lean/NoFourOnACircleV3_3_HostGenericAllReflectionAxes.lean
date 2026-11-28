import NoFourOnACircleV3_3_HostGenericReflectionAxis
import NoFourOnACircleV3_3_HostGenericCrudeBudget
import NoFourOnACircleV3_2_AllReflectionAxes

/-! # Every resource axis from the statement of the manuscript -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section

export MergedRootLines (lattice_axis_eq)

theorem full_axis_second {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (k : ℕ) (w : Window E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*k≤R n)
    (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs) (p u : Site) (along : aligned b p u=true) (neq : u≠p) :
    let a:=ProbeGraph.axisOf p u
    |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤24*sourceError n E.H k+20000*(E.H:ℝ)^(2000:ℝ)*256^k/(k.factorial:ℝ)+10*(E.H:ℝ)^2600/(n:ℝ):=by
  obtain ⟨i,hs⟩:=List.mem_iff_get.mp hb
  change direction (R n) i=b at hs
  subst b
  dsimp only;rw [lattice_axis_eq i p u neq along]
  exact axis_second_at E law k w load rank i _


/-- The genuine order-zero transfer supplies an order-independent crude bound. -/
theorem axis_second_crude {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (w : Window E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68≤R n) (i : Index (R n)) (z : ℤ) :
    let a:=commonAxis i z
    |(axisMoment E a:ℝ)-(formalMoment E (direction (R n) i) a:ℝ)|≤(E.H:ℝ)^50000 := by
  have bound:=axis_second_at E law 0 w load (by simpa using rank) i z
  dsimp only at bound ⊢
  simp only [Nat.factorial_zero,Nat.cast_one,pow_zero,mul_one,div_one] at bound
  rw [show (2000:ℝ)=(2000:ℕ) by norm_num,Real.rpow_natCast] at bound
  have src : 0≤sourceError n E.H 0:=by unfold sourceError;positivity
  apply bound.trans (le_trans _ (crude_budget n E.positive E.H w.width))
  linarith only [src]

theorem full_axis_second_crude {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (w : Window E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68≤R n) (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs)
    (p u : Site) (along : aligned b p u=true) (neq : u≠p) :
    let a:=ProbeGraph.axisOf p u
    |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤(E.H:ℝ)^50000 := by
  obtain ⟨i,hs⟩:=List.mem_iff_get.mp hb
  change direction (R n) i=b at hs
  subst b
  dsimp only;rw [lattice_axis_eq i p u neq along]
  exact axis_second_crude E law w load rank i _

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
