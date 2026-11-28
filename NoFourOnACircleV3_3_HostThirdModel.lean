import NoFourOnACircleV3_3_HostRecords
import NoFourOnACircleV3_3_HostCapacity
import NoFourOnACircleV3_2_SquareModel

/-! # The third-layer model on an arbitrary host

The grid and every reflection pair are restricted to the host.  Special
kernels are recomputed on the surviving ranks, while bisectors retain the
original lattice coordinates.  The density prefactor is explicit.
-/
namespace NoFourCircle.HostThird
open ThirdLayer ThirdLayer.AxisVacancy ThirdLayer.PopulationTransfer
open AxisAssignments FirstSource RootTestGeometry RootTestVariance JointPattern.Grid
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

structure Data where
  n : ℕ
  host : Finset GridPoint
  H : ℚ
  α : ℚ
  β : ℚ

def Data.sites (D : Data) : List ThirdLayer.Site :=
  (HostAxisMass.allowed D.n D.host).map loc

def Data.density (D : Data) : ℚ :=
  ((HostAxisMass.allowed D.n D.host).length : ℚ) / (D.n : ℚ)^2

def Data.prefactor (D : Data) : ℚ := densePrefactor D.density

def Data.pairKernel (D : Data) (u q : ThirdLayer.Site) : ℚ :=
  (([.row, .column, .rising, .falling] : List Dir).map (fun e =>
    if parallel (dir e) (point q) (point u) then
      HostKernel.kernel D.n D.host D.H (dir e) (point q) (point u) else 1)).prod

def Data.partnerDensity (D : Data) (d p q : GridPoint) : ℚ :=
  let L := HostKernel.line D.n D.host d p
  let frac := (L.length : ℚ) / D.n
  let K := HostKernel.kernel D.n D.host D.H d p q
  let J := sumF L (fun v =>
    HostKernel.kernel D.n D.host D.H d p v *
    HostKernel.kernel D.n D.host D.H d v q) / (L.length : ℚ)
  (D.α + D.β - D.α * D.β * frac) * K + D.α * D.β * frac * J

def Data.projected (D : Data) (a : Axis) : ℚ :=
  (([.row, .column, .rising, .falling] : List Dir).map (fun e =>
    sumF (HostAxisMass.allowed D.n D.host) (fun p =>
      sumF (HostKernel.line D.n D.host (dir e) p) (fun q =>
        if PaperPattern.Rejection.Pools.axis (dir e) (PaperPattern.Rejection.Pools.polar (dir e) p q) = a then
          D.partnerDensity (dir e) p q else 0)))).sum / (D.n : ℚ)^2

def Data.occupancy (D : Data) (a : Axis) : ℚ :=
  ∑ g ∈ reflectedPairs D.sites.toFinset (MomentVacancy.heavyB (PaperScale.R D.n)) a,
    (D.α / D.n) * (D.β / D.n) * D.pairKernel g.1 g.2

def Data.model (D : Data) : Model :=
  { n := D.n, grid := D.sites, dirs := FirstDirections.inventory (PaperScale.R D.n),
    first := D.α, second := D.β,
    kernel := fun d p q => HostKernel.kernel D.n D.host D.H (point d) (point p) (point q),
    pairDensity := fun a => ((reflectedPairs D.sites.toFinset
      (MomentVacancy.heavyB (PaperScale.R D.n)) a).card : ℚ) / (D.n : ℚ)^2,
    occupancy := D.occupancy,
    compensate := fun a => 1 / denseCapDen D.prefactor (D.occupancy a) (D.projected a) }

/-- The square infrastructure stores prefactor 1/2.  Multiplication by
2f changes precisely that prefactor and leaves every response unchanged. -/
def Data.raw (D : Data) (S T : List ThirdLayer.Site) (p : ThirdLayer.Site) : ℚ :=
  2 * D.prefactor * D.model.raw S T p

def Data.reference (D : Data) (p : ThirdLayer.Site) (policy : Policy) : ℚ :=
  2 * D.prefactor * D.model.reference p policy

def Data.actual (D : Data) (S T : List ThirdLayer.Site) (p : ThirdLayer.Site) : ℚ :=
  weight D.model.heavy S T (D.raw S T) p

theorem raw_prefactor (D : Data) (S T : List ThirdLayer.Site) (p : ThirdLayer.Site) :
    D.raw S T p = D.prefactor * Nibble.product
      (D.model.dirs.map (fun d => D.model.response d p (actualRecord d p S T) false none)) /
        D.model.G p := by
  unfold Data.raw Model.raw
  ring

theorem density_eq (D : Data) (inside : ∀ p ∈ D.host, p ∈ squarePoints D.n) :
    D.density = (D.host.card : ℚ) / (D.n : ℚ)^2 := by
  rw [Data.density, HostAxisMass.allowed_length D.n D.host inside]

theorem prefactor_and_mass (D : Data) (positive : 0 < D.density) (bounded : D.density ≤ 1) :
    (1/2 : ℚ) ≤ D.prefactor ∧ D.prefactor ≤ 1 ∧
      (2 + D.prefactor) * D.density = min (3 * D.density) (1 + 3 * D.density / 2) :=
  dense_prefactor_and_mass D.density positive bounded

theorem compensation_bounds (D : Data) (positive : 0 < D.density) (bounded : D.density ≤ 1)
    (a : Axis) (nonnegative : 0 ≤ D.occupancy a) (vacant : D.occupancy a ≤ 1)
    (dominates : D.occupancy a ≤ D.projected a) :
    0 < D.model.compensate a ∧ D.model.compensate a ≤ 3 ∧
      0 ≤ (1 - D.occupancy a) * D.model.compensate a ∧
      (1 - D.occupancy a) * D.model.compensate a ≤ 1 ∧
      D.model.compensate a * (D.prefactor * D.projected a) ≤ 1 :=
  (dense_vacancy_cap D.prefactor (D.occupancy a) (D.projected a)
    (prefactor_and_mass D positive bounded).1 nonnegative vacant dominates).2

@[simp] theorem mem_sites (D : Data) (p : ThirdLayer.Site) :
    p ∈ D.sites ↔ point p ∈ squarePoints D.n ∧ point p ∈ D.host := by
  simp only [Data.sites, HostAxisMass.allowed, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨q, ⟨board, allowed⟩, eq⟩
    subst p
    exact ⟨board, allowed⟩
  · rintro ⟨board, allowed⟩
    exact ⟨point p, ⟨board, allowed⟩, rfl⟩

theorem sites_nodup (D : Data) : D.sites.Nodup := by
  apply List.Nodup.map
  · intro p q eq
    cases p; cases q
    simpa only [loc, Prod.mk.injEq, GridPoint.mk.injEq] using eq
  · exact (gridRows_nodup D.n 0 D.n).sublist List.filter_sublist

theorem model_line (D : Data) (d p : ThirdLayer.Site) :
    D.model.line d p = (HostKernel.line D.n D.host (point d) (point p)).map loc := by
  unfold Model.line Data.model Data.sites HostAxisMass.allowed HostKernel.line lineSites
  simp only [List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro q _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply, aligned]
  change (d.1 * (q.y - p.2) = d.2 * (q.x - p.1) ∧ q ∈ D.host) ↔
    (q ∈ D.host ∧ parallel (point d) (point p) q)
  simp only [parallel, point]
  tauto

end
end NoFourCircle.HostThird
