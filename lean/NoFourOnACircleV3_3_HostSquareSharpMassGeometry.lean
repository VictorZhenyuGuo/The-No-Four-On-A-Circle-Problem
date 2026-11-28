import NoFourOnACircleV3_3_HostGenericSquare
import NoFourOnACircleV3_2_ThirdReferenceMass

/-! The full-host geometric projection is the sharp square projection. -/
namespace NoFourCircle.HostSquareSharpMass
open ThirdLayer ThirdLayer.HostGenericTransfer ThirdLayer.SquareReference
open ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots ThirdLayer.AxisVacancy
open FirstSource FirstDirections RootTestGeometry RootTestVariance
open AxisAssignments AxisAssignments.AllLine PaperScale SpecialRanks JointPattern.Grid
open PaperPattern.Rejection RowConditional
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1400000

private theorem host_ok (n : ℕ) (I : List GridPoint) :
    HostSource.hostOK (squareHost n) (gridOK n (dirs (R n))) I=gridOK n (dirs (R n)) I := by
  by_cases h : gridOK n (dirs (R n)) I=true
  · have inside (p) (hp : p∈I) : p∈squareHost n:=
      ((PaperPattern.as_ok n _ I).mpr h).1 (List.mem_toFinset.mpr hp)
    simp only [HostSource.hostOK,h,Bool.true_and]
    exact List.all_eq_true.mpr (fun p hp=>decide_eq_true (inside p hp))
  · have f : gridOK n (dirs (R n)) I=false:=Bool.eq_false_iff.mpr h
    simp [HostSource.hostOK,f]

/-- Forgetting a redundant full-square mask changes none of the deterministic
parameters. This bridge is used only for the existing geometric estimates. -/
def squareConstruction {c n} (E : HostPopulation.Construction c n (squareHost n)) :
    TwoColourPopulation.Construction c n where
  window:=E.window
  positive:=E.positive
  prior:=E.prior
  μ:=E.μ
  H:=E.H
  σ:=E.σ
  width:=E.width
  bandwidth:=E.bandwidth
  floors:=E.floors
  slack:=E.slack
  minDegree:=E.minDegree
  maxDegree:=E.maxDegree
  firstLaw:=by
    intro I nd small
    simpa only [host_ok] using E.firstLaw I nd small
  support:=fun o ho=>(E.support o ho).2.1

@[simp] theorem square_alpha {c n} (E : HostPopulation.Construction c n (squareHost n)) :
    (squareConstruction E).α=E.α:=rfl
@[simp] theorem square_beta {c n} (E : HostPopulation.Construction c n (squareHost n)) :
    (squareConstruction E).β=E.β:=rfl
@[simp] theorem square_width {c n} (E : HostPopulation.Construction c n (squareHost n)) :
    (squareConstruction E).H=E.H:=rfl

theorem full_line (n : ℕ) (d p : GridPoint) :
    HostKernel.line n (squareHost n) d p=lineSites n d p := by
  unfold HostKernel.line
  apply List.filter_eq_self.mpr
  intro q hq
  exact decide_eq_true (List.mem_toFinset.mpr (List.mem_filter.mp hq).1)

theorem full_kernel (n : ℕ) (H : ℚ) (d p q : GridPoint) :
    HostKernel.kernel n (squareHost n) H d p q=gridKernel n H p d q := by
  simp only [HostKernel.kernel,full_line,HostKernel.rankKernel,gridKernel]

theorem partner_density {c n} (E : HostPopulation.Construction c n (squareHost n)) (d p q : GridPoint) :
    (HostTransfer.modelData E).partnerDensity d p q=partnerDensity (squareConstruction E) d p q := by
  unfold HostThird.Data.partnerDensity partnerDensity
  simp only [HostTransfer.modelData,full_line,full_kernel,square_alpha,square_beta,square_width]
  rfl

theorem sites_finset {c n} (E : HostPopulation.Construction c n (squareHost n)) :
    (HostTransfer.modelData E).sites.toFinset=grid n := by
  ext p
  simpa only [List.mem_toFinset] using square_sites E p

private theorem full_pair_kernel {c n} (E : HostPopulation.Construction c n (squareHost n))
    (u q : Site) (hu : u∈grid n) :
    (HostTransfer.modelData E).pairKernel u q=trueKernel n E.H u q := by
  unfold HostThird.Data.pairKernel trueKernel RegularDensity.pairKernel JointPattern.Grid.rootLines
  simp only [HostTransfer.modelData,full_kernel,List.map_map,Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro e _
  unfold RegularDensity.singleFactor
  congr 1
  apply propext
  exact ((JointPattern.Grid.mem_carrier (l:=⟨point q,e⟩)).trans (and_iff_right (show point u∈JointPattern.Grid.board n from List.mem_toFinset.mpr (grid_point hu)))).symm

theorem occupancy {c n} (E : HostPopulation.Construction c n (squareHost n)) (a : Axis) :
    (HostTransfer.modelData E).occupancy a=(model (squareConstruction E)).occupancy a := by
  change (∑g∈AxisVacancy.reflectedPairs (HostTransfer.modelData E).sites.toFinset
    (MomentVacancy.heavyB (R n)) a,(E.α/n)*(E.β/n)*(HostTransfer.modelData E).pairKernel g.1 g.2)=
      SharedProbe.referenceOccupancy n (MomentVacancy.heavyB (R n)) a E.α E.β (trueKernel n E.H)
  rw [sites_finset]
  unfold SharedProbe.referenceOccupancy
  apply Finset.sum_congr rfl
  intro g hg
  congr 1
  exact full_pair_kernel E g.1 g.2 ((mem_pairs ..).mp hg).1

theorem projected {c n} (E : HostPopulation.Construction c n (squareHost n)) (a : Axis) :
    (HostTransfer.modelData E).projected a=ThirdLayer.SquareReference.projected (squareConstruction E) a := by
  unfold HostThird.Data.projected ThirdLayer.SquareReference.projected
  simp only [HostTransfer.modelData,square_allowed,full_line]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  have pd (d p q : GridPoint) :
      ({n:=n,host:=squareHost n,H:=E.H,α:=E.α,β:=E.β}:HostThird.Data).partnerDensity d p q=partnerDensity (squareConstruction E) d p q:=partner_density E d p q
  simp_rw [pd]
  let f:=fun p : GridPoint=>sumF (lineSites n (dir e) p) (fun q=>
    if Pools.axis (dir e) (Pools.polar (dir e) p q)=a then partnerDensity (squareConstruction E) (dir e) p q else 0)
  change sumF (squarePoints n) f=∑p∈grid n,f (point p)
  have nd:=(gridRows_nodup n 0 n)
  change ((squarePoints n).map f).sum=_
  rw [←List.sum_toFinset _ (show (squarePoints n).Nodup from nd)]
  apply Finset.sum_bij (fun p _=>loc p)
  · intro p hp;exact HostTransfer.loc_in_grid p (List.mem_toFinset.mp hp)
  · intro p _ q _ eq;exact congrArg point eq
  · intro p hp;exact ⟨point p,List.mem_toFinset.mpr (grid_point hp),rfl⟩
  · intro p _;rfl

end
end NoFourCircle.HostSquareSharpMass
