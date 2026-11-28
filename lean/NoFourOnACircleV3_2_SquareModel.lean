import NoFourOnACircleV3_2_PhysicalLeading
import NoFourOnACircleV3_2_WeightedPairIdentity
import NoFourOnACircleV3_2_FourSiteRate

/-! # The actual square, the special projection and the third-layer weight -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale
open AxisAssignments AxisAssignments.AllLine FirstDirections FirstSource RootTestGeometry RootTestVariance RowConditional
open JointPattern.Grid PaperPattern.Rejection FixedOrder
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Prescribing a partner in a special direction and averaging the other
label gives T_N on the square-grid line through p. This formula permits p=q
in the projection table, as in Section 4. -/
def partnerDensity {c n} (E : Construction c n) (d p q : GridPoint) : ℚ :=
  let L:=lineSites n d p
  let frac:=(L.length:ℚ)/n
  let K:=gridKernel n E.H p d q
  let J:=(L.map (fun v=>gridKernel n E.H p d v*gridKernel n E.H v d q)).sum/(L.length:ℚ)
  (E.α+E.β-E.α*E.β*frac)*K+E.α*E.β*frac*J

/-- Each ordered pair on its special line uses the bisector defined by
the primitive normal and the sum of the endpoint coordinates. This also
attaches the fixed pairs to the correct bisector. -/
def projected {c n} (E : Construction c n) (a : Axis) : ℚ :=
  let dirs : List JointPattern.Grid.Dir:=[.row,.column,.rising,.falling]
  (dirs.map (fun e=>
    let d:=dir e
    ∑p∈grid n,((lineSites n d (point p)).map (fun q=>
      if Pools.axis d (Pools.polar d (point p) q)=a then partnerDensity E d (point p) q else 0)).sum)).sum/(n:ℚ)^2

def model {c n} (E : Construction c n) : Model :=
  let h:=MomentVacancy.heavyB (R n)
  let occ:=fun a=>SharedProbe.referenceOccupancy n h a E.α E.β (trueKernel n E.H)
  { n:=n, grid:=(grid n).toList, dirs:=inventory (R n), first:=E.α, second:=E.β,
    kernel:=fun d p q=>gridKernel n E.H (point p) (point d) (point q),
    pairDensity:=fun a=>((reflectedPairs (grid n) h a).card:ℚ)/(n:ℚ)^2,
    occupancy:=occ, compensate:=fun a=>1/max (1-occ a) (projected E a/2) }

/-- The full square's weighted axis degree squared, with both compulsory
labels and the physical axis table, has the exact cylinder expansion. -/
theorem square_weighted_identity {c n} (E : Construction c n) (a : Axis) :
    let T:=asExperiment E
    let m:=model E
    let A:=reflectedPairs (grid n) m.heavy a
    (∑j∈T.atoms,T.law.mass j*(axisLoad m.heavy (T.first j) (T.second j) m.grid (m.raw (T.first j) (T.second j)) a/(n:ℚ))^2)=
      (∑e∈A,∑f∈A,predicted (times (reflectedRootPoly m n e) (reflectedRootPoly m n f)) (conditionalCylinder T))/(n:ℚ)^2 :=
  physical_weighted_second_moment (asExperiment E) (model E) rfl (grid n).nodup_toList (Finset.toList_toFinset _) E.support a

end
end NoFourCircle.ThirdLayer.SquareReference
