import NoFourOnACircleV3_3_HostIndependentDiscrepancy

/-! # The summed two-root independent law for the physical pair of reflections -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

theorem independent_pair_error {c n host} (E : HostPopulation.Construction c n host) (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1)
    (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eh : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fh : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (reg : ¬Exceptional (inventory (R n)).toFinset e f) {U V : Finset (Index (R n))}
    (h : @Forced (R n) n host e.1 f.1 U V e) (t : @Forced (R n) n host e.1 f.1 U V f)
    (common : t.i=h.i) (rank : 2*Fintype.card (Slots e.1 f.1 U V)≤R n)
    (T : List (Selector (R n))) (sub : T.Sublist (allSelectors (R n) e f (direction (R n) h.i)))
    (left : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈U)
    (right : ∀j∈indexes (R n) (keepForced (direction (R n) h.i)),j∈V)
    (mem : ∀s∈T,(s.root=e.1 ∧ s.i∈U) ∨ (s.root=f.1 ∧s.i∈V)) :
    let b:=direction (R n) h.i;let keep:=keepForced b;let m:=(HostTransfer.modelData E).model;let a:=ProbeGraph.axisOf e.1 e.2
    let M:=Fintype.card (Slots e.1 f.1 U V);let d:=(SecondGeometry.directions (R n)).card
    |(∑F : Table n host e.1 f.1 U V,twoRootCoefficient h t m keep keep F*(tableLaw E F*signedLeaves F (modelVacancies E) T (twoRootAxes e f keep keep F)))-
      (1-m.occupancy a)*(∑x : Bool,partnerPart E e b x)*(∑y : Bool,partnerPart E f b y)*positiveProduct E T| ≤
    20*outerRootCap E.H*2^T.length*((dirtyFactor E.H M 2 d+movingFactor E.H M 2 (16*(M+1)^4*(2+2)^4))/(n:ℚ)^3):=by
  intro b keep m a M d
  let K:=outerRootCap E.H
  let A:=twoRootAxes (n:=n) (host:=host) (U:=U) (V:=V) e f keep keep
  let X (F : Table n host e.1 f.1 U V):=twoRootCoefficient h t m keep keep F*signedLeaves F (modelVacancies E) T (A F)
  let Y (F : Table n host e.1 f.1 U V):=(1-m.occupancy a)*rootNorm m e f*(∑x : Bool,∑y : Bool,planPay E h t b T x y F)
  let Z:=Finset.univ.filter (fun F=>dirtyRead h t F (indexes (R n) keep) T)
  have K0 : 0≤K:=by dsimp [K,outerRootCap];positivity [E.width]
  have p1 : (1:ℚ)≤2^T.length:=one_le_pow₀ (by norm_num)
  have diff (F : Table n host e.1 f.1 U V) : |X F-Y F|≤5*K*2^T.length:=by
    have xb : |X F|≤K*2^T.length:=by dsimp only [X];rw [abs_mul];exact mul_le_mul (full_coefficient_bound E lw ai bi h t b F) (signed_leaf_cap E F trial T (A F)) (abs_nonneg _) K0
    have yb : |Y F|≤4*K:=by
      dsimp only [Y];rw [Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      have each (x : Bool) : |(1-m.occupancy a)*rootNorm m e f*∑y : Bool,planPay E h t b T x y F|≤2*K:=by
        rw [Finset.mul_sum];apply (Finset.abs_sum_le_sum_abs ..).trans
        simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun y _=>captioned_plan_bound E lw ai bi trial h t reg common x y F T a sub left right mem)
      exact (Finset.sum_le_sum (fun x _=>each x)).trans_eq (by simp [nsmul_eq_mul];ring)
    apply (abs_sub ..).trans ((add_le_add xb yb).trans _)
    nlinarith only [mul_nonneg K0 (sub_nonneg.mpr p1)]
  have ei:=(mem_pairs ..).mp eh;have fi:=(mem_pairs ..).mp fh
  have same:=fi.2.2.2.2.trans ei.2.2.2.2.symm
  have eq:=residual_integral E h t reg common ei.2.2.1.symm fi.2.2.1.symm same T sub left right mem
  have comm (F : Table n host e.1 f.1 U V) : twoRootCoefficient h t m keep keep F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F))=tableLaw E F*X F:=by dsimp only [X];ring
  change |(∑F,twoRootCoefficient h t m keep keep F*(tableLaw E F*signedLeaves F (modelVacancies E) T (A F)))-_|≤_
  simp_rw [comm]
  rw [show (∑F,tableLaw E F*X F)-_=∑F∈Z,tableLaw E F*(X F-Y F) from eq]
  have br:=all_dirty_mass E ai bi trial i z e f eh fh reg h t common ei.2.2.1.symm rank T sub left right
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑F∈Z,(5*K*2^T.length)*(tableLaw E F):=by
      apply Finset.sum_le_sum;intro F _;rw [abs_mul,abs_of_nonneg (tableLaw_nonneg E ai bi F),mul_comm]
      exact mul_le_mul_of_nonneg_right (diff F) (tableLaw_nonneg E ai bi F)
    _ = (5*K*2^T.length)*(∑F∈Z,tableLaw E F):=(Finset.mul_sum ..).symm
    _ ≤ _ :=(mul_le_mul_of_nonneg_left br (mul_nonneg (mul_nonneg (by norm_num) K0) (by positivity))).trans_eq (by dsimp only [K,M,d];ring)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
