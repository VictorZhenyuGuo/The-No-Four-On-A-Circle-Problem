import NoFourOnACircleV3_2_OuterFactorBudget
import NoFourOnACircleV3_3_HostAllOuterComparison
import NoFourOnACircleV3_3_HostMovingOuterBudget

/-! # All outer assignments including the queried-axis exceptions -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def movingFactor (H : ℚ) (m s L : ℕ) : ℚ :=
  ((m+L:ℕ):ℚ)*(actualRate H m s+referenceRate H m)

def goodLeaves {n host p q U V} (F : @Table (R n) n host p q U V) (T : List (Selector (R n))) (A : List Axis) :=
  let r:=demands n host p q U V F
  CleanDemands r→∀C∈leaves F T A,freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) C.toList

theorem all_outer_with_moving {c n host p q U V} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (hh : (100:ℝ)≤E.H)
    (trial : ∀a,0≤(HostTransfer.modelData E).occupancy a ∧ (HostTransfer.modelData E).occupancy a≤1)
    (P : @Table (R n) n host p q U V) (clean : CleanDemands (demands n host p q U V P)) (Y : Finset (Table n host p q U V))
    (extend : ∀F∈Y,extendsRecord P F) (A : Table n host p q U V→List Axis)
    (T : List (Selector (R n))) (inGrid : ∀s∈T,s.root∈grid n) (covered : ∀s∈T,key s.root s.i∈merged p q U V)
    (i0 : Index (R n)) (axes : ∀F∈Y,∀a∈A F,physicalAxis n a)
    (Q : ℕ) (count : ∀F∈Y,(A F).length+T.length≤Q) (rank : 2*Fintype.card (Slots p q U V)+2*Q≤R n)
    (L : List (MovingCell n))
    (witness : ∀F∈Y,¬goodLeaves F T (A F)→let r:=demands n host p q U V P;∃C∈L,C.found (desired r) (needed r F))
    (w : Table n host p q U V→ℚ) (K : ℚ) (kp : 0≤K) (cap : ∀F∈Y,|w F|≤K) :
    let r:=demands n host p q U V;let m:=Fintype.card (Slots p q U V);let s:=prescribed (r P)
    let d:=(SecondGeometry.directions (R n)).card
    ((|∑F∈Y,w F*(signedLeaves F (recordVacancy E (r F)) T (A F)-tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|:ℚ):ℝ)≤
      ((K:ℝ)*2^T.length)*(outerFactor n E.H m s d Q+(movingFactor E.H m s L.length:ℝ)/n)/(n:ℝ)^s := by
  intro r m s d
  let good F:=goodLeaves F T (A F)
  let X:=Y.filter good
  let B:=Y.filter (fun F=>¬good F)
  have x (F) (h : F∈X) : F∈Y:=(Finset.mem_filter.mp h).1
  have b (F) (h : F∈B) : F∈Y:=(Finset.mem_filter.mp h).1
  let phys (F : Table n host p q U V):=signedLeaves F (recordVacancy E (r F)) T (A F)
  let ref (F : Table n host p q U V):=tableLaw E F*signedLeaves F (modelVacancies E) T (A F)
  let diff F:=w F*(phys F-ref F)
  have cleanPart:=all_outer_comparison E law ai bi small hh trial P clean X (fun F h=>extend F (x F h))
    A T inGrid covered i0 (fun F h=>axes F (x F h)) Q (fun F h=>count F (x F h)) rank
    (fun _ h=>(Finset.mem_filter.mp h).2) w K kp (fun F h=>cap F (x F h))
  have movingPart:=moving_outer_budget E ai bi trial P clean (by omega) B (fun F h=>extend F (b F h)) L
    (fun F h=>witness F (b F h) (Finset.mem_filter.mp h).2) T A w w K kp
    (fun F h=>cap F (b F h)) (fun F h=>cap F (b F h))
  have d1 : |∑F∈B,diff F|≤∑F∈B,(|w F*phys F|+|w F*ref F|):=by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum;intro F _
    dsimp only [diff];rw [mul_sub];exact abs_sub ..
  have combine:=(Rat.cast_le (K:=ℝ)).mpr (d1.trans movingPart)
  have splitAll : (∑F∈X,diff F)+(∑F∈B,diff F)=∑F∈Y,diff F:=Finset.sum_filter_add_sum_filter_not Y good diff
  change ((|∑F∈Y,diff F|:ℚ):ℝ)≤_
  rw [←splitAll]
  apply ((Rat.cast_le (K:=ℝ)).mpr (abs_add_le ..)).trans
  rw [Rat.cast_add]
  apply (add_le_add cleanPart combine).trans_eq
  dsimp only [m,s,d,r];unfold movingFactor
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,pow_succ]
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
