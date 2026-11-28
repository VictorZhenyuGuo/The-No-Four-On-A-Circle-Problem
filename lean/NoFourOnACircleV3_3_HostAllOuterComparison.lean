import NoFourOnACircleV3_3_HostOuterDirtyTables
import NoFourOnACircleV3_3_HostCleanSelectedIntegral

/-! # A fixed family of ordinary tests on the full outer positive table -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

def dirtyFactor (H : ℚ) (m s d : ℕ) : ℚ :=
  ((m+familyCount m s d:ℕ):ℚ)*(actualRate H m s+referenceRate H m)

def outerFactor (n : ℕ) (H : ℚ) (m s d Q : ℕ) : ℝ :=
  cleanFactor n H m d Q*4^m+(dirtyFactor H m s d:ℝ)/n

/-- Both populations on all complete assignments extending a clean initial
table. After this bound, only the event that a calculated query axis already
contains a forced opposite-colour pair remains to be checked on clean tables. -/
theorem all_outer_comparison {c n host p q U V} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (hh : (100:ℝ)≤E.H)
    (trial : ∀a,0≤(HostTransfer.modelData E).occupancy a ∧ (HostTransfer.modelData E).occupancy a≤1)
    (P : @Table (R n) n host p q U V) (clean : CleanDemands (demands n host p q U V P)) (Y : Finset (Table n host p q U V))
    (extend : ∀F∈Y,extendsRecord P F) (A : Table n host p q U V→List Axis)
    (T : List (Selector (R n))) (inGrid : ∀s∈T,s.root∈grid n) (covered : ∀s∈T,key s.root s.i∈merged p q U V)
    (i0 : Index (R n)) (axes : ∀F∈Y,∀a∈A F,physicalAxis n a)
    (Q : ℕ) (count : ∀F∈Y,(A F).length+T.length≤Q) (rank : 2*Fintype.card (Slots p q U V)+2*Q≤R n)
    (initial : ∀F∈Y,let r:=demands n host p q U V F;CleanDemands r→∀C∈leaves F T (A F),
      freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) C.toList)
    (w : Table n host p q U V→ℚ) (K : ℚ) (kp : 0≤K) (cap : ∀F∈Y,|w F|≤K) :
    let r:=demands n host p q U V;let m:=Fintype.card (Slots p q U V);let s:=prescribed (r P)
    let d:=(SecondGeometry.directions (R n)).card
    ((|∑F∈Y,w F*(signedLeaves F (recordVacancy E (r F)) T (A F)-tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|:ℚ):ℝ)≤
      ((K:ℝ)*2^T.length)*outerFactor n E.H m s d Q/(n:ℝ)^s := by
  intro r m s d
  let good (F : Table n host p q U V):=CleanDemands (r F)
  let L:=Y.filter good
  let B:=Y.filter (fun F=>¬good F)
  have yl (F) (h : F∈L) : F∈Y:=(Finset.mem_filter.mp h).1
  have yb (F) (h : F∈B) : F∈Y:=(Finset.mem_filter.mp h).1
  let phys (F : Table n host p q U V):=signedLeaves F (recordVacancy E (r F)) T (A F)
  let ref (F : Table n host p q U V):=tableLaw E F*signedLeaves F (modelVacancies E) T (A F)
  let diff F:=w F*(phys F-ref F)
  have cleanPart:=clean_selected_integral E law ai bi small hh (fun a=>(trial a).2) P L (fun F h=>extend F (yl F h))
    (fun _ h=>(Finset.mem_filter.mp h).2) A T inGrid covered i0 (fun F h=>axes F (yl F h)) Q
    (fun F h=>count F (yl F h)) rank (fun F h=>initial F (yl F h) (Finset.mem_filter.mp h).2)
    w (K:ℝ) (by exact_mod_cast kp) (fun F h=>by exact_mod_cast cap F (yl F h))
  dsimp only at cleanPart
  rw [gated_tests_integral E (HostTransfer.modelData E).model rfl p q U V T covered (fun F=>if F∈L then w F else 0) A] at cleanPart
  have cut : (∑F,(if F∈L then w F else 0)*phys F)=∑F∈L,w F*phys F:=by
    simp_rw [ite_mul,zero_mul];rw [←Finset.sum_filter];simp
  change ((|(∑F,(if F∈L then w F else 0)*phys F)-∑F∈L,w F*ref F|:ℚ):ℝ)≤_ at cleanPart
  rw [cut,←Finset.sum_sub_distrib] at cleanPart
  simp_rw [←mul_sub] at cleanPart
  have dirtyPart:=dirty_outer_budget E ai bi trial P clean (by omega) B (fun F h=>extend F (yb F h))
    (fun _ h=>(Finset.mem_filter.mp h).2) T A w w K kp (fun F h=>cap F (yb F h)) (fun F h=>cap F (yb F h))
  have d1 : |∑F∈B,diff F|≤∑F∈B,(|w F*phys F|+|w F*ref F|):=by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply Finset.sum_le_sum;intro F _
    dsimp only [diff];rw [mul_sub];exact abs_sub .. 
  have combine:=(Rat.cast_le (K:=ℝ)).mpr (d1.trans dirtyPart)
  have dirtyEq : (∑F∈L,diff F)+(∑F∈B,diff F)=∑F∈Y,diff F:=Finset.sum_filter_add_sum_filter_not Y good diff
  change ((|∑F∈Y,diff F|:ℚ):ℝ)≤_
  rw [←dirtyEq]
  apply ((Rat.cast_le (K:=ℝ)).mpr (abs_add_le ..)).trans
  rw [Rat.cast_add]
  apply (add_le_add cleanPart combine).trans_eq
  unfold outerFactor dirtyFactor
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,pow_succ]
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
