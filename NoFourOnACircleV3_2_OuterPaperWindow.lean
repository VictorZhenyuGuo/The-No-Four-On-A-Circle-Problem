import NoFourOnACircleV3_2_OuterFactorBudget
import NoFourOnACircleV3_2_MomentDiscrepancies

/-! # The joint window for all moments and complete outer-table comparisons -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine FrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def selectionCount (k d : ℕ) : ℝ:=((k:ℝ)+1)*(4*(d:ℝ)+1)^k

/-- The bound includes enough multiplicity to sum over all choices of the
selected ordinary slots and all orders up through k. -/
theorem paper_outer_at {c n p q U V} (E : Construction c n) (law : PatternLaw E)
    (window : MomentPaperWindow E) (dim0 : 68+4*truncationOrder n≤R n)
    (P : @Table (R n) n p q U V) (clean : CleanDemands (demands n p q U V P)) (Y : Finset (Table n p q U V))
    (extend : ∀F∈Y,extendsRecord P F) (A : Table n p q U V→List Axis)
    (T : List (Selector (R n))) (ord : T.length≤truncationOrder n)
    (inGrid : ∀s∈T,s.root∈grid n) (covered : ∀s∈T,key s.root s.i∈merged p q U V)
    (i0 : Index (R n)) (axes : ∀F∈Y,∀a∈A F,physicalAxis n a)
    (Q : ℕ) (count : ∀F∈Y,(A F).length+T.length≤Q)
    (rank : 2*Fintype.card (Slots p q U V)+2*Q≤68+4*truncationOrder n)
    (initial : ∀F∈Y,let r:=demands n p q U V F;CleanDemands r→∀C∈leaves F T (A F),
      freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) C.toList)
    (w : Table n p q U V→ℚ) (cap : ∀F∈Y,|w F|≤outerRootCap E.H) :
    let r:=demands n p q U V
    let d:=(SecondGeometry.directions (R n)).card
    selectionCount (truncationOrder n) d*((|∑F∈Y,w F*(signedLeaves F (recordVacancy E (r F)) T (A F)-
      tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|:ℚ):ℝ)≤
      (realWidth c n)^(-20:ℝ)/(n:ℝ)^prescribed (r P) :=by
  intro r d
  let k:=truncationOrder n
  let m:=Fintype.card (Slots p q U V)
  let s:=prescribed (r P)
  have K0 : 0≤outerRootCap E.H:=by unfold outerRootCap;positivity [E.width]
  have cmp:=all_outer_comparison E law window.first window.second window.small window.width window.trial
    P clean Y extend A T inGrid covered i0 axes Q count (rank.trans dim0) initial w (outerRootCap E.H) K0 cap
  dsimp only at cmp
  have dd : d≤100*(R n)^2:=by
    apply (List.toFinset_card_le _).trans
    simpa only [dirs,List.length_map,inventory,Finset.length_toList] using heavy_rank (R n) E.window.positiveR
  have dirR : (d:ℝ)≤100*(E.H:ℝ)^2:=(show (d:ℝ)≤100*(R n:ℝ)^2 by exact_mod_cast dd).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) E.bandwidth.1 2) (by norm_num))
  have size : s≤2*m:=by
    have ar:=all_orders (r P) (prescribedEntry (r P))
    rwa [dimension] at ar
  have est:=absorb_outer n k m s d Q T.length E.H (realWidth c n) E.positive window.width E.bandwidth.2 dirR rank size ord
  have tail : 0≤refTailBound c n k:=by
    unfold refTailBound;positivity [show 0<realWidth c n from Real.exp_pos _]
  have wid:=((le_add_of_nonneg_right tail : singleSourceBound c n k≤oneRootError c n k)).trans window.rate
  have S0 : 0≤selectionCount k d:=by unfold selectionCount;positivity
  apply (mul_le_mul_of_nonneg_left cmp S0).trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (est.trans wid)
  unfold selectionCount;apply le_of_eq;dsimp only [m,s,r,d];ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
