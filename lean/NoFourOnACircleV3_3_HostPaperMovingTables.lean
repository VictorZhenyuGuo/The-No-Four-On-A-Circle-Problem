import NoFourOnACircleV3_3_HostAllMovingTables
import NoFourOnACircleV3_3_HostPaperWindow

/-! # Full bandwidth absorption including the moving-query-axis family -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine HostFrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

theorem paper_moving_outer_at {c n host p q U V} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (window : MomentPaperWindow E) (dim0 : 68+4*truncationOrder n≤R n)
    (P : @Table (R n) n host p q U V) (clean : CleanDemands (demands n host p q U V P)) (Y : Finset (Table n host p q U V))
    (extend : ∀F∈Y,extendsRecord P F) (A : Table n host p q U V→List Axis)
    (T : List (Selector (R n))) (ord : T.length≤truncationOrder n)
    (inGrid : ∀s∈T,s.root∈grid n) (covered : ∀s∈T,key s.root s.i∈merged p q U V)
    (i0 : Index (R n)) (axes : ∀F∈Y,∀a∈A F,physicalAxis n a)
    (Q : ℕ) (count : ∀F∈Y,(A F).length+T.length≤Q)
    (rank : 2*Fintype.card (Slots p q U V)+2*Q≤68+4*truncationOrder n)
    (L : List (MovingCell n))
    (witness : ∀F∈Y,¬goodLeaves F T (A F)→let r:=demands n host p q U V P;∃C∈L,C.found (desired r) (needed r F))
    (lengthCap : L.length≤16*(Fintype.card (Slots p q U V)+1)^4*(prescribed (demands n host p q U V P)+2)^4)
    (w : Table n host p q U V→ℚ) (cap : ∀F∈Y,|w F|≤MergedRootLines.outerRootCap E.H) :
    let r:=demands n host p q U V
    let d:=(SecondGeometry.directions (R n)).card
    MergedRootLines.selectionCount (truncationOrder n) d*((|∑F∈Y,w F*(signedLeaves F (recordVacancy E (r F)) T (A F)-
      tableLaw E F*signedLeaves F (modelVacancies E) T (A F))|:ℚ):ℝ)≤
      (realWidth c n)^(-21:ℝ)/(n:ℝ)^prescribed (r P) :=by
  intro r d
  let k:=truncationOrder n
  let m:=Fintype.card (Slots p q U V)
  let s:=prescribed (r P)
  have K0 : 0≤MergedRootLines.outerRootCap E.H:=by unfold MergedRootLines.outerRootCap;positivity [E.width]
  have cmp:=all_outer_with_moving E law window.first window.second window.small window.width window.trial
    P clean Y extend A T inGrid covered i0 axes Q count (rank.trans dim0) L witness w (MergedRootLines.outerRootCap E.H) K0 cap
  dsimp only at cmp
  have dd : d≤100*(R n)^2:=by
    apply (List.toFinset_card_le _).trans
    simpa only [dirs,List.length_map,inventory,Finset.length_toList] using heavy_rank (R n) E.window.positiveR
  have dirR : (d:ℝ)≤100*(E.H:ℝ)^2:=(show (d:ℝ)≤100*(R n:ℝ)^2 by exact_mod_cast dd).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) E.bandwidth.1 2) (by norm_num))
  have size : s≤2*m:=by
    have ar:=all_orders (r P) (prescribedEntry (r P))
    rwa [dimension] at ar
  have est:=MergedRootLines.absorb_outer_moving n k m s d Q T.length L.length E.H (realWidth c n) E.positive window.width E.bandwidth.2 dirR rank size ord lengthCap
  have outerEq : MergedRootLines.outerFactor n E.H m s d Q=outerFactor n E.H m s d Q := rfl
  have movingEq : MergedRootLines.movingFactor E.H m s L.length=movingFactor E.H m s L.length := rfl
  rw [outerEq,movingEq] at est
  have tail : 0≤refTailBound c n k:=by
    unfold refTailBound;positivity [show 0<realWidth c n from Real.exp_pos _]
  have wid:=((le_add_of_nonneg_right tail : singleSourceBound c n k≤oneRootError c n k)).trans window.reserve
  have S0 : 0≤MergedRootLines.selectionCount k d:=by unfold MergedRootLines.selectionCount;positivity
  apply (mul_le_mul_of_nonneg_left cmp S0).trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (est.trans wid)
  unfold MergedRootLines.selectionCount;apply le_of_eq;dsimp only [m,s,r,d];ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
