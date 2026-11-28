import NoFourOnACircleV3_2_PaperMovingTables

/-! # Original logarithmic parameter window for the independent comparison error -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine FrozenLine.Local TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference SecondGraph LocalProbeLoss BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

theorem other_table_window {c n} (E : Construction c n) (window : MomentPaperWindow E) (m s j : ℕ)
    (dim : 2*m≤68+4*truncationOrder n) (mp : s≤2*m) (jj : j≤truncationOrder n) :
    let d:=(SecondGeometry.directions (R n)).card
    let err : ℚ:=2*outerRootCap E.H*2^j*((dirtyFactor E.H m s d+movingFactor E.H m s (16*(m+1)^4*(s+2)^4))/(n:ℚ)^(s+1))
    selectionCount (truncationOrder n) d*(err:ℝ)≤2*(realWidth c n)^(-21:ℝ)/(n:ℝ)^s:=by
  intro d err
  let k:=truncationOrder n;let L:=16*(m+1)^4*(s+2)^4
  have dd : d≤100*(R n)^2:=by
    apply (List.toFinset_card_le _).trans
    simpa only [dirs,List.length_map,inventory,Finset.length_toList] using heavy_rank (R n) E.window.positiveR
  have dirR : (d:ℝ)≤100*(E.H:ℝ)^2:=(show (d:ℝ)≤100*(R n:ℝ)^2 by exact_mod_cast dd).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) E.bandwidth.1 2) (by norm_num))
  have est:=absorb_outer_moving n k m s d 0 j L E.H (realWidth c n) E.positive window.width E.bandwidth.2 dirR (by simpa only [Nat.mul_zero,Nat.add_zero] using dim) mp jj le_rfl
  have tail : 0≤refTailBound c n k:=by unfold refTailBound;positivity [show 0<realWidth c n from Real.exp_pos _]
  have wid:=((le_add_of_nonneg_right tail : singleSourceBound c n k≤oneRootError c n k)).trans window.reserve
  have cap:=est.trans wid
  let df:=(dirtyFactor E.H m s d:ℝ);let mf:=(movingFactor E.H m s L:ℝ)
  let pre:=selectionCount k d*(outerRootCap E.H:ℝ)*2^j
  have pn : 0≤pre:=by dsimp only [pre,selectionCount,outerRootCap];push_cast;positivity [window.width]
  have np : (0:ℝ)<n:=by exact_mod_cast E.positive
  have clean0 : 0≤cleanFactor n E.H m d 0:=by
    dsimp only [cleanFactor,extraCost,actualRate,referenceRate,W,envelope];push_cast;positivity [window.width]
  have lower : (df+mf)/n≤outerFactor n E.H m s d 0+mf/n:=by
    unfold outerFactor;rw [add_div];dsimp only [df];linarith only [mul_nonneg clean0 (pow_nonneg (by norm_num : 0≤(4:ℝ)) m)]
  have bnd : pre*((df+mf)/n)≤(realWidth c n)^(-21:ℝ):=(mul_le_mul_of_nonneg_left lower pn).trans cap
  have final:=(mul_le_mul_of_nonneg_left bnd (by norm_num : (0:ℝ)≤2))
  apply le_trans _ (div_le_div_of_nonneg_right final (pow_nonneg (Nat.cast_nonneg n) s))
  apply le_of_eq;dsimp only [err,pre,df,mf,L,k];push_cast;rw [pow_succ (n:ℝ) s];field_simp [np.ne']

end
end NoFourCircle.ThirdLayer.MergedRootLines
