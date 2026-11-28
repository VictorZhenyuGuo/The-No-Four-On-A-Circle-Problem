import NoFourOnACircleV3_2_SingleSlices
import NoFourOnACircleV3_2_PaperReferenceBranches

/-! # Summing the one-root law through the original cutoff -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section

def SingleEntryLaw {c n} (E : Construction c n) (p : Site) (b : Direction) (v : RootCondition) (C : ℝ) :=
  ∀T : List (Selector (R n)),T.Sublist (rootSelectors (R n) p b)→T.length≤truncationOrder n→
    selectionCount (truncationOrder n) (SecondGeometry.directions (R n)).card*
      ((|fixedMean E (singleBase (model E) n p b v false) T-singleRetained E p b v*positiveProduct E T|:ℚ):ℝ)≤
      C*(realWidth c n)^(-21:ℝ)/(n:ℝ)^v.size

theorem single_moment_law {c n} (E : Construction c n) (w : MomentPaperWindow E) (p : Site) (hp : p∈grid n)
    (b : Direction) (hb : b∈(model E).dirs) (v : RootCondition) (support : v.support n b)
    (C : ℝ) (C0 : 0≤C) (each : SingleEntryLaw E p b v C) :
    |(singleMoment E p b v:ℝ)-(singleRef E p b v:ℝ)|≤(C+1)*(realWidth c n)^(-21:ℝ)/(n:ℝ)^v.size:=by
  let k:=truncationOrder n
  let m:=model E
  let X:=asExperiment E
  let J:=rootSelectors (R n) p b
  let P:=singleBase m n p b v false
  let B:=singleRetained E p b v
  let g (t : Selector (R n)):=referenceSlot E t.test
  let K (a : Bool):=polyMean E (singlePoly m n p b v k a)
  let Rf (a : Bool):=singleIndependent E p b v k a
  let rs:=(n:ℝ)^v.size
  let G:=realWidth c n
  have G0 : 0<G:=Real.exp_pos _
  have slots : J.map g=singleSlots E p b:=by
    have s:=congrArg (List.map (referenceSlot E)) (single_slots (r:=R n) p b)
    simpa only [List.map_map,Function.comp_def] using s
  have cond:=joint_slice_budget J _ k (fixedMean E P) (fun T=>B*(T.map g).prod) (C*G^(-21:ℝ)/rs) (by dsimp [rs];positivity)
    (single_selector_size (R n) p b) each
  rw [formal_slices,formal_trunc,slots] at cond
  have obs:=single_slices E w p hp b v k
  rw [←obs.1,←obs.2] at cond
  have cut : |(K false:ℝ)-(Rf false:ℝ)|+|(K true:ℝ)-(Rf true:ℝ)|≤C*G^(-21:ℝ)/rs:=by
    simpa only [Rat.cast_abs,Rat.cast_sub] using cond
  have ref:=single_reference_bounds E w.first w.second (fun a=>by have g:=w.trial a;rw [abs_le];constructor <;> linarith only [g.1,g.2]) p hp b hb v k
  let t : ℚ:=2*E.H*referenceCap E.H*((256:ℚ)^k/k.factorial)/(n:ℚ)^v.size
  have formal : |(singleRef E p b v:ℝ)-(Rf false:ℝ)|≤(t:ℝ):=by simpa only [Rat.cast_abs,Rat.cast_sub] using (Rat.cast_le (K:=ℝ)).mpr ref.1
  have next : |(Rf true:ℝ)|≤(t:ℝ):=by simpa only [Rat.cast_abs] using (Rat.cast_le (K:=ℝ)).mpr ref.2
  have src : 0≤singleSourceBound c n k:=by unfold singleSourceBound;positivity
  have tails:=(single_formal_rate E w.width k).trans ((le_add_of_nonneg_left src).trans w.reserve)
  have two : 0+2*(t:ℝ)≤G^(-21:ℝ)/rs:=by
    have pay:=div_le_div_of_nonneg_right tails (pow_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) v.size)
    dsimp only [t,rs];push_cast at pay ⊢;simpa only [zero_add,mul_div_assoc] using pay
  have ph:=single_physical E b hb v support p k
  dsimp only at ph
  rw [←polynomial_joint_mean,←polynomial_joint_mean] at ph
  have phys : |(singleMoment E p b v:ℝ)-(K false:ℝ)|≤(K true:ℝ)+0:=by simpa only [Rat.cast_abs,Rat.cast_sub,add_zero] using (Rat.cast_le (K:=ℝ)).mpr ph
  have triangle:=combine_discrepancy phys formal next two
  apply triangle.trans ((add_le_add cut (le_refl _)).trans_eq ?_)
  dsimp only [G,rs];ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
