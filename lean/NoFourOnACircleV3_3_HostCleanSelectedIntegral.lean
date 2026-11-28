import NoFourOnACircleV3_3_HostNormalizedClean
import NoFourOnACircleV3_3_HostOuterPositiveCost
import NoFourOnACircleV3_3_HostLeafAlgebra

/-! # The clean part of each genuine two-root fixed-order integral -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open TwoAxisRoots RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine HostFrozenLine.Local
open ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer SecondGraph FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 350000

private theorem constant_leaves {r n host p q U V} (F : @Table r n host p q U V) (v : ℝ) (T : List (Selector r)) (A : List Axis) :
    sumLeaves F (fun _=>v) T A=2^T.length*v:=by
  induction T generalizing A with
  | nil=>simp [sumLeaves]
  | cons t T ih=>simp only [sumLeaves,ih,List.length_cons,pow_succ];ring

/-- Each selected ordinary test may involve the very same physical axis or
record as a test from the other root. The signed finite leaves are exact, and
the comparison loses at most a factor 2 per selected test. -/
theorem clean_selected_integral {c n host p q U V} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (hh : (100:ℝ)≤E.H)
    (trial : ∀a,(HostTransfer.modelData E).occupancy a≤1)
    (P : @Table (R n) n host p q U V) (B : Finset (Table n host p q U V)) (extend : ∀F∈B,extendsRecord P F)
    (clean : ∀F∈B,CleanDemands (demands n host p q U V F)) (A : Table n host p q U V→List Axis)
    (T : List (Selector (R n))) (inGrid : ∀s∈T,s.root∈grid n) (covered : ∀s∈T,key s.root s.i∈merged p q U V)
    (i0 : Index (R n)) (axes : ∀F∈B,∀a∈A F,physicalAxis n a)
    (Q : ℕ) (count : ∀F∈B,(A F).length+T.length≤Q) (rank : 2*Fintype.card (Slots p q U V)+2*Q≤R n)
    (initial : ∀F∈B,∀C∈leaves F T (A F),let r:=demands n host p q U V F;freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) C.toList)
    (w : Table n host p q U V→ℚ) (K : ℝ) (kp : 0≤K) (width : ∀F∈B,((|w F|:ℚ):ℝ)≤K) :
    let actual:=physicalTable E p q U V
    let r:=demands n host p q U V;let m:=Fintype.card (Slots p q U V)
    let reference F:= (∏j,independent (r F j) E.α E.β E.H)*signedLeaves F (modelVacancies E) T (A F)
    ((|(∑j∈(HostTransfer.atoms E),E.population.mass j*(if actual j∈B then w (actual j) else 0)*
      ((A (actual j)).map (ThirdLayer.vacancy (heavyB (R n)) (HostTransfer.first E j) (HostTransfer.second E j))).prod*
      (T.map (fun s=>FixedOrder.obstruction (grid n) (HostTransfer.modelData E).model.heavy (HostTransfer.first E j) (HostTransfer.second E j) s.test)).prod)-
      ∑F∈B,w F*reference F|:ℚ):ℝ) ≤
      (K*(2:ℝ)^T.length*cleanFactor n E.H m (SecondGeometry.directions (R n)).card Q)*4^m/(n:ℝ)^prescribed (r P):=by
  intro actual r m reference
  let mu F:= ∏j,independent (r F j) E.α E.β E.H
  let C:=cleanFactor n E.H m (SecondGeometry.directions (R n)).card Q
  have cp : 0≤C:=by
    have h:=E.width
    unfold C cleanFactor extraCost actualRate referenceRate W envelope;positivity
  have phys:=gated_tests_integral E (HostTransfer.modelData E).model rfl p q U V T covered (fun F=>if F∈B then w F else 0) A
  rw [phys]
  let active F:=signedLeaves F (recordVacancy E (r F)) T (A F)
  have cut : (∑F,(if F∈B then w F else 0)*active F)=∑F∈B,w F*active F:=by
    simp_rw [ite_mul,zero_mul];rw [←Finset.sum_filter];simp
  change ((|(∑F,(if F∈B then w F else 0)*active F)-∑F∈B,w F*reference F|:ℚ):ℝ)≤_
  rw [cut,←Finset.sum_sub_distrib,Rat.cast_abs,Rat.cast_sum]
  apply weighted_table_cost E.positive P B extend _ _ (by positivity)
  intro F hF
  have per (acts : Finset Axis) (hm : acts∈leaves F T (A F)) :
      ((|recordVacancy E (r F) acts-mu F*modelVacancies E acts|:ℚ):ℝ)≤C/(n:ℝ)^prescribed (r F):=by
    obtain ⟨cap,ok⟩:=leaf_resources E F T inGrid (A F) (axes F hF) acts hm
    let k (a : Axis) : Index (R n)×ℤ:=if h : physicalAxis n a then (h.choose,h.choose_spec.choose) else (i0,0)
    have l a (mem : a∈acts) : a=commonAxis (k a).1 (k a).2:=by
      have h:=ok a mem
      simp only [k,dif_pos h]
      exact h.choose_spec.choose_spec
    have x:=normalized_clean E law ai bi small hh (r F) (demands_heavy n host p q U V F) (clean F hF) acts
      (fun a=>(k a).1) (fun a=>(k a).2) l Q (cap.trans (count F hF)) trial rank (initial F hF acts hm)
    exact x
  have terminal:=leaf_error_sum F T (A F) (recordVacancy E (r F)) (fun acts=>mu F*modelVacancies E acts) (fun _=>C/(n:ℝ)^prescribed (r F)) per
  rw [constant_leaves,leaf_linear] at terminal
  change ((|active F-reference F|:ℚ):ℝ)≤_ at terminal
  rw [←mul_sub,Rat.cast_mul,abs_mul,←Rat.cast_abs,←Rat.cast_abs]
  apply (mul_le_mul (width F hF) terminal (by positivity) kp).trans_eq
  ring

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
