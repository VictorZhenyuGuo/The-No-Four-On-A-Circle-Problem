import NoFourOnACircleV3_3_HostCleanDemands
import NoFourOnACircleV3_3_HostGatedDomination
import NoFourOnACircleV3_3_HostGatedRecordResidual
import NoFourOnACircleV3_3_HostGeometricResidualSum

/-! # A complete finite-volume comparison for clean complete line records -/
namespace NoFourCircle.HostFrozenLine.Local
open RootTestGeometry RootTestVariance FirstDirections FirstSource TwoColourPopulation PaperScale HostRegularDensity
open ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer HostProbe SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 350000
set_option exponentiation.threshold 12000

def familyCount (m s d : ℕ):=m^2+m*(s*d)+m^2*d+m^2*(16*(1+s)^4)

/-- Every summand, including all missing labels, both reference and physical
diagonals, and any newly occupied queried axis, is accounted for here.
The only geometry assumptions concern the original fixed lines and the
original fixed positive labels. -/
theorem clean_gated_comparison {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n) (hh : (100:ℝ)≤E.H)
    (r : ι→Demand n host) (hd : ∀i,(r i).d∈dirs (R n)) (clean : CleanDemands r)
    (A : Finset Axis) (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ)
    (axes : ∀a∈A,a=commonAxis (slot a) (off a))
    (gateBound : |refVacancies E (fun a=>point (direction (R n) (slot a))) A|≤1)
    (dim : 2*Fintype.card ι+2*A.card≤R n)
    (initial : freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) A.toList) :
    let m:=Fintype.card ι
    let s:=prescribed r
    let d:=(SecondGeometry.directions (R n)).card
    let normal:=fun a=>point (direction (R n) (slot a))
    ((|recordVacancy E r A-(∏i,independent (r i) E.α E.β E.H)*refVacancies E normal A|:ℚ):ℝ) ≤
      (3*(2:ℝ)^A.card*envelope n E.H (2*m+2*A.card))*((4:ℝ)^m/(n:ℝ)^s)+
      ((((m+familyCount m s d:ℕ):ℚ)*(actualRate E.H m s+referenceRate E.H m)+m^2*(A.card:ℚ)*(4*E.H)^m)/(n:ℚ)^(s+1):ℚ) := by
  intro m s d normal
  let nz k:=dirs_nonzero _ (hd k)
  let L:=cases r nz
  let bad:=Finset.univ.filter (fun u=>¬regular r u)
  let Y:=bad.filter (fun u=>coefficient r u≠0)
  have hh0 : 0≤E.H:=by linarith [E.width]
  have qsize:=(demand_size r E.window.positiveR clean)
  have lim : (desired r).card+4≤(B n)^10001:=by
    have k:=all_orders r (prescribedEntry r)
    have same : arity r (prescribedEntry r)=s:=dimension r _
    have w:=E.window.rank;have pos:=E.window.positiveR
    have R4 : R n+4≤B n:=by nlinarith [Nat.one_le_pow 2 (R n) pos]
    exact (by omega : (desired r).card+4≤B n).trans (Nat.le_self_pow (by decide : 10001≠0) _)
  have allCost:=covered_budget E r hd ai bi qsize lim (diagonal_clean r clean) L Y
    (fun u hu=>(Finset.mem_filter.mp hu).2) (fun u hu=>by
      obtain ⟨bad,pos⟩:=Finset.mem_filter.mp hu
      exact classified r nz (from_demands r nz clean) E.window.positiveR u pos (Finset.mem_filter.mp bad).2)
  have empty : (∑u∈Y,pairWeight E r u)=∑u∈bad,pairWeight E r u:=by
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro u _
    by_cases h : coefficient r u=0 <;> simp [h,pairWeight]
  rw [empty] at allCost
  have gate : |refVacancies E normal A|≤1:=gateBound
  let active u:=coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) A
  let formal u:=coefficient r u*referenceEntry E r u*refVacancies E normal A
  have per u : |active u|+|formal u|≤pairWeight E r u:=by
    have ab:=vacancy_domination E r u A
    apply add_le_add
    · change |coefficient r u*vacancyMass E _ _ _|≤|coefficient r u*trueEntry E r u|
      rw [abs_mul,abs_mul,abs_of_nonneg ab.1,abs_of_nonneg (ab.1.trans ab.2)]
      exact mul_le_mul_of_nonneg_left ab.2 (abs_nonneg _)
    · change |(coefficient r u*formalEntry E.α E.β E.H r u)*refVacancies E normal A|≤_
      rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) gate
  have joined : |∑u∈bad,active u|+|∑u∈bad,formal u| ≤ ∑u∈bad,pairWeight E r u:=by
    apply (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans
    rw [←Finset.sum_add_distrib];exact Finset.sum_le_sum (fun u _=>per u)
  have len : L.length≤familyCount m s d:=by
    have b:=cases_count r nz
    dsimp only at b
    rw [qsize] at b
    exact b
  let P:=(actualRate E.H m s+referenceRate E.H m)/(n:ℚ)^(s+1)
  have p0 : 0≤P:=by unfold P actualRate referenceRate W;positivity
  have cost : |∑u∈bad,active u|+|∑u∈bad,formal u|≤((m+familyCount m s d:ℕ):ℚ)*P:=
    (joined.trans allCost).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left len m) p0)
  let Q:=(m:ℚ)^2*A.card*((4*E.H)^m/(n:ℚ)^(s+1))
  have q0 : 0≤Q:=by dsimp only [Q];positivity
  have drop:=mul_le_of_le_one_right q0 gate
  have start:=gated_irregular_only E law ai bi small hh r hd A slot off axes dim initial
  change _≤_+((|∑u∈bad,active u|:ℚ):ℝ)+((|∑u∈bad,formal u|:ℚ):ℝ)+((Q*|refVacancies E normal A|:ℚ):ℝ) at start
  have total : |∑u∈bad,active u|+|∑u∈bad,formal u|+Q*|refVacancies E normal A|≤
      (((m+familyCount m s d:ℕ):ℚ)*(actualRate E.H m s+referenceRate E.H m)+(m:ℚ)^2*(A.card:ℚ)*(4*E.H)^m)/(n:ℚ)^(s+1):=by
    apply (add_le_add cost drop).trans_eq
    dsimp only [P,Q];ring
  have up:=(Rat.cast_le (K:=ℝ)).mpr total
  simp only [Rat.cast_add] at up
  calc _ ≤ _ := start
       _ = _ := by simp only [add_assoc,m,s]
       _ ≤ _ := add_le_add_right up _

end
end NoFourCircle.HostFrozenLine.Local
