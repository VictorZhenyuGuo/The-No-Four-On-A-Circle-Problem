import NoFourOnACircleV3_3_HostForcedAxisResidual

/-! # Newly occupied queried axes removed from both record remainders -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostRegularDensity HostProbe ThirdLayer.PopulationTransfer ThirdLayer.LocalProbeLoss MomentVacancy ThirdLayer SecondGraph

noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 210000

private theorem partition_loss {α : Type*} [Fintype α] [DecidableEq α] (reg keep : α→Prop) [DecidablePred reg] [DecidablePred keep]
    (active ref coeff : α→ℚ) (gate K : ℚ)
    (zero : ∀u,¬keep u→active u=0) (cut : ∀u,coeff u=0 → ref u=0)
    (bound : ∑u∈Finset.univ.filter (fun u=>coeff u≠0 ∧ ¬keep u),|ref u|≤K) :
    let good:=Finset.univ.filter (fun u=>reg u ∧ keep u)
    let bad:=Finset.univ.filter (fun u=>¬reg u)
    (∑u∈Finset.univ\good,active u)=∑u∈bad,active u ∧
      |∑u∈Finset.univ\good,ref u*gate|≤|∑u∈bad,ref u*gate|+K*|gate| := by
  intro good bad
  let B:=Finset.univ.filter (fun u=>reg u ∧ ¬keep u)
  let C:=Finset.univ.filter (fun u=>coeff u≠0 ∧ ¬keep u)
  have eq : Finset.univ\good=bad∪B:=by ext u;by_cases h : reg u <;> simp [good,bad,B,h]
  have dis : Disjoint bad B:=by
    apply Finset.disjoint_left.mpr;intro u h v;exact (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp v).2.1
  have splitSum (f : α→ℚ) : (∑u∈Finset.univ\good,f u)=(∑u∈bad,f u)+(∑u∈B,f u):=by rw [eq,Finset.sum_union dis]
  have empty : (∑u∈B,active u)=0:=Finset.sum_eq_zero (fun u hu=>zero u (Finset.mem_filter.mp hu).2.2)
  have bBound : (∑u∈B,|ref u|)≤∑u∈C,|ref u|:=by
    let V:=B.filter (fun u=>coeff u≠0)
    have drop : (∑u∈V,|ref u|)=∑u∈B,|ref u|:=by
      rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro u _
      by_cases h : coeff u=0
      · simp [h,cut u h]
      · simp [h]
    rw [←drop]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun u _ _=>abs_nonneg _)
    intro u hu;obtain ⟨inB,nonzero⟩:=Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,nonzero,(Finset.mem_filter.mp inB).2.2⟩
  constructor
  · rw [splitSum active,empty,add_zero]
  · rw [splitSum]
    apply (abs_add_le _ _).trans;apply add_le_add_right
    rw [←Finset.sum_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans (bBound.trans bound)) (abs_nonneg _)

/-- The only remaining exceptional record terms are geometrically irregular
line configurations. The regular terms whose marks occupy an axis in A
are zero on the physical side and explicitly paid on the reference side. -/
theorem gated_irregular_only {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n)
    (hh : (100:ℝ)≤E.H) (r : ι→Demand n host) (hd : ∀i,(r i).d∈dirs (R n))
    (A : Finset Axis) (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ)
    (axes : ∀a∈A,a=PaperPattern.Rejection.Pools.axis (point (direction (R n) (slot a))) (off a))
    (dim : 2*Fintype.card ι+2*A.card≤R n)
    (initial : freeAxes n (R n) (oldMarks r (prescribedEntry r)) (newMarks r (prescribedEntry r)) A.toList) :
    let normal:=fun a=>point (direction (R n) (slot a))
    let active:=fun u=>coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) A
    let formal:=fun u=>coefficient r u*referenceEntry E r u*refVacancies E normal A
    let bad:=Finset.univ.filter (fun u=>¬regular r u)
    ((|recordVacancy E r A-(∏i,independent (r i) E.α E.β E.H)*refVacancies E normal A|:ℚ):ℝ) ≤
      (3*(2:ℝ)^A.card*envelope n E.H (2*Fintype.card ι+2*A.card))*((4:ℝ)^Fintype.card ι/(n:ℝ)^prescribed r)+
      ((|∑u∈bad,active u|:ℚ):ℝ)+((|∑u∈bad,formal u|:ℚ):ℝ)+
      (((Fintype.card ι:ℚ)^2*A.card*((4*E.H)^Fintype.card ι/(n:ℚ)^(prescribed r+1))*|refVacancies E normal A|:ℚ):ℝ) := by
  intro normal active formal bad
  let P u:=freeAxes n (R n) (oldMarks r u) (newMarks r u) A.toList
  let fw u:=coefficient r u*formalEntry E.α E.β E.H r u
  have bound:=forced_axis_residual r E.α E.β E.H ai.1 ai.2 bi.1 bi.2 E.width E.positive (fun i=>dirs_nonzero _ (hd i)) A initial
  have splitB:=partition_loss (regular r) P active fw (coefficient r) (refVacancies E normal A) _
    (fun u hu=>by dsimp [active];rw [HostProbe.forced_family_zero E _ _ A hu,mul_zero])
    (fun u hu=>by simp only [fw,hu,zero_mul]) bound
  let F:=admissibleEntries r A
  have aeq : (∑u∈Finset.univ\F,active u)=(∑u∈bad,active u):=splitB.1
  have fle : |∑u∈Finset.univ\F,formal u| ≤ |∑u∈bad,formal u|+
      (Fintype.card ι:ℚ)^2*A.card*((4*E.H)^Fintype.card ι/(n:ℚ)^(prescribed r+1))*|refVacancies E normal A|:=splitB.2
  have r0:=real_gated_records E law ai bi small hh r hd A slot off axes dim
  change _≤_+((|∑u∈Finset.univ\F,active u|:ℚ):ℝ)+((|∑u∈Finset.univ\F,formal u|:ℚ):ℝ) at r0
  rw [aeq] at r0
  have up:=(Rat.cast_le (K:=ℝ)).mpr fle
  rw [Rat.cast_add] at up
  exact r0.trans ((add_le_add_right up _).trans_eq (add_assoc _ _ _).symm)

end
end NoFourCircle.HostFrozenLine
