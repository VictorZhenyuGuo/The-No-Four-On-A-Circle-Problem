import NoFourOnACircleV3_3_HostGatedRecords
import NoFourOnACircleV3_3_HostRecordCosts
import NoFourOnACircleV3_3_HostVacancyBudget

/-! # Absorbing every regular line-record summand at its prescribed scale -/
namespace NoFourCircle.HostFrozenLine
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.PopulationTransfer TwoColourPopulation HostProbe
open RootTestGeometry FirstSource FirstDirections PaperScale SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable

theorem entry_arity {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (u : ∀i,Entry (r i)) : arity r u≤2*Fintype.card ι := by
  rw [dimension]
  have each (i : ι) : size (u i).1 (u i).2≤2 := by
    cases (u i).1 <;> cases (u i).2 <;> simp [size]
  exact (Finset.sum_le_sum (fun i _=>each i)).trans_eq (by simp [mul_comm])

theorem regular_cost {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (F : Finset (∀i,Entry (r i))) (A : Finset Axis)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (hh : (100:ℝ)≤E.H)
    (hd : ∀i,(r i).d∈dirs (R n)) :
    let m:=Fintype.card ι
    let q:=A.card
    ∑u∈F,(|coefficient r u|:ℚ)*entryError E r u A ≤
      (3*(2:ℝ)^q*envelope n E.H (2*m+2*q))*((4:ℝ)^m/(n:ℝ)^prescribed r) := by
  intro m q
  let C:=3*(2:ℝ)^q*envelope n E.H (2*m+2*q)
  have nn : 0<(n:ℝ):=by exact_mod_cast E.positive
  have cp : 0≤C:=by unfold C envelope;positivity
  have all (u : ∀i,Entry (r i)) : entryError E r u A≤C/(n:ℝ)^(arity r u) := by
    have bound:=all_subset_errors E (oldMarks r u) (newMarks r u) A ai bi hh
    have len : (oldMarks r u).length+(newMarks r u).length=arity r u := by simp [oldMarks,newMarks,arity]
    rw [len] at bound
    have mono:=envelope_mono n (H:=(E.H:ℝ)) (by exact_mod_cast E.width) (Nat.add_le_add_right (entry_arity r u) (2*q))
    exact div_le_div_of_nonneg_right (bound.trans (mul_le_mul_of_nonneg_left mono (by positivity))) (pow_nonneg nn.le _)
  let mass (u : ∀i,Entry (r i)):= (|coefficient r u|:ℚ)/(n:ℚ)^(arity r u)
  have cmp : ∑u∈F,(|coefficient r u|:ℚ)*entryError E r u A≤C*∑u∈F,(mass u:ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    apply (mul_le_mul_of_nonneg_left (all u) (by positivity : 0≤((|coefficient r u|:ℚ):ℝ))).trans_eq
    dsimp only [mass];push_cast;ring
  have sz:=full_cost r E.positive (fun i=>dirs_nonzero _ (hd i))
  have pay : (∑u∈F,(mass u:ℝ))≤(4:ℝ)^m/(n:ℝ)^prescribed r := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun u _ _=>by dsimp [mass];positivity)).trans
    have total : (∑u,mass u)≤(4:ℚ)^m/(n:ℚ)^prescribed r:=by simpa only [mass,coefficient,dimension] using sz
    have z:=(Rat.cast_le (K:=ℝ)).mpr total
    push_cast at z
    exact z
  exact cmp.trans (mul_le_mul_of_nonneg_left pay cp)

/-- The normalized regular loss for the full signed record expansion,
plus only the two unnormalized exceptional sums. -/
theorem gated_record_cost {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host)
    (hd : ∀i,(r i).d∈dirs (R n)) (A : Finset Axis) (normal : Axis→GridPoint) (F : Finset (∀i,Entry (r i)))
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (hh : (100:ℝ)≤E.H)
    (entry : ∀u∈F,((|vacancyMass E (oldMarks r u) (newMarks r u) A-referenceEntry E r u*refVacancies E normal A|:ℚ):ℝ)≤entryError E r u A) :
    let m:=Fintype.card ι
    let q:=A.card
    let active:=fun u=>coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) A
    let formal:=fun u=>coefficient r u*referenceEntry E r u*refVacancies E normal A
    ((|recordVacancy E r A-(∏i,independent (r i) E.α E.β E.H)*refVacancies E normal A|:ℚ):ℝ) ≤
      (3*(2:ℝ)^q*envelope n E.H (2*m+2*q))*((4:ℝ)^m/(n:ℝ)^prescribed r)+
      ((|∑u∈Finset.univ\F,active u|:ℚ):ℝ)+((|∑u∈Finset.univ\F,formal u|:ℚ):ℝ) :=
  (gated_record_bound E r hd A normal F entry).trans
    (add_le_add (add_le_add (regular_cost E r F A ai bi hh hd) le_rfl) le_rfl)

end
end NoFourCircle.HostFrozenLine
