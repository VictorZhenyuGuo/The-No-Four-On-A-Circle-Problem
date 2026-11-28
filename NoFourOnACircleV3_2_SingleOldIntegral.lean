import NoFourOnACircleV3_2_SingleReferenceTables
import NoFourOnACircleV3_2_SingleReference

/-! # The two old-label branches sum to the original single conditional reference -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale FrozenLine
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem single_old_integral {c n} (E : Construction c n) (p : Site) (pg : p∈grid n) (U : Finset (Index (R n)))
    (i : Index (R n)) (hi : i∈U) (z : carrier n p p U (firstSlot p p U ∅ ⟨i,hi⟩).val)
    (T : List (Selector (R n))) (all : ∀j∈indexes (R n) (keepForced (direction (R n) i)),j∈U)
    (sub : T.Sublist (oneSelectors p (direction (R n) i) (List.finRange (inventory (R n)).length))) (inU : ∀s∈T,s.i∈U) :
    let b:=direction (R n) i;let k:=firstSlot p p U ∅ ⟨i,hi⟩;let role tag:=singleOldRole p U k z tag b T
    let m:=model E;let axis:=ProbeGraph.axisOf p (loc z.val)
    (∑F : Table n p p U ∅,tableLaw E F*((1-m.occupancy axis)*(2*m.G p)⁻¹*∑tag : Bool,roleTablePay E p U (role tag) F))=
      singleRetained E p b (.old (loc z.val))*positiveProduct E T :=by
  intro b k role m axis
  have h tag : (2*m.G p)⁻¹*(∑F : Table n p p U ∅,tableLaw E F*roleTablePay E p U (role tag) F)=
      ((if tag then E.β else E.α)/(n:ℚ))*retainedReference m p (.partner b tag (loc z.val)) b*positiveProduct E T:=single_old_branch E p pg U i hi z tag T all sub inU
  let free:=1-m.occupancy axis
  have gather : (∑F : Table n p p U ∅,tableLaw E F*((1-m.occupancy axis)*(2*m.G p)⁻¹*∑tag : Bool,roleTablePay E p U (role tag) F))=
      free*∑tag : Bool,((2*m.G p)⁻¹*∑F : Table n p p U ∅,tableLaw E F*roleTablePay E p U (role tag) F) :=by
    simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro t _;apply Finset.sum_congr rfl;intro F _;dsimp only [free];ring
  rw [gather];simp_rw [h];rw [Fintype.sum_bool]
  dsimp only [free,axis,m,b,singleRetained,RootCondition.lift];simp only [ite_true,Bool.false_eq_true,ite_false];ring

end
end NoFourCircle.ThirdLayer.MergedRootLines
