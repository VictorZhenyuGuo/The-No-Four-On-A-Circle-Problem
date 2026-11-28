import NoFourOnACircleV3_3_HostSelectorSlices
import NoFourOnACircleV3_2_SingleRoot

/-! # The exact one-root cutoff on the actual host population -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph FirstDirections PaperScale PopulationTransfer SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

theorem single_physical {c n host} (E : HostPopulation.Construction c n host) (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs)
    (v : RootCondition) (ok : v.support n b) (p : ThirdLayer.Site) (k : ℕ) :
    let m:=(HostTransfer.modelData E).model
    let Z:=∑o∈HostTransfer.atoms E,E.population.mass o*(if v.event b (HostTransfer.first E o) (HostTransfer.second E o) then m.actual (HostTransfer.first E o) (HostTransfer.second E o) p else 0)
    let P:=singlePoly m n p b v k
    |Z-predicted (P false) (HostTransfer.cylinder E)|≤predicted (P true) (HostTransfer.cylinder E) := by
  intro m Z P
  let J:=remainingSlots p (keepForced b) m.dirs
  let B:=singleBase m n p b v
  have each (o : E.population.Ω) :
      let S:=HostTransfer.first E o
      let T:=HostTransfer.second E o
      |(if v.event b S T then m.actual S T p else 0)-eval S T (P false)|≤eval S T (P true) := by
    intro S T
    have h : History n m S T:=HostTransfer.physical_history E m rfl o
    have binary (t) (ht : t∈J) : obstruction (grid n) m.heavy S T t=0 ∨ obstruction (grid n) m.heavy S T t=1 := by
      have d:=rem_dir _ _ m.dirs t ht
      apply obstruction_zero_or_one
      · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.first | exact h.second
      · cases t.label <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> first | exact h.line₁ _ _ d | exact h.line₂ _ _ d
    have s:=seed_eval h b hb v ok
    have real : (if v.event b S T then m.actual S T p else 0)=eval S T (B false)*noObstructions (grid n) m.heavy S T J := by
      rw [free_split h p b];simp only [B,singleBase,selectedFree,Bool.false_eq_true,ite_false,eval_times,s]
      split <;> ring
    have pos : eval S T (B true)=|eval S T (B false)| := by
      simp only [B,singleBase,selectedFree,Bool.false_eq_true,ite_false,ite_true,eval_times,s,free_abs h]
      split <;> simp
    rw [real]
    apply (cutoff_error_signed _ _ (B false) J k S T h.first h.second h.axes binary).trans_eq
    change |eval S T (orderPoly (grid n) m.heavy (B false) J k)|=eval S T (orderPoly (grid n) m.heavy (B true) J k)
    rw [order_eval _ _ _ _ _ _ _ h.first h.second h.axes,order_eval _ _ _ _ _ _ _ h.first h.second h.axes,abs_mul,
      elementary_choose _ _ binary,abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) _),pos]
  dsimp only [Z]
  rw [←HostTransfer.polynomial_joint_mean,←HostTransfer.polynomial_joint_mean,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro o _
  rw [←mul_sub,abs_mul,abs_of_nonneg (E.population.nonneg o)]
  exact mul_le_mul_of_nonneg_left (each o) (E.population.nonneg o)

def singleMoment {c n host} (E : HostPopulation.Construction c n host) (p : Site) (b : Direction) (v : RootCondition) : ℚ :=
  ∑o∈HostTransfer.atoms E,E.population.mass o*(if v.event b (HostTransfer.first E o) (HostTransfer.second E o) then
    (HostTransfer.modelData E).model.actual (HostTransfer.first E o) (HostTransfer.second E o) p else 0)

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
