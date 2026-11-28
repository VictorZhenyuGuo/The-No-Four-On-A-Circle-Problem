import NoFourOnACircleV3_3_HostGatedRecordCost
import NoFourOnACircleV3_3_HostFreeQueryAxes

namespace NoFourCircle.HostFrozenLine
open TwoColourPopulation MomentVacancy HostProbe ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.PopulationTransfer
open FirstDirections FirstSource PaperScale SecondGraph
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000

/-- All regular entry branches except those where the prescribed old
and new labels already occupy the queried axis. -/
def admissibleEntries {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (A : Finset Axis) : Finset (∀i,Entry (r i)) :=
  Finset.univ.filter (fun u=>regular r u ∧freeAxes n (R n) (oldMarks r u) (newMarks r u) A.toList)

private theorem marks_cut {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (r : ι→Demand n host) (u : ∀i,Entry (r i))
    (dim : arity r u≤R n) : ((oldMarks r u).toFinset∪(newMarks r u).toFinset).card+4≤(B n)^10001 := by
  have card:= (Finset.card_union_le (oldMarks r u).toFinset (newMarks r u).toFinset).trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _))
  have len : (oldMarks r u).length+(newMarks r u).length=arity r u:=by simp [arity,oldMarks,newMarks]
  have rk:=E.window.rank
  have rp:=E.window.positiveR
  have r4 : R n+4≤B n:=by nlinarith [Nat.one_le_pow 2 (R n) rp]
  exact (by omega : ((oldMarks r u).toFinset∪(newMarks r u).toFinset).card+4≤B n).trans
    (Nat.le_self_pow (by decide : 10001≠0) _)

/-- The actual record comparison at the original finite parameters. The
regular part uses no probabilistic or combinatorial input beyond the
constructed two-layer law. The signed exceptional remainders retain
all query information and the physical normalization. -/
theorem real_gated_records {ι : Type*} [Fintype ι] {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E)
    (ai : 0≤E.α ∧ E.α≤1) (bi : 0≤E.β ∧ E.β≤1) (small : 2*W E.H≤n)
    (hh : (100:ℝ)≤E.H) (r : ι→Demand n host) (hd : ∀i,(r i).d∈dirs (R n))
    (A : Finset Axis) (slot : Axis→SecondGraph.Dir (R n)) (off : Axis→ℤ)
    (axes : ∀a∈A,a=PaperPattern.Rejection.Pools.axis (point (direction (R n) (slot a))) (off a))
    (dim : 2*Fintype.card ι+2*A.card≤R n) :
    let normal:=fun a=>point (direction (R n) (slot a))
    let active:=fun u=>coefficient r u*vacancyMass E (oldMarks r u) (newMarks r u) A
    let formal:=fun u=>coefficient r u*referenceEntry E r u*refVacancies E normal A
    let F:=admissibleEntries r A
    ((|recordVacancy E r A-(∏i,independent (r i) E.α E.β E.H)*refVacancies E normal A|:ℚ):ℝ) ≤
      (3*(2:ℝ)^A.card*envelope n E.H (2*Fintype.card ι+2*A.card))*((4:ℝ)^(Fintype.card ι)/(n:ℝ)^prescribed r)+
      ((|∑u∈Finset.univ\F,active u|:ℚ):ℝ)+((|∑u∈Finset.univ\F,formal u|:ℚ):ℝ) := by
  intro normal active formal F
  apply gated_record_cost E r hd A normal F ai bi hh
  intro u hu
  obtain ⟨reg,free⟩:=(Finset.mem_filter.mp hu).2
  have order:=(Nat.add_le_add_right (entry_arity r u) (2*A.card)).trans dim
  have ok : PaperCompatible n (R n) (markSet (oldMarks r u)) (markSet (newMarks r u)) := by
    simp only [markSet,oldMarks,newMarks,List.map_map,show point ∘ loc=id from rfl,List.map_id]
    exact reg.2.2.1
  exact vacancy_entry E law ai bi r hd u reg slot off A axes free order small (marks_cut E r u (by omega))
    (clean_of_free _ _ ok A free)


end
end NoFourCircle.HostFrozenLine
