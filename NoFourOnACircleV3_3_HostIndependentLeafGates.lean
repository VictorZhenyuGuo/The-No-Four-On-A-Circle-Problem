import NoFourOnACircleV3_3_HostSharedTrialResponse
import NoFourOnACircleV3_3_HostPhysicalLeafAxes

/-! # Exact regular host independent vacancy factors -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale HostFrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

def regularTestAxes {r n host p q U V} (F : @Table r n host p q U V) (A : List Axis) (T : List (Selector r)) :=
  (∀s∈T,Disjoint A.toFinset (selectedAxes F s).toFinset) ∧
  T.Pairwise (fun s t=>Disjoint (selectedAxes F s).toFinset (selectedAxes F t).toFinset)

/-- On the regular tuples the occupied ordinary tests factor exactly.
The initial vacancy set is already deduplicated, including the common
compulsory bisector; only accidental coincidences with additional tests
are excluded in this statement. -/
theorem regular_leaf_value {c n host p q U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p q U V)
    (T : List (Selector (R n))) (A : List Axis) (reg : regularTestAxes F A T) :
    signedLeaves F (modelVacancies E) T A=modelVacancies E A.toFinset*
      (T.map (fun s=>1-modelVacancies E (selectedAxes F s).toFinset)).prod := by
  induction T generalizing A with
  | nil =>simp [signedLeaves]
  | cons s T ih =>
    obtain ⟨cross,intern⟩:=reg
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp intern
    have old:=fun t ht=>cross t (List.mem_cons_of_mem s ht)
    have new (t) (ht : t∈T) : Disjoint (A++selectedAxes F s).toFinset (selectedAxes F t).toFinset := by
      rw [List.toFinset_append,Finset.disjoint_union_left];exact ⟨old t ht,head t ht⟩
    rw [signedLeaves,ih A ⟨old,tail⟩,ih _ ⟨new,tail⟩]
    have combine : modelVacancies E (A++selectedAxes F s).toFinset=modelVacancies E A.toFinset*modelVacancies E (selectedAxes F s).toFinset := by
      simp only [modelVacancies,HostFrozenLine.Local.modelVacancies,List.toFinset_append,Finset.prod_union (cross s List.mem_cons_self)]
    rw [combine,List.map_cons,List.prod_cons];ring

theorem regular_leaf_slot {c n host p q U V} (E : HostPopulation.Construction c n host) (F : @Table (R n) n host p q U V) (s : Selector (R n)) :
    1-modelVacancies E (selectedAxes F s).toFinset=((selectedAxes F s).map (HostTransfer.modelData E).model.occupancy).sum := by
  have len:=selected_length F s
  cases h:selectedAxes F s with
  | nil=>simp [modelVacancies,HostFrozenLine.Local.modelVacancies]
  | cons a v=>rw [h,List.length_cons] at len;obtain rfl : v=[]:=List.length_eq_zero_iff.mp (by omega);simp [modelVacancies,HostFrozenLine.Local.modelVacancies];rfl

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
