import NoFourOnACircleV3_3_HostOrdinaryTableProduct
import NoFourOnACircleV3_2_OneRootInventory

/-! # Actual host ordinary selections on one root -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open RootTestGeometry FirstDirections FirstSource TwoColourPopulation PaperScale HostFrozenLine
open PopulationTransfer MomentVacancy SquareReference SecondGraph FixedOrder TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable
export MergedRootLines (single_slot_product single_original frozen_original)

theorem single_selection {c n host} (E : HostPopulation.Construction c n host) (p : Site) (U : Finset (Index (R n))) (b : Direction)
    (T : List (Selector (R n))) (nd : (T.map ticket).Nodup) (ord : ∀s∈T,keepForced b (direction (R n) s.i)=false)
    (own : ∀s∈T,s.root=p ∧s.i∈U) :
    (∏i : U,selectedMass E p b T i.val)=positiveProduct E T :=by
  have raw:=raw_selected_product E p p U ∅ b T nd ord (fun s hs=>by obtain ⟨eq,_⟩:=own s hs;rw [eq];simp [pivot])
    (fun s hs=>by obtain ⟨eq,mem⟩:=own s hs;rw [eq];exact (firstSlot p p U ∅ ⟨_,mem⟩).prop)
  rw [single_slot_product] at raw
  simpa only [first_pivot] using raw

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
