import NoFourOnACircleV3_2_ActualObstructions
namespace NoFourCircle.SquareDeletion
open ThirdLayer ThirdLayer.ThirdSpread ThirdLayer.SquareReference ThirdLayer.TwoAxisRoots ThirdLayer.PopulationTransfer
open FirstLineGraph FirstDirections FirstSource PaperScale TwoColourPopulation ThirdGraph JointPattern
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 600000

def restrictedFamily (n r : ℕ) := ordinaryFamily n r∪exceptionalShapes n r

def admissibleRestricted (n : ℕ) (S : Finset ThirdLayer.Site) : Prop :=
  S⊆grid n ∧ ∀Z⊆S,Z.card=4 → ¬(straight Z ∨ hasBases n Z)

theorem remove_one (S : Finset ThirdLayer.Site) (A : Finset (Finset ThirdLayer.Site)) :
    ∃W⊆S, (S.card:ℤ)-(A.filter (fun z=>z⊆S)).card≤W.card ∧
      ∀z∈A,z.Nonempty→¬z⊆W := by
  let K:=(A.filter (fun z=>z⊆S)).filter Finset.Nonempty
  let f:K→ThirdLayer.Site:=fun z=>(Finset.mem_filter.mp z.prop).2.choose
  let D:=Finset.univ.image f
  refine ⟨S\D,Finset.sdiff_subset,?_,?_⟩
  · have cnt:=Finset.card_image_le (s:=Finset.univ) (f:=f)
    rw [Finset.card_univ,Fintype.card_coe] at cnt
    have sub:=Finset.card_le_card (Finset.filter_subset Finset.Nonempty (A.filter (fun z=>z⊆S)))
    have bounds:=Finset.le_card_sdiff (s:=D) (t:=S)
    change D.card≤K.card at cnt
    change K.card≤_ at sub
    omega
  · intro z hz nz sub
    let k : K:=⟨z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,sub.trans Finset.sdiff_subset⟩,nz⟩⟩
    have here:f k∈z:=(Finset.mem_filter.mp k.prop).2.choose_spec
    exact (Finset.mem_sdiff.mp (sub here)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ k))

end
end NoFourCircle.SquareDeletion
