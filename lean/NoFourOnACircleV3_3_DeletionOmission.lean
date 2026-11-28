import NoFourOnACircleV3_3_UnionCap

/-! The deletion statistic forces a loss for every admissible subset of an
actual three-layer outcome. -/
namespace NoFourCircle.ActualDeletion
open ThirdGraph ThirdLayer ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open ThirdLayer.ThirdSpread ThirdLayer.TwoAxisRoots SquareDeletion TwoColourPopulation
open DeletionConcentration FirstSource
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem block_omission {A : Finset GridPoint} {b : List GridPoint}
    (legal : IsAdmissible A.toList) (hb : PackingLaw.CollinearBlock b) :
    ∃p∈b, p∉A := by
  by_contra! h
  match b with
  | [p,q,r,s] =>
    exact legal.2 p (Finset.mem_toList.mpr (h p (by simp)))
      q (Finset.mem_toList.mpr (h q (by simp))) r (Finset.mem_toList.mpr (h r (by simp)))
      s (Finset.mem_toList.mpr (h s (by simp)))
      ((forbidden_iff_geometry p q r s).mpr ⟨hb.1, Or.inl hb.2⟩)
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => exact hb

/-- Every admissible subset must omit a hitting set for all collinear
quadruples of any specified subset T. -/
theorem finite_admissible_plus_deletion (full T A : Finset GridPoint)
    (tf : T⊆full) (af : A⊆full) (legal : IsAdmissible A.toList) :
    A.card + PackingLaw.deletionNumber T.toList ≤ full.card := by
  let hits := (full \ A).toList
  have cover : Deletion.HitsAll (PackingLaw.blocks T.toList) hits := by
    intro b hb
    obtain ⟨p,hp,off⟩ := block_omission legal (PackingLaw.mem_blocks.mp hb).2
    have pt := Finset.mem_toList.mp ((PackingLaw.mem_blocks.mp hb).1.subset hp)
    exact ⟨p,hp,Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨tf pt,off⟩)⟩
  have bound := PackingLaw.deletion_le_hits T.toList hits cover
  have len : hits.length = full.card-A.card := by
    rw [Finset.length_toList,Finset.card_sdiff_of_subset af]
  have card := Finset.card_le_card af
  omega

variable {c : ℝ} {n : ℕ} (E : Construction c n) (w : MomentPaperWindow E)
  (degrees : (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n)

theorem old_subset_actual (o : (actualUnion E w degrees).Ω) :
    selected true (E.population.outcome o.1) ⊆ ((actualUnion E w degrees).outcome o).image point := by
  intro p hp
  apply Finset.mem_image.mpr
  refine ⟨loc p, ?_, rfl⟩
  apply Finset.mem_union_left
  change loc p ∈ ((asExperiment E).first o.1).toFinset ∪ ((asExperiment E).second o.1).toFinset
  rcases Finset.mem_union.mp hp with hp | hp
  · apply Finset.mem_union_left
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,List.mem_toFinset.mp hp,rfl⟩)
  · apply Finset.mem_union_right
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,List.mem_toFinset.mp hp,rfl⟩)

/-- The paper's deterministic size loss for every admissible subset of every
actual three-layer outcome, with the literal finite Thiele cap. -/
theorem actual_admissible_size (o : (actualUnion E w degrees).Ω) (A : Finset GridPoint)
    (inside : A⊆((actualUnion E w degrees).outcome o).image point) (legal : IsAdmissible A.toList) :
    A.card + PackingLaw.deletionNumber (selected true (E.population.outcome o.1)).toList ≤ (5*n-3)/2 := by
  have bound := finite_admissible_plus_deletion _ _ A (old_subset_actual E w degrees o) inside legal
  rw [Finset.card_image_of_injective _ point_inj] at bound
  exact bound.trans (actual_union_cap E w degrees o)

end
end NoFourCircle.ActualDeletion
