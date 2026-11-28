import NoFourOnACircleV3_2_PhysicalFixedRoots

/-! # Root-generated finite record inventory and its original-order resource count -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Coordinates are allocated once, also when both candidate roots are equal. -/
def sides {r} (p : Site) (u v : Direction→Bool) : List (Selector r)→Finset (Index r)×Finset (Index r)
  | []=>((indexes r u).toFinset,(indexes r v).toFinset)
  | s::T=>let rest:=sides p u v T
          if s.root=p then (insert s.i rest.1,rest.2) else (rest.1,insert s.i rest.2)

theorem side_keys {r} (p q : Site) (u v : Direction→Bool) (T : List (Selector r)) (root : ∀s∈T,s.root=p ∨ s.root=q) :
    let U:=(sides p u v T).1;let V:=(sides p u v T).2
    (∀i∈indexes r u,i∈U) ∧ (∀i∈indexes r v,i∈V) ∧
    (∀s∈T,(s.root=p∧s.i∈U) ∨ (s.root=q∧s.i∈V)) := by
  induction T with
  | nil => exact ⟨fun _ hi=>List.mem_toFinset.mpr hi,fun _ hi=>List.mem_toFinset.mpr hi,by simp⟩
  | cons s T ih =>
    obtain ⟨left,right,more⟩:=ih (fun a ha=>root a (List.mem_cons_of_mem s ha))
    by_cases hs:s.root=p
    · simp only [sides,if_pos hs]
      refine ⟨fun i hi=>Finset.mem_insert_of_mem (left i hi),right,?_⟩
      intro a ha;rcases List.mem_cons.mp ha with rfl|ha
      · exact Or.inl ⟨hs,Finset.mem_insert_self ..⟩
      · rcases more a ha with ⟨root,hit⟩|⟨root,hit⟩
        · exact Or.inl ⟨root,Finset.mem_insert_of_mem hit⟩
        · exact Or.inr ⟨root,hit⟩
    · simp only [sides,if_neg hs]
      refine ⟨left,fun i hi=>Finset.mem_insert_of_mem (right i hi),?_⟩
      intro a ha;rcases List.mem_cons.mp ha with rfl|ha
      · exact Or.inr ⟨(root _ List.mem_cons_self).resolve_left hs,Finset.mem_insert_self ..⟩
      · rcases more a ha with ⟨root,hit⟩|⟨root,hit⟩
        · exact Or.inl ⟨root,hit⟩
        · exact Or.inr ⟨root,Finset.mem_insert_of_mem hit⟩

theorem domain_size {r} (p q : Site) (u v : Direction→Bool) (T : List (Selector r)) :
    let U:=(sides p u v T).1;let V:=(sides p u v T).2
    Fintype.card (Slots p q U V)≤(indexes r u).length+(indexes r v).length+T.length := by
  have cards : (sides p u v T).1.card+(sides p u v T).2.card≤(indexes r u).length+(indexes r v).length+T.length := by
    induction T with
    | nil => exact (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)).trans (by simp)
    | cons s T ih =>
      have a:=Finset.card_insert_le s.i (sides p u v T).1
      have b:=Finset.card_insert_le s.i (sides p u v T).2
      by_cases hs:s.root=p <;> simp only [sides,hs,if_true,if_false,List.length_cons] <;> omega
  intro U V
  rw [Fintype.card_coe]
  exact (Finset.card_union_le (face p U) (face q V)).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans cards)

theorem index_mem {r} (i : Index r) (u : Direction→Bool) (hu : u (direction r i)=true) : i∈indexes r u :=
  List.mem_filter.mpr ⟨List.mem_finRange i,hu⟩

theorem real_axis_pair {c n} (E : Construction c n) (m : Model) (dm : m.dirs=inventory (R n))
    (i : Index (R n)) (z : ℤ) (e f : Chord)
    (eOn : e∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (fOn : f∈reflectedPairs (grid n) (heavyB (R n)) (PaperPattern.Rejection.Pools.axis (point (direction (R n) i)) z))
    (T : List (Selector (R n))) (roots : ∀s∈T,s.root=e.1 ∨ s.root=f.1) :
    let keep:=keepForced (direction (R n) i)
    let U:=(sides e.1 keep keep T).1;let V:=(sides e.1 keep keep T).2
    let M:=asExperiment E
    ∃ he : Forced n e.1 f.1 U V e,∃hf : Forced n e.1 f.1 U V f,
      Fintype.card (Slots e.1 f.1 U V)≤10+T.length ∧
      (∀F : Table n e.1 f.1 U V,(twoRootAxes e f keep keep F).length≤20) ∧
      (∑j∈M.atoms,M.law.mass j*eval (M.first j) (M.second j)
        (fixedOrder (grid n) m.heavy (times (keptRoot m n e keep) (keptRoot m n f keep)) (T.map Selector.test)))=
        ∑F : Table n e.1 f.1 U V,twoRootCoefficient he hf m keep keep F*signedLeaves F (recordVacancy E (demands n e.1 f.1 U V F)) T (twoRootAxes e f keep keep F) := by
  intro keep U V M
  obtain ⟨l,r,t⟩:=side_keys e.1 f.1 keep keep T roots
  have lu (k) (hk : k∈U) : key e.1 k∈merged e.1 f.1 U V:=Finset.mem_union_left _ (Finset.mem_image_of_mem (key e.1) hk)
  have rv (k) (hk : k∈V) : key f.1 k∈merged e.1 f.1 U V:=Finset.mem_union_right _ (Finset.mem_image_of_mem (key f.1) hk)
  have covered (s) (hs : s∈T) : key s.root s.i∈merged e.1 f.1 U V :=by
    rcases t s hs with ⟨eq,hw⟩|⟨eq,hw⟩
    · rw [eq];exact lu _ hw
    · rw [eq];exact rv _ hw
  have own:=index_mem i keep (by simp [keep,keepForced])
  let he:=physicalForcing i z e eOn e.1 f.1 U V (lu i (l i own))
  let hf:=physicalForcing i z f fOn e.1 f.1 U V (rv i (r i own))
  have small:=kept_index_count (R n) (direction (R n) i)
  change (indexes (R n) keep).length≤5 at small
  refine ⟨he,hf,(domain_size e.1 f.1 keep keep T).trans (by omega),
    fun F=>paper_axis_rank e f _ _ F,?_⟩
  exact physical_fixed_roots E m dm e f U V he hf keep keep (fun k h=>lu k (l k h)) (fun k h=>rv k (r k h)) T covered

end
end NoFourCircle.ThirdLayer.MergedRootLines
