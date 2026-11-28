import NoFourOnACircleV3_2_MovingAxisProfile

/-! # A finite inventory of moving-axis profiles covers actual labelled record tables -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy MomentVacancy
open PaperScale FrozenLine TwoColourPopulation RootTestVariance FixedOrder SquareReference LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

def tableCells {r n : ℕ} {p q U V} (addr : Corner→Option (@Slots r p q U V)) (k : Corner) : Finset GridPoint :=
  match addr k with
  | none => ∅
  | some j => carrier n p q U j.val

theorem short_cells {r n p q U V} (addr : Corner→Option (@Slots r p q U V)) (k : Corner) :
    (tableCells (n:=n) addr k).card≤n := by
  cases h:addr k with
  | none => simp [tableCells,h]
  | some j =>
    rw [tableCells,h]
    exact (List.toFinset_card_le _).trans (line_choice_count _ _ (dirs_nonzero _ (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)))

def anchorPool (p q : Site) (pins : Finset Site) :=insert p (insert q pins)

theorem anchor_size (p q : Site) (pins : Finset Site) : (anchorPool p q pins).card≤pins.card+2 :=by
  exact (Finset.card_insert_le ..).trans (by have:=Finset.card_insert_le q pins;omega)

theorem labelled_needed {r n p q U V} (P F : @Table r n p q U V) {tag z} (hit : labelled F tag z) :
    z∈needed (demands n p q U V P) F :=by
  obtain ⟨j,y,lab,h⟩:=hit
  apply (needed_iff _ _ _).mpr;refine ⟨j,y.val,?_,h⟩
  cases tag
  · change (F j).1=some y at lab
    exact List.mem_append_left _ (by simp [points,lab])
  · change (F j).2=some y at lab
    exact List.mem_append_right _ (by simp [points,lab])

/-- The address and anchor inventories depend only on the original pair of
roots, the compulsory pins and the geometrically merged table. No free site is
ever passed into the address of its own profile. -/
def profileHit {r n p q U V} (P F : @Table r n p q U V) (holes : Finset Corner)
    (addr : Corner→Option (Slots p q U V)) (anchors : Corner→Site) :=
  let pins:=desired (demands n p q U V P)
  ∃x∈unseenProfiles (tableCells (n:=n) addr) holes (point ∘ anchors) pins,
    marksOf holes x⊆needed (demands n p q U V P) F

theorem profile_witness {r n p q U V} (P F : @Table r n p q U V)
    (v : Corner→Site) (I : Finset Corner) (relation : axisRelation (point ∘ v))
    (distinct : Set.InjOn v (I:Set Corner))
    (source : ∀k∈I,∃tag,labelled F tag (v k)) (outside : ∀k∉I,v k=p ∨ v k=q)
    (fresh : ∃k∈I,v k∉desired (demands n p q U V P)) :
    ∃(holes : Finset Corner) (addr : Corner→Option (Slots p q U V)) (anchor : Corner→Site),
      holes.Nonempty ∧ holes⊆I ∧ (∀k,anchor k∈anchorPool p q (desired (demands n p q U V P))) ∧ profileHit P F holes addr anchor :=by
  let pins:=desired (demands n p q U V P)
  let holes:=I.filter (fun k=>v k∉pins)
  have sub : holes⊆I:=Finset.filter_subset .. 
  have akey (k : Corner) : ∃a : Option (Slots p q U V), k∈holes→point (v k)∈tableCells (n:=n) (fun _=>a) k :=by
    by_cases hit:k∈holes
    · obtain ⟨_,j,z,_,eq⟩:=source k (sub hit)
      exact ⟨some j,fun _=>eq ▸z.prop⟩
    · exact ⟨none,fun h=>(hit h).elim⟩
  choose addr addrIn using akey
  let anchor (k : Corner):=if k∈holes then p else v k
  obtain ⟨t,ti,out⟩:=fresh
  refine ⟨holes,addr,anchor,⟨t,Finset.mem_filter.mpr ⟨ti,out⟩⟩,sub,?_,point ∘ v,?_,?_⟩
  · intro k
    by_cases hole:k∈holes
    · simp [anchor,hole,anchorPool]
    by_cases member:k∈I
    · have pin : v k∈pins:=by by_contra no;exact hole (Finset.mem_filter.mpr ⟨member,no⟩)
      rw [show anchor k=v k from if_neg hole];exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem pin)
    · rcases outside k member with e|e <;> simp [anchor,hole,anchorPool,e]
  · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,relation⟩,?_,?_⟩
    · intro k;by_cases h:k∈holes
      · rw [if_pos h];exact addrIn k h
      · simp [h,anchor]
    · intro i hi j hj eq;exact distinct (sub hi) (sub hj) eq
    · apply Finset.disjoint_left.mpr;intro z hz h
      obtain ⟨k,kh,rfl⟩:=Finset.mem_image.mp h
      exact (Finset.mem_filter.mp kh).2 hz
  · intro z hz;obtain ⟨k,kh,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨_,h⟩:=source k (sub kh)
    exact labelled_needed P F h

end
end NoFourCircle.ThirdLayer.MergedRootLines
