import NoFourOnACircleV3_2_CleanDemands
import NoFourOnACircleV3_2_NaturalRootTable

/-! # Transversality and external marks on the actual merged line inventory -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots AxisVacancy FrozenLine
open PaperScale Local PopulationTransfer MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

theorem key_at_point {r n p q U V} (k : @Slots r p q U V) (x : GridPoint) (hx : x∈carrier n p q U k.val) :
    key (loc x) k.val.1=k.val := by
  have along : aligned (direction r k.val.1) (pivot p q U k.val) (loc x)=true:=(List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  apply Eq.trans (b:=key (pivot p q U k.val) k.val.1) _ (canonical_key p q U V k.val k.prop)
  exact Prod.ext rfl ((intercept_iff ..).mpr along).symm

theorem distinct_supports {r n p q U V} (F : @Table r n p q U V) (i j : Slots p q U V) (ne : i≠j) :
    transverse (demands n p q U V F) i j ∨ Disjoint (carrier n p q U i.val) (carrier n p q U j.val) := by
  by_cases h:i.val.1=j.val.1
  · right;apply Finset.disjoint_left.mpr;intro x hi hj
    have a:=key_at_point i x hi;have b:=key_at_point j x hj
    rw [h] at a
    exact ne (Subtype.ext (a.symm.trans b))
  · left;exact sub_ne_zero.mpr (different _ _ _ h)

def sharedSites {r} (n : ℕ) (p q : Site) (U V : Finset (Index r)) : Finset GridPoint :=
  (Finset.univ:Finset (Slots p q U V×Slots p q U V)).biUnion (fun e=>
    if e.1=e.2 then ∅ else carrier n p q U e.1.val∩carrier n p q U e.2.val)

theorem shared_iff {r n p q U V} (x : GridPoint) :
    x∈@sharedSites r n p q U V ↔ ∃i j : Slots p q U V,i≠j ∧ x∈carrier n p q U i.val ∧ x∈carrier n p q U j.val := by
  constructor
  · intro hx;obtain ⟨⟨i,j⟩,_,hi⟩:=Finset.mem_biUnion.mp hx
    by_cases eq:i=j
    · simp [eq] at hi
    · exact ⟨i,j,eq,by simpa [eq] using hi⟩
  · rintro ⟨i,j,ne,hi,hj⟩
    exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,by simpa [ne] using And.intro hi hj⟩

theorem shared_count {r} (n : ℕ) (p q : Site) (U V : Finset (Index r)) :
    (sharedSites n p q U V).card ≤ (Fintype.card (Slots p q U V))^2 := by
  let F : Table n p q U V := fun _=>(none,none)
  apply (Finset.card_biUnion_le (s:=Finset.univ) (t:=fun e : Slots p q U V×Slots p q U V=>
    if e.1=e.2 then ∅ else carrier n p q U e.1.val∩carrier n p q U e.2.val)).trans
  calc
    _ ≤ ∑_ : Slots p q U V×Slots p q U V,1 := by
      apply Finset.sum_le_sum;intro e _
      split_ifs with eq
      · simp
      · rcases distinct_supports F e.1 e.2 eq with tr|dis
        · exact cross_count (demands n p q U V F) e.1 e.2 tr
        · rw [Finset.disjoint_iff_inter_eq_empty.mp dis];simp
    _ = _ := by simp [Fintype.card_prod,sq]

theorem distinct_carriers {r n p q U V} (F : @Table r n p q U V) (i j : Slots p q U V) (ne : i≠j) :
    let D:=demands n p q U V F
    transverse D i j ∨ ¬parallel (D i).d (D i).p (D j).p := by
  intro D
  by_cases same:i.val.1=j.val.1
  · right;intro along
    have al : aligned (direction r i.val.1) (pivot p q U i.val) (pivot p q U j.val)=true:=decide_eq_true along
    have eq : key (pivot p q U i.val) i.val.1=key (pivot p q U j.val) i.val.1:=Prod.ext rfl ((intercept_iff ..).mpr al)
    rw [canonical_key p q U V i.val i.prop,same,canonical_key p q U V j.val j.prop] at eq
    exact ne (Subtype.ext eq)
  · left;exact sub_ne_zero.mpr (different _ _ _ same)

/-- For the canonical actual table only positive crossings and positive
obstructions have to be checked. Parallel distinct carriers are handled
also when their intersections with the square are empty. -/
theorem clean_merged {r n p q U V} (F : @Table r n p q U V)
    (cross : Disjoint (desired (demands n p q U V F)) ((sharedSites n p q U V).image loc))
    (base : ¬FrozenLine.obstruction (demands n p q U V F) (prescribedEntry (demands n p q U V F))) :
    CleanDemands (demands n p q U V F) := by
  refine ⟨distinct_carriers F,?_,base⟩
  intro i j ne x hx hy mem
  exact Finset.disjoint_left.mp cross mem (Finset.mem_image_of_mem _ ((shared_iff _).mpr ⟨i,j,ne,hx,hy⟩))

/-- On a regular reflected-root pair both external marked points avoid
all crossings of different supporting lines in the *entire* selected table. -/
theorem anchors_avoid_shared {r n} (i : Index r) (z : ℤ) (e f : Chord)
    (eh : e∈reflectedPairs (grid n) (heavyB r) (PaperPattern.Rejection.Pools.axis (point (direction r i)) z))
    (fh : f∈reflectedPairs (grid n) (heavyB r) (PaperPattern.Rejection.Pools.axis (point (direction r i)) z))
    (regular : ¬Exceptional (inventory r).toFinset e f) (U V : Finset (Index r)) :
    Disjoint ({e.2,f.2}:Finset Site) ((sharedSites n e.1 f.1 U V).image loc) := by
  obtain ⟨neE,alongE⟩:=reflecting_alignment i z e eh
  obtain ⟨neF,alongF⟩:=reflecting_alignment i z f fh
  obtain ⟨old,new,crossEF,crossFE⟩:=forced_partners regular neE neF i alongE alongF
  have get {s : Site} (k : Slots e.1 f.1 U V) (h : point s∈carrier n e.1 f.1 U k.val) :
      aligned (direction r k.val.1) (pivot e.1 f.1 U k.val) s=true:=(List.mem_filter.mp (List.mem_toFinset.mp h)).2
  have unique (s : Site) (who : s=e.2 ∨ s=f.2) (k : Slots e.1 f.1 U V) (h : point s∈carrier n e.1 f.1 U k.val) :
      k.val=key s i:=by
    have along:=get k h
    have own : k.val.1=i:=by
      by_cases l:k.val∈face e.1 U
      · rw [pivot,if_pos l] at along
        rcases who with rfl|rfl
        · exact (old _).mp along
        · exact (crossEF _ along).elim
      · rw [pivot,if_neg l] at along
        rcases who with rfl|rfl
        · exact (crossFE _ along).elim
        · exact (new _).mp along
    have a:=key_at_point k (point s) h
    change key s k.val.1=k.val at a
    rw [←own];exact a.symm
  apply Finset.disjoint_left.mpr
  intro s hs hx
  have tag : s=e.2 ∨ s=f.2:=by simpa using hs
  obtain ⟨x,sx,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨k,j,ne,ak,aj⟩:=(shared_iff _).mp sx
  exact ne (Subtype.ext ((unique _ tag k ak).trans (unique _ tag j aj).symm))

end
end NoFourCircle.ThirdLayer.MergedRootLines
