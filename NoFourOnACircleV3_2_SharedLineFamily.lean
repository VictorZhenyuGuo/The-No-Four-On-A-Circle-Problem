import NoFourOnACircleV3_2_MergedRootLines

namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots FrozenLine PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem key_inj {r} (p : Site) : Function.Injective (key (r:=r) p) :=
  fun _ _ h=>congrArg Prod.fst h

/-- The generic product on merged line records visits the first root's
directions and precisely those second-root directions whose lines did
not appear at the first. -/
theorem merged_product {α : Type*} [CommMonoid α] {r} (p q : Site) (U V : Finset (Index r)) (w : Key r→α) :
    (∏k∈merged p q U V,w k)=(∏i∈U,w (key p i))*(∏j∈V.filter (fun j=>key q j∉face p U),w (key q j)) := by
  let fresh:=V.filter (fun i=>key q i∉face p U)
  have dis : Disjoint (face p U) (face q fresh):=Finset.disjoint_left.mpr (by
    intro k h hq
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hi).2 h)
  have same : merged p q U V=face p U∪face q fresh := by
    ext k
    simp only [merged,Finset.mem_union]
    constructor
    · rintro (hp|hq)
      · exact Or.inl hp
      · by_cases old : k∈face p U
        · exact Or.inl old
        · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
          exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,old⟩,rfl⟩)
    · rintro (hp|hq)
      · exact Or.inl hp
      · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
        exact Or.inr (Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hi).1,rfl⟩)
  rw [same,Finset.prod_union dis]
  exact congrArg₂ (·*·) (Finset.prod_image (fun _ _ _ _ h=>key_inj p h)) (Finset.prod_image (fun _ _ _ _ h=>key_inj q h))

theorem axis_product {α : Type*} [CommMonoid α] {r} {a b : Chord}
    (good : ¬Exceptional (inventory r).toFinset a b) (U V : Finset (Index r)) (w : Key r→α) :
    (∏k∈merged a.1 b.1 U V,w k)=(∏i∈U,w (key a.1 i))*(∏j∈V,w (key b.1 j)) := by
  rw [merged_product]
  have absent (i) (hi : i∈V) : key b.1 i∉face a.1 U :=by
    intro h;exact Finset.disjoint_left.mp (axis_disjoint good U V) h (Finset.mem_image_of_mem (key b.1) hi)
  rw [Finset.filter_eq_self.mpr absent]

/-- A frozen line record is paid once even when both roots use it;
the second-root factor omits exactly its duplicate copy. -/
theorem line_product {α : Type*} [CommMonoid α] {r} (p q : Site) (pq : p≠q) (b : Index r)
    (on : aligned (direction r b) p q=true) (U V : Finset (Index r)) (old : b∈U) (w : Key r→α) :
    (∏k∈merged p q U V,w k)=(∏i∈U,w (key p i))*(∏j∈V.erase b,w (key q j)) := by
  have occupied (i : Index r) : key q i∈face p U ↔ i=b := by
    constructor
    · intro h
      have eq:=(member p U _).mp h
      exact along_unique pq ((intercept_iff ..).mp (congrArg Prod.snd eq.2)) on
    · intro e;subst i
      have eq : key p b=key q b:=Prod.ext rfl ((intercept_iff ..).mpr on)
      exact eq ▸Finset.mem_image_of_mem (key p) old
  have fresh : V.filter (fun j=>key q j∉face p U)=V.erase b := by ext j;simp [occupied,and_comm]
  rw [merged_product,fresh]

/-- The compulsory old marks on the common line lie on no other
queried line of either retained root. The two collections of physical
bisectors to those marks are disjoint by the exact root omission. -/
theorem frozen_line_roots {r} (p q : Site) (M : Finset Site) (b : Index r) (pq : aligned (direction r b) p q=true)
    (marks : ∀u∈M,aligned (direction r b) p u=true) (good : ¬TwoLineRoots.bad M p q) :
    p≠q ∧ p∉M ∧ q∉M ∧
    (∀u∈M,∀i,aligned (direction r i) p u=true ↔ i=b) ∧
    (∀u∈M,∀i,aligned (direction r i) q u=true ↔ i=b) ∧
    Disjoint (M.image (ProbeGraph.axisOf p)) (M.image (ProbeGraph.axisOf q)) := by
  have pM : p∉M:=fun h=>good (Or.inr (Or.inl h))
  have qM : q∉M:=fun h=>good (Or.inr (Or.inr (Or.inl h)))
  refine ⟨fun h=>good (Or.inl h),pM,qM,?_,?_,?_⟩
  · intro u hu i
    exact ⟨fun h=>along_unique (fun (eq : p=u)=>pM (eq.symm ▸hu)) h (marks u hu),fun eq=>eq ▸marks u hu⟩
  · intro u hu i
    have qu:= (intercept_iff ..).mp (((intercept_iff ..).mpr pq).symm.trans ((intercept_iff ..).mpr (marks u hu)))
    exact ⟨fun h=>along_unique (fun (eq : q=u)=>qM (eq.symm ▸hu)) h qu,fun eq=>eq ▸qu⟩
  · apply Finset.disjoint_left.mpr
    intro A hp hq
    obtain ⟨u,hu,eu⟩:=Finset.mem_image.mp hp
    obtain ⟨v,hv,ev⟩:=Finset.mem_image.mp hq
    exact good (Or.inr (Or.inr (Or.inr ⟨u,hu,v,hv,eu.trans ev.symm⟩)))

end
end NoFourCircle.ThirdLayer.MergedRootLines
