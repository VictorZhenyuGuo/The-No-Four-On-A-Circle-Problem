import NoFourOnACircleV3_2_CrossingRecords

/-! # Coincident marks when the intersection itself is already prescribed -/
namespace NoFourCircle.FrozenLine
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem member_tags {n} {s : Demand n} {u : Entry s} {tag x} (h : x∈markedSites tag u) : x∈members u := by
  cases tag with
  | false => exact List.mem_append_left _ h
  | true => exact List.mem_append_right _ h

private theorem line_tag {n} {s : Demand n} {u : Entry s} {tag x} (h : x∈markedSites tag u) : x∈line n s.d s.p := by
  have f (y : Option (line n s.d s.p)) (p : x∈points y) : x∈line n s.d s.p:=by obtain ⟨v,_,rfl⟩:=List.mem_map.mp p;exact v.property
  cases tag with
  | false => exact f _ h
  | true => exact f _ h

theorem intersection_identifies {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (i j : ι) (a b : Bool)
    (det : (r i).d.x*(r j).d.y-(r i).d.y*(r j).d.x≠0) (z : GridPoint)
    (zi : z∈line n (r i).d (r i).p) (zj : z∈line n (r j).d (r j).p)
    (u) (hu : u∈meet r i j a b) : z∈markedSites a (u i) ∧ z∈markedSites b (u j) := by
  obtain ⟨x,h,g⟩:=(Finset.mem_filter.mp hu).2.2.2
  have eq : x=z:=line_intersection_unique (d:=(r i).d) (e:=(r j).d) (p:=(r i).p) (q:=(r j).p) det
    (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (line_tag h))).2) (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp zi)).2)
    (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (line_tag g))).2) (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp zj)).2)
  simpa only [eq] using And.intro h g

/-- Old sites from opposite layers are disjoint. Thus a cross-label diagonal
vanishes on the actual side, including on every frozen intersection. -/
theorem mixed_entry_zero {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n) (i j : ι) (a b : Bool) (different : a≠b) (u : ∀k,Entry (r k)) (hu : u∈meet r i j a b) :
    coefficient r u*trueEntry E r u=0 := by
  obtain ⟨p,f,g⟩:=(Finset.mem_filter.mp hu).2.2.2
  have first (k) (hk : p∈points (u k).1) : p∈totalFirst (patternBlocks r u):=
    List.mem_flatMap.mpr ⟨block (u k),List.mem_map.mpr ⟨k,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,hk⟩
  have second (k) (hk : p∈points (u k).2) : p∈totalSecond (patternBlocks r u):=
    List.mem_flatMap.mpr ⟨block (u k),List.mem_map.mpr ⟨k,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,hk⟩
  have impossible : ¬PaperCompatible n (R n) (totalFirst (patternBlocks r u)).toFinset (totalSecond (patternBlocks r u)).toFinset := by
    intro ok;cases a <;> cases b
    · exact different rfl
    · exact Finset.disjoint_left.mp ok.1 (List.mem_toFinset.mpr (first i f)) (List.mem_toFinset.mpr (second j g))
    · exact Finset.disjoint_left.mp ok.1 (List.mem_toFinset.mpr (first j g)) (List.mem_toFinset.mpr (second i f))
    · exact different rfl
  rw [trueEntry,show E.prob _ _=0 from incompatible_zero E.window E.positive E.prior E.H E.σ E.width E.minDegree E.maxDegree E.support _ _ impossible,mul_zero]

theorem mixed_zero {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n) (i j : ι) (a b : Bool) (different : a≠b) :
    (∑u∈meet r i j a b,coefficient r u*trueEntry E r u)=0 := Finset.sum_eq_zero (mixed_entry_zero E r i j a b different)

/-- On any subcollection of crossing assignments from this residual, bounded
coefficients may be summed without a multiplicity loss from the other marks.
This allows each exceptional assignment to be charged to a chosen witness. -/
theorem weighted_at_point {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n)
    (hd : ∀i,(r i).d∈dirs (R n)) (i j : ι) (a b : Bool) (det : (r i).d.x*(r j).d.y-(r i).d.y*(r j).d.x≠0)
    (z : GridPoint) (zi : z∈line n (r i).d (r i).p) (zj : z∈line n (r j).d (r j).p) (a0 : 0≤E.α) (a1 : E.α≤1)
    (order : (desired r∪{loc z}).card≤(B n)^10001)
    (U : Finset (∀k,Entry (r k))) (sub : U⊆meet r i j a b) (G : (∀k,Entry (r k))→ℚ) (bound : ∀u∈U,|G u|≤1) :
    |∑u∈U,G u*trueEntry E r u|≤
      (4:ℚ)^Fintype.card ι*(4*(2*SecondGraph.W E.H/(n:ℚ))^(desired r∪{loc z}).card) := by
  let T:=desired r
  let M:=4*(2*SecondGraph.W E.H/(n:ℚ))^(T∪{loc z}).card
  have one (s : ι→Bool×Bool) : |∑u∈U.filter (fun u=>stamp r u=s),G u*trueEntry E r u|≤M := by
    let V:=U.filter (fun u=>stamp r u=s)
    have phys:=physical_record_witness E r hd V s (fun u hu=>(Finset.mem_filter.mp hu).2) T
      (fun u hu=>all_pinned r u (Finset.mem_filter.mp (sub (Finset.mem_filter.mp hu).1)).2.1) {{loc z}} (fun u hu=>by
        have h:=(intersection_identifies r i j a b det z zi zj u (sub (Finset.mem_filter.mp hu).1)).1
        exact ⟨{loc z},Finset.mem_singleton_self _,Finset.singleton_subset_iff.mpr ((needed_iff r u _).mpr ⟨i,z,member_tags h,rfl⟩)⟩)
      G 1 zero_le_one (fun u hu=>bound u (Finset.mem_filter.mp hu).1) a0 a1 (by intro w hw;have e:=Finset.mem_singleton.mp hw;exact e ▸order)
    simpa only [one_mul,Finset.sum_singleton] using phys
  have eq:=Finset.sum_fiberwise_of_maps_to (s:=U) (t:=Finset.univ) (g:=stamp r) (fun _ _=>Finset.mem_univ _) (fun u=>G u*trueEntry E r u)
  rw [←eq];apply (Finset.abs_sum_le_sum_abs ..).trans
  exact (Finset.sum_le_sum (fun s _=>one s)).trans_eq (by simp [M,T,Fintype.card_prod])

/-- A repeated same-label point is always paid once. If it belongs to T this
exponent is |T|, and otherwise it is |T|+1. -/
theorem actual_at_point {ι : Type*} [Fintype ι] {c n} (E : Construction c n) (r : ι→Demand n)
    (hd : ∀i,(r i).d∈dirs (R n)) (i j : ι) (a b : Bool) (det : (r i).d.x*(r j).d.y-(r i).d.y*(r j).d.x≠0)
    (z : GridPoint) (zi : z∈line n (r i).d (r i).p) (zj : z∈line n (r j).d (r j).p) (a0 : 0≤E.α) (a1 : E.α≤1)
    (order : (desired r∪{loc z}).card≤(B n)^10001) :
    |∑u∈meet r i j a b,coefficient r u*trueEntry E r u|≤
      (4:ℚ)^Fintype.card ι*(4*(2*SecondGraph.W E.H/(n:ℚ))^(desired r∪{loc z}).card) :=
  weighted_at_point E r hd i j a b det z zi zj a0 a1 order _ (Finset.Subset.refl _) (coefficient r) (fun u _=>coefficient_bound r u)

end
end NoFourCircle.FrozenLine
