import NoFourOnACircleV3_2_GeometryCases

namespace NoFourCircle.FrozenLine.Local
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer ThirdLayer.LineExceptions
open ThirdLayer SecondGeometry JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

def certified {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz) (u : ∀k,Entry (r k)) :=
  ∃g∈cases r nz,∃w∈g.witnesses,w⊆needed r u

private theorem member_on {n} {r : Demand n} {u : Entry r} {x} (h : x∈members u) : x∈line n r.d r.p:=by
  have on {v : Option (line n r.d r.p)} (h : x∈points v) : x∈line n r.d r.p:=by
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp h;exact q.property
  exact (List.mem_append.mp h).elim on on

private theorem mark_covered {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (u : ∀k,Entry (r k)) {i x} (h : x∈members (u i)) :
    loc x∈needed r u:=(needed_iff r u _).mpr ⟨i,x,h,rfl⟩

private theorem real_site {n} {r : Demand n} {x} (on : x∈line n r.d r.p) (nz) : loc x∈sites n (carrier r nz):=by
  obtain ⟨board,par⟩:=List.mem_filter.mp (List.mem_toFinset.mp on)
  obtain ⟨j,eq⟩:=(board_label n x).mp board
  apply Finset.mem_filter.mpr
  refine ⟨?_,par⟩
  subst x
  let v:=finProdFinEquiv.symm j
  exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨v.1.val,Finset.mem_range.mpr v.1.isLt,rfl⟩,
    Finset.mem_image.mpr ⟨v.2.val,Finset.mem_range.mpr v.2.isLt,rfl⟩⟩

private theorem shares {ι : Type*} [Fintype ι] {n} {r : ι→Demand n} {nz} (clean : Clean r nz)
    (u : ∀k,Entry (r k)) {i j x} (ij : i≠j) (ix : x∈members (u i)) (jx : x∈members (u j)) : certified r nz u:=by
  have oi:=member_on ix;have oj:=member_on jx
  have tr:=(clean.different i j ij).resolve_right (fun d=>Finset.disjoint_left.mp d oi oj)
  exact ⟨crossing r i j,cross_case ..,{loc x},cross_in r i j tr x oi oj (clean.freeCross i j ij x oi oj),
    Finset.singleton_subset_iff.mpr (mark_covered r u ix)⟩

private theorem hitsHeavy {ι : Type*} [Fintype ι] {n} {r : ι→Demand n} {nz} (clean : Clean r nz)
    (u : ∀k,Entry (r k)) {i j x y} (ij : i≠j) (ix : x∈members (u i)) (jy : y∈members (u j))
    (heavy' : heavy n (directions (R n)) x y) : certified r nz u:=by
  by_cases xy : x=y
  · subst y;exact shares clean u ij ix jy
  have oi:=member_on ix;have oj:=member_on jy
  have mx:=mark_covered r u ix;have my:=mark_covered r u jy
  obtain ⟨_,d,hd,al⟩:=heavy'
  have align : aligned (loc d) (loc x) (loc y)=true:=decide_eq_true al
  have rev : aligned (loc d) (loc y) (loc x)=true:=by apply decide_eq_true;unfold parallel at al;change _=_;dsimp only [loc];linarith only [al]
  by_cases xf : loc x∈desired r
  · by_cases yf : loc y∈desired r
    · exact (clean.fixedHeavy i j ij x oi y oj xf yf ⟨(List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp oi)).1),d,hd,al⟩).elim
    · exact ⟨pinned r nz j (loc x) (loc d),pin_case _ _ _ xf hd,{loc y},
        pin_in r nz j (loc x) (loc d) (loc y) (clean.oneHeavy j i ij.symm x oi xf d hd) (real_site oj _) align yf,Finset.singleton_subset_iff.mpr my⟩
  by_cases yf : loc y∈desired r
  · exact ⟨pinned r nz i (loc y) (loc d),pin_case _ _ _ yf hd,{loc x},
      pin_in r nz i (loc y) (loc d) (loc x) (clean.oneHeavy i j ij y oj yf d hd) (real_site oi _) rev xf,Finset.singleton_subset_iff.mpr mx⟩
  have neq : loc x≠loc y:=fun h=>xy (congrArg point h)
  exact ⟨joined r nz i j (loc d),join_case _ _ _ _ hd,{loc x,loc y},
    joined_in r nz i j _ _ _ (clean.freeHeavy i j ij d hd) (real_site oi _) (real_site oj _) neq align xf yf,
    Finset.insert_subset mx (Finset.singleton_subset_iff.mpr my)⟩

def diagonal {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (u : ∀k,Entry (r k)) := ∃i,u∈meet r i i false true

private theorem bad_diagonal {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (u : ∀k,Entry (r k))
    (i : ι) (x : GridPoint) (hx : x∈points (u i).1) (hy : x∈points (u i).2) : ¬regular r u := by
  intro reg
  have lies : block (u i)∈patternBlocks r u:=List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩
  exact Finset.disjoint_left.mp reg.2.2.1.1 (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,lies,hx⟩))
    (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,lies,hy⟩))

private theorem diag {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (u : ∀k,Entry (r k)) (pos : coefficient r u≠0)
    (irr : ¬regular r u) (i : ι) (x : GridPoint) (hx : x∈points (u i).1) (hy : x∈points (u i).2) : diagonal r u :=
  ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos,irr,x,hx,hy⟩⟩

private theorem distinctChord {ι : Type*} [Fintype ι] {n} {r : ι→Demand n} {nz} (clean : Clean r nz)
    (u : ∀k,Entry (r k)) {i j : ι} (ij : i≠j) (x : Corner→GridPoint) (inj : Function.Injective x)
    (axis : axisRelation x) (marks : ∀k : Corner,x k∈markedSites k.2 (u (if k.1 then j else i))) : certified r nz u:=by
  let T:=desired r
  let holes:=(Finset.univ : Finset Corner).filter (fun k=>loc (x k)∉T)
  let fixed (k : Corner):=if k∈holes then origin else x k
  have member (k : Corner) : x k∈members (u (if k.1 then j else i)):=by
    have h:=marks k
    cases flag : k.2 with
    | false=>rw [flag] at h;exact List.mem_append_left _ h
    | true=>rw [flag] at h;exact List.mem_append_right _ h
  have supports k : x k∈cornerLine r i j k:=member_on (member k)
  have keyF (k : Corner) : k∈holes ↔ loc (x k)∉T:=by simp [holes]
  have non : holes.Nonempty:=by
    by_contra no
    apply clean.fixedAxes i j ij x supports _ inj axis
    intro k;by_contra h;exact no ⟨k,(keyF k).mpr h⟩
  have fx : fixed∈profiles T:=by
    apply Fintype.mem_piFinset.mpr;intro k
    by_cases h : k∈holes
    · simp [fixed,h]
    · have t : loc (x k)∈T:=by by_contra g;exact h ((keyF k).mpr g)
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨loc (x k),t,by simp [fixed,h];rfl⟩)
  have eligible : x∈profileChoices r i j holes fixed:=by
    apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr (fun k=>?_),axis,inj,?_⟩
    · by_cases h : k∈holes
      · simpa only [cornerPool,if_pos h] using supports k
      · simp [cornerPool,fixed,h]
    · apply Finset.disjoint_left.mpr
      intro v fixed' free;obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp free;exact ((keyF k).mp hk) fixed'
  refine ⟨equalAxes r nz i j holes fixed,axes_case _ _ _ _ _ fx,_,equal_in r nz i j holes fixed x non eligible,?_⟩
  intro s hs;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hs;exact mark_covered r u (member k)

private theorem chords {ι : Type*} [Fintype ι] {n} {r : ι→Demand n} {nz} (clean : Clean r nz)
    (u : ∀k,Entry (r k)) (pos : coefficient r u≠0)
    {i j} (ij : i≠j) {b a d c} (b1 : b∈points (u i).2) (a0 : a∈points (u i).1)
    (d1 : d∈points (u j).2) (c0 : c∈points (u j).1)
    (axis : ProbeGraph.axisOf (loc b) (loc a)=ProbeGraph.axisOf (loc d) (loc c)) :
    diagonal r u ∨ certified r nz u:=by
  by_cases ab : a=b
  · subst b;exact Or.inl (diag r u pos (bad_diagonal r u i a a0 b1) i a a0 b1)
  by_cases cd : c=d
  · subst d;exact Or.inl (diag r u pos (bad_diagonal r u j c c0 d1) j c c0 d1)
  let x (k : Corner):=if k.1 then (if k.2 then d else c) else (if k.2 then b else a)
  have marks (k : Corner) : x k∈markedSites k.2 (u (if k.1 then j else i)):=by
    rcases k with ⟨f,g⟩;cases f <;> cases g <;> assumption
  have inc (k : Corner) : x k∈members (u (if k.1 then j else i)):=by
    have h:=marks k;cases f : k.2 with
    | false=>rw [f] at h;exact List.mem_append_left _ h
    | true=>rw [f] at h;exact List.mem_append_right _ h
  by_cases cross : ∃g h,x (false,g)=x (true,h)
  · obtain ⟨g,h,e⟩:=cross;exact Or.inr (shares clean u ij (inc (false,g)) (e ▸inc (true,h)))
  have inj : Function.Injective x:=by
    rintro ⟨f,g⟩ ⟨k,h⟩ eql
    cases f <;> cases k
    · cases g <;> cases h <;> simp_all [x]
    · exact (cross ⟨g,h,eql⟩).elim
    · exact (cross ⟨h,g,eql.symm⟩).elim
    · cases g <;> cases h <;> simp_all [x]
  have ax : axisRelation x:=(ProbeGraph.axis_symmetric ..).trans (axis.trans (ProbeGraph.axis_symmetric ..))
  exact Or.inr (distinctChord clean u ij x inj ax marks)

/-- This also covers actual outer positive marks producing an unintended
incidence which need not violate the weaker regularity criterion. -/
theorem classified_from_obstruction {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz) (clean : Clean r nz)
    (u : ∀k,Entry (r k)) (pos : coefficient r u≠0) (bad : obstruction r u) :
    (∃i,u∈meet r i i false true) ∨ ∃g∈cases r nz,∃w∈g.witnesses,w⊆needed r u:=by
  rcases bad with ⟨i,x,h,g⟩|⟨i,j,ij,x,ix,y,jy,al⟩|⟨i,j,ij,b,b1,a,a0,d,d1,c,c0,ax⟩
  · exact Or.inl (diag r u pos (bad_diagonal r u i x h g) i x h g)
  · exact Or.inr (hitsHeavy clean u ij ix jy al)
  · exact chords clean u pos ij b1 a0 d1 c0 ax

/-- Complete witness classification, for every signed expansion term under
the deterministic clean geometry conditions, with the same witnesses on the
physical and the independent sides. -/
theorem classified {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz) (clean : Clean r nz) (rp : 1≤R n)
    (u : ∀k,Entry (r k)) (pos : coefficient r u≠0) (irr : ¬regular r u) :
    (∃i,u∈meet r i i false true) ∨ ∃g∈cases r nz,∃w∈g.witnesses,w⊆needed r u := classified_from_obstruction r nz clean u pos (irregular_witness r u rp irr)

end
end NoFourCircle.FrozenLine.Local
