import NoFourOnACircleV3_3_HostRecordComparison

/-! # Every irregular signed line summand has a witness on at most four slots -/
namespace NoFourCircle.HostFrozenLine
open RootTestGeometry RootTestVariance FirstSource TwoColourPopulation PaperScale HostRegularDensity SecondGeometry
open JointPattern.Grid JointPattern.Codegree PaperPattern PaperPattern.Rejection
noncomputable section
attribute [local instance] Classical.propDecidable

def members {n host} {r : Demand n host} (a : Entry r) := points a.1++points a.2

def obstruction {ι : Type*} {n host} (r : ι→Demand n host) (a : ∀i,Entry (r i)) :=
  (∃i x,x∈points (a i).1 ∧ x∈points (a i).2) ∨
  (∃i j,i≠j ∧ ∃x∈members (a i),∃y∈members (a j),heavy n (directions (R n)) x y) ∨
  (∃i j,i≠j ∧ ∃x∈points (a i).2,∃y∈points (a i).1,∃v∈points (a j).2,∃w∈points (a j).1,
    ProbeGraph.axisOf (site x) (site y)=ProbeGraph.axisOf (site v) (site w))

private theorem inside {n host d p} (a : Option (line n host d p)) {q} (h : q∈points a) : q∈board n := by
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp h
  exact List.mem_toFinset.mpr ((HostKernel.mem_line n host d p x.val).mp (List.mem_toFinset.mp x.property)).1

private theorem sameSlot {n host d p} (a : Option (line n host d p)) {x y} (hx : x∈points a) (hy : y∈points a) : x=y := by
  cases a with
  | none => simp [points] at hx
  | some i => simp [points] at hx hy;exact hx.trans hy.symm

/-- The witness list covers all sources of non-regularity. A two-mark
chord remaining after removing cross-line incidences must be internal to
its own chosen line, so the only remaining test involves two such chords. -/
theorem irregular_witness {ι : Type*} [Fintype ι] {n host} (r : ι→Demand n host) (a : ∀i,Entry (r i))
    (rp : 1≤R n) (bad : ¬ regular r a) : obstruction r a := by
  by_contra safe
  have one i x (h : x∈points (a i).1) : x∉points (a i).2:=fun g=>safe (Or.inl ⟨i,x,h,g⟩)
  have apart i j (ne : i≠j) x (hx : x∈members (a i)) y (hy : y∈members (a j)) : ¬heavy n (directions (R n)) x y:=
    fun e=>safe (Or.inr (Or.inl ⟨i,j,ne,x,hx,y,hy,e⟩))
  have disjoint i j (ne : i≠j) {x} (hx : x∈members (a i)) (hy : x∈members (a j)) : False := by
    have bx : x∈board n :=(List.mem_append.mp hx).elim (inside _) (inside _)
    exact apart i j ne x hx x hy ⟨bx,dir .row,List.mem_toFinset.mpr (dirs_special rp .row),by simp [parallel]⟩
  let all:=(Finset.univ : Finset ι).toList
  let f:=fun i=>points (a i).1
  let g:=fun i=>points (a i).2
  have fromFirst i x (h : x∈f i) : x∈members (a i):=List.mem_append_left _ h
  have fromSecond i x (h : x∈g i) : x∈members (a i):=List.mem_append_right _ h
  have F : totalFirst (patternBlocks r a)=all.flatMap f:=by simp [totalFirst,patternBlocks,all,f,block,List.flatMap_map]
  have G : totalSecond (patternBlocks r a)=all.flatMap g:=by simp [totalSecond,patternBlocks,all,g,block,List.flatMap_map]
  have matching (b : ι→List GridPoint) (sub : ∀i x,x∈b i→x∈members (a i)) (small : ∀i x y,x∈b i→y∈b i→x=y)
      (nd : ∀i,(b i).Nodup) : (all.flatMap b).Nodup ∧ compatible n (directions (R n)) (all.flatMap b).toFinset := by
    constructor
    · apply List.nodup_flatMap.mpr
      refine ⟨fun i _=>nd i,(Finset.nodup_toList Finset.univ).pairwise_of_forall_ne ?_⟩
      intro i _ j _ ne x hx hy;exact disjoint i j ne (sub _ _ hx) (sub _ _ hy)
    constructor
    · intro x hx;obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hx)
      exact (List.mem_append.mp (sub _ _ hi)).elim (inside _) (inside _)
    · intro x hx y hy neq
      obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hx)
      obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hy)
      exact apart i j (fun h=>neq (small i x y hi (h ▸hj))) _ (sub _ _ hi) _ (sub _ _ hj)
  have first:=matching f fromFirst (fun i _ _=>sameSlot (a i).1) (fun i=>by cases h : (a i).1 <;> simp [f,points,h])
  have second:=matching g fromSecond (fun i _ _=>sameSlot (a i).2) (fun i=>by cases h : (a i).2 <;> simp [g,points,h])
  apply bad;change _ ∧ _ ∧ PaperCompatible .. ∧ _
  rw [F,G]
  refine ⟨first.1,second.1,⟨?_,first.2,second.2,?_⟩,?_⟩
  · apply Finset.disjoint_left.mpr;intro x hx hy
    obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨j,_,hj⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hy)
    by_cases eq : i=j
    · exact one i x hi (eq ▸hj)
    · exact disjoint i j eq (fromFirst _ _ hi) (fromSecond _ _ hj)
  · intro x hx y hy v hv w hw hit1 hit2 equal
    obtain ⟨i,_,xi⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨j,_,yj⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hy)
    obtain ⟨k,_,vk⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hv)
    obtain ⟨l,_,wl⟩:=List.mem_flatMap.mp (List.mem_toFinset.mp hw)
    obtain rfl : i=j:=by by_contra ne;exact apart i j ne _ (fromSecond _ _ xi) _ (fromFirst _ _ yj) hit1
    obtain rfl : k=l:=by by_contra ne;exact apart k l ne _ (fromSecond _ _ vk) _ (fromFirst _ _ wl) hit2
    obtain rfl : i=k:=by by_contra ne;exact safe (Or.inr (Or.inr ⟨i,k,ne,x,xi,y,yj,v,vk,w,wl,equal⟩))
    exact ⟨sameSlot _ xi vk,sameSlot _ yj wl⟩
  · rw [patternBlocks,List.pairwise_map];apply (Finset.nodup_toList Finset.univ).pairwise_of_forall_ne
    intro i _ j _ ne
    have avoid i j (ij : i≠j) : avoids n (points (a i).1) (points (a j).2) := by
      intro p hp x hx e h
      exact apart j i ij.symm _ (fromSecond _ _ hp) _ (fromFirst _ _ hx)
        ⟨inside _ hp,dir e,List.mem_toFinset.mpr (dirs_special rp e),(mem_carrier.mp h).2⟩
    exact ⟨avoid i j ne,avoid j i ne.symm⟩

end
end NoFourCircle.HostFrozenLine
