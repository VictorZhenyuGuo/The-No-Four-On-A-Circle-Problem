import NoFourOnACircleV3_2_RegularDensity
import NoFourOnACircleV3_2_FirstSource

namespace NoFourCircle.RegularDensity
open JointPattern.Grid RootTestGeometry AxisAssignments.AllLine PaperPattern FirstSource
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def singleFactor (n : ℕ) (H : ℚ) (u : GridPoint) (l : Line) :=
  if u∈l.carrier n then gridKernel n H l.root (dir l.direction) u else 1

def pairKernel (n : ℕ) (H : ℚ) (u q : GridPoint) :=
  ((rootLines q).map (singleFactor n H u)).prod

private theorem select_single (x : GridPoint) : select {x}=some x := by
  have yes : ({x}:Finset GridPoint).Nonempty:=⟨x,Finset.mem_singleton_self x⟩
  rw [select,dif_pos yes]
  exact congrArg some (Finset.mem_singleton.mp yes.choose_spec)

private theorem slot_product (n : ℕ) (H : ℚ) (l : Line) (I : Finset GridPoint)
    (onlyOne : (l.carrier n∩I).card≤1) :
    factor n H l (l.carrier n∩I)=∏u∈I,singleFactor n H u l := by
  by_cases occ : (l.carrier n∩I).Nonempty
  · obtain ⟨x,hx⟩:=occ
    have s : l.carrier n∩I={x} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun y hy=>Finset.card_le_one_iff.mp onlyOne hy hx⟩
    rw [s,factor,select_single]
    rw [Finset.prod_eq_single_of_mem x (Finset.mem_inter.mp hx).2]
    · simp [singleFactor,(Finset.mem_inter.mp hx).1]
    · intro y hy dif
      have off : y∉l.carrier n := fun h=>dif (Finset.card_le_one_iff.mp onlyOne (Finset.mem_inter.mpr ⟨h,hy⟩) hx)
      simp [singleFactor,off]
  · rw [factor,select,dif_neg occ]
    symm
    apply Finset.prod_eq_one
    intro u hu
    have off : u∉l.carrier n := fun h=>occ ⟨u,Finset.mem_inter.mpr ⟨h,hu⟩⟩
    simp [singleFactor,off]

theorem single_column_grid (n : ℕ) (H : ℚ) (ds : Finset GridPoint) (I : List GridPoint) (q : GridPoint)
    (sp : ∀e,dir e∈ds) (legal : compatible n ds I.toFinset) :
    kernels n H I [q]=∏u∈I.toFinset,pairKernel n H u q := by
  rw [product_over_lines]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have commute (ls : List Line) : frameKernel n H I.toFinset ls =
      ∏u∈I.toFinset,(ls.map (singleFactor n H u)).prod := by
    induction ls with
    | nil => simp [frameKernel]
    | cons l ls ih =>
      change factor n H l (l.carrier n∩I.toFinset)*frameKernel n H I.toFinset ls=_
      rw [slot_product n H l _ (matched_carrier l (sp l.direction) legal),ih]
      simp only [List.map_cons,List.prod_cons,Finset.prod_mul_distrib]
  exact commute _

/-- Column of one second-layer site and an arbitrary number of legal
old sites, indexed by the integer-pair representation of Section 5. -/
theorem singleton_column (n : ℕ) (H : ℚ) (ds : Finset GridPoint) (I : Finset (ℤ×ℤ)) (q : ℤ×ℤ)
    (sp : ∀e,dir e∈ds) (legal : compatible n ds (I.image point)) :
    kernels n H (I.toList.map point) [point q]=∏u∈I,pairKernel n H (point u) (point q) := by
  have img : (I.toList.map point).toFinset=I.image point := by ext x;simp
  rw [single_column_grid n H ds _ _ sp (img ▸ legal),img]
  exact Finset.prod_image (fun _ _ _ _ eq=>point_inj eq)

theorem all_columns (n : ℕ) (H : ℚ) (ds : Finset GridPoint) (I Q : List GridPoint)
    (sp : ∀e,dir e∈ds) (legal : compatible n ds I.toFinset) :
    kernels n H I Q=(Q.map (fun q=>∏u∈I.toFinset,pairKernel n H u q)).prod := by
  induction Q with
  | nil => rfl
  | cons q Q ih =>
    have factor : kernels n H I (q::Q)=kernels n H I [q]*kernels n H I Q := by simp [product_over_lines,frameKernel]
    rw [factor,ih,single_column_grid n H ds _ _ sp legal];rfl

theorem ordinary_pair (n : ℕ) (H : ℚ) (u q : GridPoint) (off : ∀e : Dir,¬parallel (dir e) q u) :
    pairKernel n H u q=1 := by
  unfold pairKernel
  apply List.prod_eq_one
  intro t ht
  obtain ⟨l,hl,rfl⟩:=List.mem_map.mp ht
  obtain ⟨e,_,rfl⟩:=List.mem_map.mp hl
  have miss : u∉(Line.mk q e).carrier n := fun h=>off e (mem_carrier.mp h).2
  exact if_neg miss

theorem special_pair (n : ℕ) (H : ℚ) (u q : GridPoint) (on : u∈board n) (ne : u≠q)
    (e : Dir) (along : parallel (dir e) q u) :
    pairKernel n H u q=gridKernel n H q (dir e) u := by
  have entry (s : Dir) : singleFactor n H u ⟨q,s⟩=if s=e then gridKernel n H q (dir e) u else 1 := by
    by_cases eq : s=e
    · subst s
      have hit : u∈(Line.mk q e).carrier n:=mem_carrier.mpr ⟨on,along⟩
      simp only [singleFactor,if_pos hit,if_true]
    · have off : u∉(Line.mk q s).carrier n := by
        intro h
        apply ne
        apply line_intersection_unique (d:=dir s) (e:=dir e) (p:=q) (q:=q) _ (mem_carrier.mp h).2
          (by simp [parallel]) along (by simp [parallel])
        cases s <;> cases e <;> simp_all [dir]
      simp only [singleFactor,if_neg off,if_neg eq]
  unfold pairKernel rootLines
  cases e <;> simp [entry]
theorem pair_bounds (n : ℕ) (H : ℚ) (hp : 2<H) (u q : GridPoint) :
    0≤pairKernel n H u q ∧ pairKernel n H u q≤H^4 := by
  have each (l : Line) : 0≤singleFactor n H u l ∧ singleFactor n H u l≤H := by
    rw [singleFactor];split
    · exact grid_kernel_bounds n hp _ _ _
    · exact ⟨zero_le_one,by linarith⟩
  have all (ls : List Line) : 0≤(ls.map (singleFactor n H u)).prod ∧ (ls.map (singleFactor n H u)).prod≤H^ls.length := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
      constructor
      · exact mul_nonneg (each _).1 ih.1
      · exact (mul_le_mul (each _).2 ih.2 ih.1 (by linarith)).trans_eq (mul_comm ..)
  exact all _
end
end NoFourCircle.RegularDensity
