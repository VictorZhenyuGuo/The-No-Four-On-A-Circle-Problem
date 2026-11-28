import NoFourOnACircleV3_2_AxisVacancy
import NoFourOnACircleV3_2_LocalProbeLoss
import NoFourOnACircleV3_2_FirstAverage

/-! # The rank factor of each regular reflected chord -/
namespace NoFourCircle.MomentVacancy
open FirstSource FirstDirections RootTestGeometry JointPattern.Grid AxisAssignments PaperPattern
open ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.LocalProbeLoss
noncomputable section
attribute [local instance] Classical.propDecidable

private def selected (n : ℕ) (H : ℚ) (l : Line) (S : Finset GridPoint) : ℚ :=
  if h : S.Nonempty then AllLine.gridKernel n H l.root (dir l.direction) h.choose else 1

private theorem as_product (n : ℕ) (H : ℚ) (I : Finset GridPoint) (ls : List Line) :
    pinnedKernel n H (splitLines n I ls).1=(ls.map (fun l=>selected n H l (l.carrier n∩I))).prod := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    by_cases p : (l.carrier n∩I).Nonempty
    · simp [splitLines,p] at ih ⊢
      simpa [pinnedKernel,selected,p] using congrArg (AllLine.gridKernel n H l.root (dir l.direction) p.choose*·) ih
    · simp [splitLines,p,selected] at ih ⊢
      exact ih

private theorem cross_lines (p : GridPoint) {l : Line} (hl : l∈rootLines p) : l.root=p := by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hl
  rfl

/-- A new regular chord creates just its own singleton kernel.  The
number of old roots and previously resolved chords is arbitrary. -/
theorem kernels_add (n : ℕ) (H : ℚ) (I Q : List GridPoint) (u v : GridPoint)
    (older : ∀x∈I,∀d : JointPattern.Grid.Dir,¬parallel (dir d) v x)
    (newer : ∀y∈Q,∀d : JointPattern.Grid.Dir,¬parallel (dir d) y u) :
    kernels n H (u::I) (v::Q)=kernels n H [u] [v]*kernels n H I Q := by
  have solo (l : Line) (hl : l∈rootLines v) : l.carrier n∩(u::I).toFinset=l.carrier n∩[u].toFinset := by
    ext x
    simp only [Finset.mem_inter,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨cap,e|old⟩
      · exact ⟨cap,e⟩
      · exact (older _ old l.direction (cross_lines v hl ▸ (mem_carrier.mp cap).2)).elim
    · rintro ⟨cap,e⟩;exact ⟨cap,Or.inl e⟩
  have prev (l : Line) (hl : l∈Q.flatMap rootLines) : l.carrier n∩(u::I).toFinset=l.carrier n∩I.toFinset := by
    obtain ⟨q,hq,hline⟩:=List.mem_flatMap.mp hl
    ext x
    simp only [Finset.mem_inter,List.mem_toFinset,List.mem_cons]
    constructor
    · rintro ⟨cap,rfl|old⟩
      · exact (newer _ hq l.direction (cross_lines q hline ▸(mem_carrier.mp cap).2)).elim
      · exact ⟨cap,old⟩
    · rintro ⟨cap,e⟩;exact ⟨cap,Or.inr e⟩
  unfold kernels
  simp only [as_product,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.prod_append]
  congr 1
  · exact congrArg List.prod (List.map_congr_left (fun l hl=>congrArg _ (solo l hl)))
  · exact congrArg List.prod (List.map_congr_left (fun l hl=>congrArg _ (prev l hl)))

/-- The regularity test protects both endpoints against coincidences and
all parallelisms to old sites, including a root on a short diagonal. -/
theorem detached (r : ℕ) (T : Finset ThirdLayer.Site) (e : Chord)
    (clean : ¬nearPins (inventory r).toFinset T e) (b : Bool) (t : ThirdLayer.Site) (ht : t∈T) :
    t≠endpoint b e ∧ ∀d∈dirs r,¬parallel d (point t) (point (endpoint b e)) := by
  constructor
  · intro same
    exact clean ⟨t,ht,false,b,Or.inl same⟩
  · rintro d hd pn
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hd
    exact clean ⟨t,ht,false,b,Or.inr ⟨k,List.mem_toFinset.mpr hk,decide_eq_true pn⟩⟩

theorem no_align_both {d x y : GridPoint} (bad : ¬parallel d x y) : ¬parallel d y x := by
  intro h
  apply bad
  unfold parallel at *
  linarith only [h]

theorem actual_kernel_step {r n : ℕ} (rp : 1≤r) (i : SecondGraph.Dir r) (c : ℤ) (H : ℚ)
    (I Q : List ThirdLayer.Site) (g : Chord) (hg : (point g.1,point g.2)∈pairs n (point (FirstDirections.direction r i)) c)
    (clean : ¬nearPins (inventory r).toFinset (I.toFinset∪Q.toFinset) g) :
    kernels n H ((g.1::I).map point) ((g.2::Q).map point) =
      SecondAxisClipping.own n H (point (FirstDirections.direction r i)) (point g.2,point g.1)*kernels n H (I.map point) (Q.map point) := by
  have gen:=kernels_add n H (I.map point) (Q.map point) (point g.1) (point g.2)
    (by rintro u hu e;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hu
        exact no_align_both ((detached r _ _ clean true x (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))).2 _ (dirs_special rp e)))
    (by rintro v hv e;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
        exact (detached r _ _ clean false x (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))).2 _ (dirs_special rp e))
  simp only [singleton_kernel rp i c H (a:=(point g.1,point g.2)) hg] at gen
  exact gen

end
end NoFourCircle.MomentVacancy
