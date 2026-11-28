import NoFourOnACircleV3_3_HostPairKernel
import NoFourOnACircleV3_3_HostAxisClipping
import NoFourOnACircleV3_2_ProbeKernel

namespace NoFourCircle.HostProbe
open FirstSource FirstDirections RootTestGeometry JointPattern.Grid AxisAssignments PaperPattern
open ThirdLayer ThirdLayer.TwoAxisRoots ThirdLayer.LocalProbeLoss MomentVacancy SecondGraph RootTestVariance
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem cross_lines (p : GridPoint) {l : Line} (hl : l∈rootLines p) : l.root=p := by
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hl
  rfl

/-- A new regular chord creates just its own singleton kernel.  The
number of old roots and previously resolved chords is arbitrary. -/
theorem kernels_add (n : ℕ) (host : Finset GridPoint) (H : ℚ) (I Q : List GridPoint) (u v : GridPoint)
    (older : ∀x∈I,∀d : JointPattern.Grid.Dir,¬parallel (dir d) v x)
    (newer : ∀y∈Q,∀d : JointPattern.Grid.Dir,¬parallel (dir d) y u) :
    HostAverage.kernels n host H (u::I) (v::Q)=HostAverage.kernels n host H [u] [v]*HostAverage.kernels n host H I Q := by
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
  simp only [HostRegularDensity.product_over_lines,HostRegularDensity.frameKernel,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.prod_append]
  congr 1
  · exact congrArg List.prod (List.map_congr_left (fun l hl=>congrArg _ (solo l hl)))
  · exact congrArg List.prod (List.map_congr_left (fun l hl=>congrArg _ (prev l hl)))


theorem singleton_kernel {r n : ℕ} (host : Finset GridPoint) (rp : 1≤r)
    (i : SecondGraph.Dir r) (c : ℤ) (H : ℚ) {a : RootPair}
    (h : a∈pairs n (point (direction r i)) c) :
    HostAverage.kernels n host H [a.1] [a.2]=HostAxisClipping.own n host H (point (direction r i)) (a.2,a.1) := by
  let d:=point (direction r i)
  have info:=ReflectionCount.pair_mem h
  have hd : d∈dirs r:=List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  let F:=frame rp d hd
  have atChord : parallel d a.2 a.1:=info.2.2.2.1
  have legal : compatible n (SecondGeometry.directions r) [a.1].toFinset := by
    constructor
    · exact Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr info.1)
    · intro x hx y hy ne
      have ex : x=a.1 := by simpa using hx
      have ey : y=a.1 := by simpa using hy
      exact (ne (ex.trans ey.symm)).elim
  rw [HostRegularDensity.single_column_grid n host H (SecondGeometry.directions r) _ _
    (fun e=>List.mem_toFinset.mpr (dirs_special rp e)) legal]
  simp only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,Finset.prod_singleton]
  by_cases special : d∈four
  · obtain ⟨e,_,he⟩:=List.mem_map.mp special
    rw [HostAxisClipping.own,if_pos special]
    change HostRegularDensity.pairKernel n host H a.1 a.2=HostKernel.kernel n host H d a.2 a.1
    rw [←he] at atChord ⊢
    exact HostRegularDensity.special_pair n host H a.1 a.2 (List.mem_toFinset.mpr info.1) info.2.2.1.symm _ atChord
  · rw [HostAxisClipping.own,if_neg special]
    apply HostRegularDensity.ordinary_pair
    intro e extra
    apply info.2.2.1
    have ef : dir e∈four := by cases e <;> simp [four,dir]
    have free : dir e∈SecondGraph.free d := List.mem_filter.mpr ⟨ef,decide_eq_true (fun eq=>special (eq ▸ef))⟩
    exact line_intersection_unique (F.transverse _ free) (by simp [parallel]) atChord (by simp [parallel]) extra

theorem actual_kernel_step {r n : ℕ} (host : Finset GridPoint) (rp : 1≤r) (i : SecondGraph.Dir r)
    (c : ℤ) (H : ℚ) (I Q : List ThirdLayer.Site) (g : Chord)
    (hg : (point g.1,point g.2)∈pairs n (point (direction r i)) c)
    (clean : ¬nearPins (inventory r).toFinset (I.toFinset∪Q.toFinset) g) :
    HostAverage.kernels n host H ((g.1::I).map point) ((g.2::Q).map point) =
      HostAxisClipping.own n host H (point (direction r i)) (point g.2,point g.1)*
        HostAverage.kernels n host H (I.map point) (Q.map point) := by
  have gen:=kernels_add n host H (I.map point) (Q.map point) (point g.1) (point g.2)
    (by rintro u hu e;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hu
        exact no_align_both ((detached r _ _ clean true x (Finset.mem_union_left _ (List.mem_toFinset.mpr hx))).2 _ (dirs_special rp e)))
    (by rintro v hv e;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
        exact (detached r _ _ clean false x (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))).2 _ (dirs_special rp e))
  simp only [singleton_kernel host rp i c H (a:=(point g.1,point g.2)) hg] at gen
  exact gen

end
end NoFourCircle.HostProbe
