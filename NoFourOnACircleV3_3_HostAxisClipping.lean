import NoFourOnACircleV3_3_HostResourceCenters
import NoFourOnACircleV3_3_HostClipping
import NoFourOnACircleV3_2_GeometricChecks

/-! # The actual second-layer bisector degree is dominated by its grid test -/
namespace NoFourCircle.HostAxisClipping
open FirstDirections FirstLineGraph FirstSource SecondGraph SecondMatching RootTestGeometry RootTestVariance
open AxisAssignments AxisAssignments.AllLine JointPattern.Grid OldHistoryClipping
open HostTests HostLineLoad
noncomputable section
attribute [local instance] Classical.propDecidable

def own (n : ℕ) (host : Finset GridPoint) (H : ℚ) (d : GridPoint) (x : RootPair) : ℚ :=
  if d∈four then HostKernel.kernel n host H d x.1 x.2 else 1

theorem own_valid (n : ℕ) (host : Finset GridPoint) (H : ℚ) (hh : 2<H) (d : GridPoint) (x : RootPair) : 0≤own n host H d x ∧ own n host H d x≤H := by
  unfold own;split
  · exact HostKernel.host_kernel_bounds n host hh d x.1 x.2
  · exact ⟨zero_le_one,by linarith⟩

def test (n r : ℕ) (host : Finset GridPoint) (rp : 1≤r) (H : ℚ) (hh : 2<H) (i : Dir r) (c : ℤ) : HostTests.Test H :=
  let d:=point (direction r i)
  .axis d c (frame rp d (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)) (own n host H d) (own_valid n host H hh d)

private theorem vertex_iff {n r} (M : Finset (Site n)) (i : Dir r) (p x : Site n) :
    vertex (slot 1 i) (key r M (slot 1 i) p)∈(secondGraph r M).verticesOf x ↔ key r M (slot 1 i) x=key r M (slot 1 i) p := by
  simpa [vertex] using incident (key r M) (vertex (slot 1 i) (key r M (slot 1 i) p)) x

private theorem load_sum {n r} (host : Finset GridPoint) (M : Finset (Site n)) (i : Dir r) (p : Site n) (H : ℚ) :
    weightLoad (secondGraph r M) (HostSecondSampler.candidates host M) (HostSecondSampler.rootWeight host H M) (vertex (slot 1 i) (key r M (slot 1 i) p)) =
    ∑x∈(HostSecondSampler.candidates host M).toFinset.filter (fun x=>key r M (slot 1 i) x=key r M (slot 1 i) p),HostSecondSampler.rootWeight host H M x := by
  classical
  unfold weightLoad SecondMatching.meanLoad
  have nd : (HostSecondSampler.candidates host M).Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  rw [Finset.sum_filter,List.sum_toFinset _ nd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [decide_eq_true_eq]
  by_cases h : key r M (slot 1 i) x = key r M (slot 1 i) p
  · simp only [if_pos h,if_pos ((vertex_iff M i p x).mpr h)]
  · simp only [if_neg h,if_neg (fun m=>h ((vertex_iff M i p x).mp m))]

theorem private_load {n r} (host : Finset GridPoint) (M : Finset (Site n)) (i : Dir r) (p : Site n) (H : ℚ) (hh : 2<H)
    (empty : partner M (direction r i) p=none) :
    weightLoad (secondGraph r M) (HostSecondSampler.candidates host M) (HostSecondSampler.rootWeight host H M) (vertex (slot 1 i) (key r M (slot 1 i) p))≤W H := by
  classical
  rw [load_sum]
  have sub : (HostSecondSampler.candidates host M).toFinset.filter (fun x=>key r M (slot 1 i) x=key r M (slot 1 i) p)⊆{p} := by
    intro x hx
    apply Finset.mem_singleton.mpr
    by_contra ne
    obtain ⟨_,_,_,err,_⟩:=(axis_collision M i x p ne).mp (Finset.mem_filter.mp hx).2
    simp [empty] at err
  have m:=Finset.sum_le_sum_of_subset_of_nonneg (f:=HostSecondSampler.rootWeight host H M) sub (fun x _ _=>(HostSecondSampler.root_bound host H hh M x).1)
  simpa only [Finset.sum_singleton] using m.trans (by simpa only [Finset.sum_singleton] using (HostSecondSampler.root_bound host H hh M p).2)

private theorem reflected_term {n r} (host : Finset GridPoint) (M : Finset (Site n)) (o : List GridPoint) (image : M.image label=o.toFinset) (inside : o.toFinset ⊆ host)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (sp : ∀e,dir e∈ds) (i : Dir r)
    (x u : Site n) (allowed : label x ∈ host) (H : ℚ) (hit : partner M (direction r i) x=some u) :
    let d:=point (direction r i)
    HostSecondSampler.rootWeight host H M x=(axisOwn host (own n host H d) (label x,label u)*occurs [label u] o)*
      products (fun e=>1+lineMoment n (fun a=>maskedKernel n host H a.1) o (label x,label u) e) (free d) := by
  let d:=point (direction r i)
  have seen := (partner_spec hit).1
  have mem : label u∈o:=List.mem_toFinset.mp (image ▸Finset.mem_image_of_mem label seen)
  have val : occurs [label u] o=1:=by simp [occurs,mem]
  have uh : label u ∈ host := inside (List.mem_toFinset.mpr mem)
  dsimp only
  rw [axisOwn, if_pos ⟨allowed,uh⟩,val,mul_one,HostFactors.factored_root host M o image inside ds legal sp x d H (label u)]
  change (if d∈four then HostFactors.dirFactor host M H x d else 1)*_ = own n host H d (label x,label u)*_
  by_cases h : d∈four
  · simp only [own,h,if_true]
    apply congrArg (fun z=>z*_)
    change HostSecondSampler.rootFactor host H M x (direction r i) = _
    unfold HostSecondSampler.rootFactor; rw [hit]
  · simp [own,h];rfl

private theorem pair_in {n r} (i : Dir r) (x u : Site n) (ne : u≠x)
    (along : intercept (direction r i) u=intercept (direction r i) x) :
    (label x,label u)∈pairs n (point (direction r i)) (SecondGraph.polar (direction r i) x u) := by
  apply List.mem_flatMap.mpr
  refine ⟨label x,(board_label n _).mpr ⟨x,rfl⟩,List.mem_map.mpr ⟨label u,?_,rfl⟩⟩
  apply List.mem_filter.mpr
  refine ⟨(board_label n _).mpr ⟨u,rfl⟩,decide_eq_true ⟨fun eq=>ne (label_inj eq),?_,rfl⟩⟩
  unfold intercept at along
  dsimp [parallel,label,point]
  linarith only [along]

/-- The weight of all eligible roots on a real bisector slot is at most
the grid test with its single occupied reflected partner. The proof
injects each incident root into its actual ordered reflection pair. -/
theorem real_load {n r} (rp : 1≤r) (host : Finset GridPoint) (M : Finset (Site n)) (o : List GridPoint) (image : M.image label=o.toFinset) (inside : o.toFinset ⊆ host)
    (legal : compatible n (SecondGeometry.directions r) o.toFinset)
    (i : Dir r) (p u : Site n) (H : ℚ) (hh : 2<H) (hit : partner M (direction r i) p=some u) :
    weightLoad (secondGraph r M) (HostSecondSampler.candidates host M) (HostSecondSampler.rootWeight host H M) (vertex (slot 1 i) (key r M (slot 1 i) p))≤
    (test n r host rp H hh i (SecondGraph.polar (direction r i) p u)).value n host o := by
  classical
  let d:=point (direction r i)
  let c:=SecondGraph.polar (direction r i) p u
  let S:=(HostSecondSampler.candidates host M).toFinset.filter (fun x=>key r M (slot 1 i) x=key r M (slot 1 i) p)
  let P:=(pairs n d c).toFinset
  let weight := fun a : RootPair=>(axisOwn host (own n host H d) a*occurs [a.2] o) *
    products (fun e=>1+lineMoment n (fun b=>maskedKernel n host H b.1) o a e) (free d)
  let mate := fun x : Site n=>(partner M (direction r i) x).getD x
  let f := fun x : Site n=>(label x,label (mate x))
  have sp (e) : dir e∈SecondGeometry.directions r:=List.mem_toFinset.mpr (dirs_special rp e)
  have info (x : Site n) (hx : x∈S) : partner M (direction r i) x=some (mate x) ∧ SecondGraph.polar (direction r i) x (mate x)=c := by
    have eq:=(axis_key M i x p).mp (Finset.mem_filter.mp hx).2
    cases h : partner M (direction r i) x with
    | none => simp [keyValue,h,hit] at eq
    | some v =>
      simp [keyValue,h,hit] at eq
      exact ⟨by simp [mate,h],by simpa [mate,h,c] using eq⟩
  have mem (x) (hx : x∈S) : f x∈P := by
    obtain ⟨h,s⟩:=info x hx
    have t:=partner_spec h
    apply List.mem_toFinset.mpr
    exact s ▸pair_in i x (mate x) t.2.1 t.2.2
  have pos (a) (ha : a∈P) : 0≤weight a := by
    obtain ⟨x,hx⟩:=(board_label n _).mp (ReflectionCount.pair_mem (List.mem_toFinset.mp ha)).1
    have prod:=HostFactors.free_nonneg host M o image inside _ legal sp (label x) ((board_label n _).mpr ⟨x,rfl⟩) d H hh a.2
    have e : (label x,a.2)=a:=Prod.ext hx rfl
    rw [e] at prod
    have nn : 0 ≤ axisOwn host (own n host H d) a := by
      unfold axisOwn; split
      · exact (own_valid n host H hh d a).1
      · rfl
    exact mul_nonneg (mul_nonneg nn (by unfold occurs;split <;> norm_num)) prod
  rw [load_sum]
  change (∑x∈S,HostSecondSampler.rootWeight host H M x)≤RootTestVariance.sumF (pairs n d c) weight
  rw [RootTestVariance.sumF,←List.sum_toFinset _ (ReflectionCount.nodup n d c)]
  calc
    ∑x∈S,HostSecondSampler.rootWeight host H M x = ∑x∈S,weight (f x) :=
      Finset.sum_congr rfl (fun x hx=>reflected_term host M o image inside _ legal sp i x (mate x) (by
        exact (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1)).2).2) H (info x hx).1)
    _ = ∑y∈S.image f,weight y := (Finset.sum_image (fun x _ y _ eq=>label_inj (congrArg Prod.fst eq))).symm
    _ ≤ ∑y∈P,weight y := Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy=>by obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact mem x hx) (fun a ha _=>pos a ha)


private theorem coefficient {r} (i : Dir r) : coeff r (slot 1 i)=min 1 (8/(height (direction r i):ℚ)^2) := by
  simp [coeff,slot]

/-- The geometric clipping test for **each actual axis slot** is centred
below its own advertised degree factor; the additive error is uniform
in the integer intercept, including diagonal boundary axes. -/
theorem center_bound {n r : ℕ} (host : Finset GridPoint) (rp : 1≤r) (heightBound : r^2≤n)
    (i : Dir r) (c : ℤ) (H μ : ℚ) (hh : 2<H) (mp : 0≤μ) (nm : (n:ℚ)*μ≤1) (mh : μ*H≤1) :
    (test n r host rp H hh i c).center n host (dirs r) μ ≤
      coeff r (slot 1 i)*n + centerError (dirs r) H := by
  let d := point (direction r i)
  have hd : d ∈ dirs r := List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  have spec : ∀ e ∈ (frame rp d hd).factors, ∃ a : JointPattern.Grid.Dir, e = dir a := by
    intro e he
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    exact ⟨a,rfl⟩
  have size := ((mem_box ..).mp (Finset.mem_filter.mp (direction_mem r i)).1)
  have powBound := (Nat.pow_le_pow_left size 2).trans heightBound
  have canonical : (own n host H d = fun _ => 1) ∨ ∃ e : JointPattern.Grid.Dir,
      d = dir e ∧ own n host H d = fun x => HostKernel.kernel n host H d x.1 x.2 := by
    by_cases hs : d ∈ four
    · obtain ⟨e,_,eq⟩ := List.mem_map.mp hs
      exact Or.inr ⟨e,eq.symm,by funext x; simp [own,hs]⟩
    · exact Or.inl (by funext x; simp [own,hs])
  have bound := HostResourceCenters.axis_center n host d c (frame rp d hd) (dirs r) μ H hh mp nm mh
    (fun g hg => dirs_nonzero g hg) spec (Finset.mem_filter.mp (direction_mem r i)).2.2 powBound
    (own n host H d) (own_valid n host H hh d) canonical
  simpa only [test, coefficient, axisQuota, heightOf, d, point] using bound

/-- One conditional family per target and direction, indexed by the
single possible occupied old partner on that line. -/
def family (n r : ℕ) (host : Finset GridPoint) (rp : 1≤r) (H : ℚ) (hh : 2<H) (p : Site n) (i : Dir r) : HostClipping.Resources n host (dirs r) H :=
  let d:=point (direction r i)
  .partners (label p) d (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)
    (fun u=>test n r host rp H hh i (PaperPattern.Rejection.Pools.polar d (label p) u))

theorem overload_trips {n r : ℕ} (rp : 1≤r) (heightBound : r^2≤n) (host : Finset GridPoint) (M : Finset (Site n)) (o : List GridPoint)
    (image : M.image label=o.toFinset) (inside : o.toFinset ⊆ host) (legal : compatible n (SecondGeometry.directions r) o.toFinset)
    (p : Site n) (i : Dir r) (H μ σ gap : ℚ) (hh : 2<H) (mp : 0≤μ) (nm : (n:ℚ)*μ≤1) (mh : μ*H≤1)
    (dummy : W H≤(1+σ)*coeff r (slot 1 i)*n)
    (margin : centerError (dirs r) H+gap≤σ*(coeff r (slot 1 i)*n))
    (over : (1+σ)*coeff r (slot 1 i)*n<weightLoad (secondGraph r M) (HostSecondSampler.candidates host M)
      (HostSecondSampler.rootWeight host H M) (vertex (slot 1 i) (key r M (slot 1 i) p))) :
    (family n r host rp H hh p i).trips μ gap o=true := by
  cases h : partner M (direction r i) p with
  | none => exact ((private_load host M i p H hh h).not_gt (dummy.trans_lt over)).elim
  | some u =>
    let d:=point (direction r i)
    let c:=SecondGraph.polar (direction r i) p u
    have spec := partner_spec h
    have ub : label u∈o:=List.mem_toFinset.mp (image ▸Finset.mem_image_of_mem label spec.1)
    have ul : label u∈HostKernel.line n host d (label p) := by
      apply (HostKernel.mem_line ..).mpr
      refine ⟨(board_label n _).mpr ⟨u,rfl⟩,?_,inside (List.mem_toFinset.mpr ub)⟩
      have a:=spec.2.2
      unfold intercept at a
      dsimp [d,parallel,label,point]
      linarith only [a]
    have pos := real_load rp host M o image inside legal i p u H hh h
    have center:=center_bound host rp heightBound i c H μ hh mp nm mh
    have high : (test n r host rp H hh i c).center n host (dirs r) μ+gap≤(test n r host rp H hh i c).value n host o := by
      change _ ≤ (test n r host rp H hh i c).value n host o at pos
      nlinarith only [center,margin,over,pos]
    apply List.any_eq_true.mpr
    refine ⟨([label u],test n r host rp H hh i c),List.mem_map.mpr ⟨label u,ul,rfl⟩,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨by simp [OldHistoryClipping.held,ub],decide_eq_true high⟩


end
end NoFourCircle.HostAxisClipping
