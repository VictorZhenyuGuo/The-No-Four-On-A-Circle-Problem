import NoFourOnACircleV3_2_FrozenFactors
import NoFourOnACircleV3_2_GeometricChecks
import NoFourOnACircleV3_2_SpecialAxisLoad

/-! # The actual second-layer bisector degree is dominated by its grid test -/
namespace NoFourCircle.SecondAxisClipping
open FirstDirections FirstLineGraph FirstSource SecondGraph SecondMatching RootTestGeometry RootTestVariance
open AxisAssignments AxisAssignments.AllLine JointPattern.Grid OldHistoryClipping
noncomputable section
attribute [local instance] Classical.propDecidable

def own (n : ℕ) (H : ℚ) (d : GridPoint) (x : RootPair) : ℚ :=
  if d∈four then gridKernel n H x.1 d x.2 else 1

theorem own_valid (n : ℕ) (H : ℚ) (hh : 2<H) (d : GridPoint) (x : RootPair) : 0≤own n H d x ∧ own n H d x≤H := by
  unfold own;split
  · exact grid_kernel_bounds n hh x.1 d x.2
  · exact ⟨zero_le_one,by linarith⟩

def test (n r : ℕ) (rp : 1≤r) (H : ℚ) (hh : 2<H) (i : Dir r) (c : ℤ) : GridTest H :=
  let d:=point (direction r i)
  .axis d c (frame rp d (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)) (own n H d) (own_valid n H hh d)

private theorem positive_free {n} (M : Finset (Site n)) (o : List GridPoint) (image : M.image label=o.toFinset)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (sp : ∀e,dir e∈ds)
    (p : Site n) (u d : GridPoint) (H : ℚ) (hh : 2<H) :
    0≤products (fun e=>1+lineMoment n (fun a=>gridKernel n H a.1) o (label p,u) e) (free d) := by
  have pos (e : GridPoint) (he : e∈four) : 0≤1+lineMoment n (fun a=>gridKernel n H a.1) o (label p,u) e := by
    rw [←factor_moment M o image ds legal sp p e he H u]
    unfold dirFactor rootFactor
    split
    · exact zero_le_one
    · exact (grid_kernel_bounds n hh ..).1
  have all (D : List GridPoint) (incl : ∀e∈D,e∈four) : 0≤products (fun e=>1+lineMoment n (fun a=>gridKernel n H a.1) o (label p,u) e) D := by
    induction D with
    | nil => exact zero_le_one
    | cons e es ih => exact mul_nonneg (pos e (incl e (.head _))) (ih (fun a h=>incl a (List.mem_cons_of_mem _ h)))
  exact all _ (fun _ h=>(List.mem_filter.mp h).1)

private theorem vertex_iff {n r} (M : Finset (Site n)) (i : Dir r) (p x : Site n) :
    vertex (slot 1 i) (key r M (slot 1 i) p)∈(secondGraph r M).verticesOf x ↔ key r M (slot 1 i) x=key r M (slot 1 i) p := by
  simpa [vertex] using incident (key r M) (vertex (slot 1 i) (key r M (slot 1 i) p)) x

private theorem load_sum {n r} (M : Finset (Site n)) (i : Dir r) (p : Site n) (H : ℚ) :
    weightLoad (secondGraph r M) (candidates M) (rootWeight H M) (vertex (slot 1 i) (key r M (slot 1 i) p)) =
    ∑x∈(candidates M).toFinset.filter (fun x=>key r M (slot 1 i) x=key r M (slot 1 i) p),rootWeight H M x := by
  classical
  unfold weightLoad SecondMatching.meanLoad
  have nd : (candidates M).Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  rw [Finset.sum_filter,List.sum_toFinset _ nd]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [decide_eq_true_eq]
  by_cases h : key r M (slot 1 i) x = key r M (slot 1 i) p
  · simp only [if_pos h,if_pos ((vertex_iff M i p x).mpr h)]
  · simp only [if_neg h,if_neg (fun m=>h ((vertex_iff M i p x).mp m))]

theorem private_load {n r} (M : Finset (Site n)) (i : Dir r) (p : Site n) (H : ℚ) (hh : 2<H)
    (empty : partner M (direction r i) p=none) :
    weightLoad (secondGraph r M) (candidates M) (rootWeight H M) (vertex (slot 1 i) (key r M (slot 1 i) p))≤W H := by
  classical
  rw [load_sum]
  have sub : (candidates M).toFinset.filter (fun x=>key r M (slot 1 i) x=key r M (slot 1 i) p)⊆{p} := by
    intro x hx
    apply Finset.mem_singleton.mpr
    by_contra ne
    obtain ⟨_,_,_,err,_⟩:=(axis_collision M i x p ne).mp (Finset.mem_filter.mp hx).2
    simp [empty] at err
  have m:=Finset.sum_le_sum_of_subset_of_nonneg (f:=rootWeight H M) sub (fun x _ _=>(root_bound H hh M x).1)
  simpa only [Finset.sum_singleton] using m.trans (by simpa only [Finset.sum_singleton] using (root_bound H hh M p).2)

private theorem reflected_term {n r} (M : Finset (Site n)) (o : List GridPoint) (image : M.image label=o.toFinset)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (sp : ∀e,dir e∈ds) (i : Dir r)
    (x u : Site n) (H : ℚ) (hit : partner M (direction r i) x=some u) :
    let d:=point (direction r i)
    rootWeight H M x=(own n H d (label x,label u)*occurs [label u] o)*
      products (fun e=>1+lineMoment n (fun a=>gridKernel n H a.1) o (label x,label u) e) (free d) := by
  let d:=point (direction r i)
  have seen := (partner_spec hit).1
  have mem : label u∈o:=List.mem_toFinset.mp (image ▸Finset.mem_image_of_mem label seen)
  have val : occurs [label u] o=1:=by simp [occurs,mem]
  dsimp only
  rw [val,mul_one,factored_root M o image ds legal sp x d H (label u)]
  change (if d∈four then dirFactor M H x d else 1)*_ = own n H d (label x,label u)*_
  by_cases h : d∈four
  · simp only [own,h,if_true]
    apply congrArg (fun z=>z*_)
    change rootFactor H M x (direction r i) = _
    unfold rootFactor; rw [hit]
    rfl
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
theorem real_load {n r} (rp : 1≤r) (M : Finset (Site n)) (o : List GridPoint) (image : M.image label=o.toFinset)
    (legal : compatible n (SecondGeometry.directions r) o.toFinset)
    (i : Dir r) (p u : Site n) (H : ℚ) (hh : 2<H) (hit : partner M (direction r i) p=some u) :
    weightLoad (secondGraph r M) (candidates M) (rootWeight H M) (vertex (slot 1 i) (key r M (slot 1 i) p))≤
    (test n r rp H hh i (SecondGraph.polar (direction r i) p u)).value n o := by
  classical
  let d:=point (direction r i)
  let c:=SecondGraph.polar (direction r i) p u
  let S:=(candidates M).toFinset.filter (fun x=>key r M (slot 1 i) x=key r M (slot 1 i) p)
  let P:=(pairs n d c).toFinset
  let weight := fun a : RootPair=>(own n H d a*occurs [a.2] o) *
    products (fun e=>1+lineMoment n (fun b=>gridKernel n H b.1) o a e) (free d)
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
    have prod:=positive_free M o image _ legal sp x a.2 d H hh
    have e : (label x,a.2)=a:=Prod.ext hx rfl
    rw [e] at prod
    exact mul_nonneg (mul_nonneg (own_valid n H hh d a).1 (by unfold occurs;split <;> norm_num)) prod
  rw [load_sum]
  change (∑x∈S,rootWeight H M x)≤RootTestVariance.sumF (pairs n d c) weight
  rw [RootTestVariance.sumF,←List.sum_toFinset _ (ReflectionCount.nodup n d c)]
  calc
    ∑x∈S,rootWeight H M x = ∑x∈S,weight (f x) :=
      Finset.sum_congr rfl (fun x hx=>reflected_term M o image _ legal sp i x (mate x) H (info x hx).1)
    _ = ∑y∈S.image f,weight y := (Finset.sum_image (fun x _ y _ eq=>label_inj (congrArg Prod.fst eq))).symm
    _ ≤ ∑y∈P,weight y := Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy=>by obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact mem x hx) (fun a ha _=>pos a ha)


private theorem coefficient {r} (i : Dir r) : coeff r (slot 1 i)=min 1 (8/(height (direction r i):ℚ)^2) := by
  simp [coeff,slot]

/-- The geometric clipping test for **each actual axis slot** is centred
below its own advertised degree factor; the additive error is uniform
in the integer intercept, including diagonal boundary axes. -/
theorem center_bound {n r : ℕ} (rp : 1≤r) (heightBound : r^2≤n) (i : Dir r) (c : ℤ) (H μ : ℚ)
    (hh : 2<H) (mp : 0≤μ) (nm : (n:ℚ)*μ≤1) (mh : μ*H≤1) :
    (test n r rp H hh i c).center n (dirs r) μ ≤
      coeff r (slot 1 i)*n + (320*((dirs r).length:ℚ)*H^5+4*H^2+3*H) := by
  let d:=point (direction r i)
  have hd : d∈dirs r:=List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  let F:=frame rp d hd
  have absE:=actual_axis_center n d c F.factors (dirs r) (own n H d) hh mp nm mh
    F.nonzero F.dim F.independent F.transverse F.nz (fun _ h=>dirs_nonzero _ h) (own_valid n H hh d)
  have E : (test n r rp H hh i c).center n (dirs r) μ - μ*sumF (pairs n d c) (own n H d) ≤
      320*((dirs r).length:ℚ)*H^5+4*H^2 := by
    have leabs (z : ℚ) : z≤absRat z := by unfold absRat;split <;> linarith
    exact (leabs _).trans absE
  have oldN : μ*(n:ℚ)^2≤n := by
    have h:=mul_le_mul_of_nonneg_left nm (Nat.cast_nonneg (α:=ℚ) n)
    nlinarith only [h]
  by_cases s : d∈four
  · obtain ⟨e,_,eq⟩:=List.mem_map.mp s
    have key : height (direction r i)=1 := by
      have h : ((dir e).x,(dir e).y)=direction r i := congrArg (fun v : GridPoint=>(v.x,v.y)) eq
      rw [←h];cases e <;> decide
    have cap : coeff r (slot 1 i)=1 := by rw [coefficient,key];norm_num
    have raw:=SpecialRanks.special_capacity n e c hh
    rw [eq] at raw
    have same : own n H d=(fun a=>gridKernel n H a.1 d a.2):= by funext a;simp [own,s]
    have bound:=mul_le_mul_of_nonneg_left (by rw [same];exact raw : sumF (pairs n d c) (own n H d)≤(n:ℚ)^2+3*n*H) mp
    have extra:=mul_le_mul_of_nonneg_right nm (show (0:ℚ)≤H by linarith)
    rw [cap,one_mul];nlinarith only [bound,extra,oldN,E]
  · have size:=((mem_box ..).mp (Finset.mem_filter.mp (direction_mem r i)).1)
    have hpow := (Nat.pow_le_pow_left size 2).trans heightBound
    have raw:=ReflectionCount.ordinary_capacity (n:=n) d c (Finset.mem_filter.mp (direction_mem r i)).2.2 hpow
    have eq : sumF (pairs n d c) (own n H d)=((pairs n d c).length:ℚ) := by
      have one : own n H d=(fun _=>1) := by funext x;simp [own,s]
      simp [sumF,one]
    have bound:=mul_le_mul_of_nonneg_left raw mp
    have cp : 0≤coeff r (slot 1 i) := by rw [coefficient];positivity
    have b:=mul_le_mul_of_nonneg_left oldN cp
    rw [eq] at E
    rw [coefficient] at b ⊢
    change _≤μ*(min 1 (8/(height (direction r i):ℚ)^2)*(n:ℚ)^2) at bound
    nlinarith only [b,bound,E,hh]


/-- One conditional family per target and direction, indexed by the
single possible occupied old partner on that line. -/
def family (n r : ℕ) (rp : 1≤r) (H : ℚ) (hh : 2<H) (p : Site n) (i : Dir r) : Resources n (dirs r) H :=
  let d:=point (direction r i)
  .partners (label p) d (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)
    (fun u=>test n r rp H hh i (PaperPattern.Rejection.Pools.polar d (label p) u))

theorem overload_trips {n r : ℕ} (rp : 1≤r) (heightBound : r^2≤n) (M : Finset (Site n)) (o : List GridPoint)
    (image : M.image label=o.toFinset) (legal : compatible n (SecondGeometry.directions r) o.toFinset)
    (p : Site n) (i : Dir r) (H μ σ gap : ℚ) (hh : 2<H) (mp : 0≤μ) (nm : (n:ℚ)*μ≤1) (mh : μ*H≤1)
    (dummy : W H≤(1+σ)*coeff r (slot 1 i)*n)
    (margin : 320*((dirs r).length:ℚ)*H^5+4*H^2+3*H+gap≤σ*(coeff r (slot 1 i)*n))
    (over : (1+σ)*coeff r (slot 1 i)*n<weightLoad (secondGraph r M) (candidates M)
      (rootWeight H M) (vertex (slot 1 i) (key r M (slot 1 i) p))) :
    (family n r rp H hh p i).trips μ gap o=true := by
  cases h : partner M (direction r i) p with
  | none => exact ((private_load M i p H hh h).not_gt (dummy.trans_lt over)).elim
  | some u =>
    let d:=point (direction r i)
    let c:=SecondGraph.polar (direction r i) p u
    have spec := partner_spec h
    have ub : label u∈o:=List.mem_toFinset.mp (image ▸Finset.mem_image_of_mem label spec.1)
    have ul : label u∈lineSites n d (label p) := by
      apply List.mem_filter.mpr
      refine ⟨(board_label n _).mpr ⟨u,rfl⟩,decide_eq_true ?_⟩
      have a:=spec.2.2
      unfold intercept at a
      dsimp [d,parallel,label,point]
      linarith only [a]
    have pos := real_load rp M o image legal i p u H hh h
    have center:=center_bound rp heightBound i c H μ hh mp nm mh
    have high : (test n r rp H hh i c).center n (dirs r) μ+gap≤(test n r rp H hh i c).value n o := by
      change _ ≤ (test n r rp H hh i c).value n o at pos
      nlinarith only [center,margin,over,pos]
    apply List.any_eq_true.mpr
    refine ⟨([label u],test n r rp H hh i c),List.mem_map.mpr ⟨label u,ul,rfl⟩,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨by simp [OldHistoryClipping.held,ub],decide_eq_true high⟩


end
end NoFourCircle.SecondAxisClipping
