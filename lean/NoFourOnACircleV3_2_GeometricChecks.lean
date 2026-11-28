import NoFourOnACircleV3_2_FullPattern
import NoFourOnACircleV3_2_SecondParameters
import NoFourOnACircleV3_2_FirstSource

namespace NoFourCircle.SecondGeometry
open Finset FirstDirections FirstLineGraph FirstSource SecondGraph PaperPattern.Rejection
open JointPattern.Grid JointPattern.Codegree JointPattern.SharedAxes RootTestGeometry
noncomputable section
abbrev directions (r : ℕ) := (dirs r).toFinset
abbrev original (n : ℕ) := PaperScale.R n

private theorem on_board {n} (p : Site n) : FirstSource.label p∈board n :=
  List.mem_toFinset.mpr ((board_label ..).mpr ⟨p,rfl⟩)

private theorem inside_dirs (r : ℕ) (i : Dir r) : point (direction r i)∈directions r :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩)

theorem small_dir {r d} (h : d∈directions r) : Pools.small r d := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
  have bd := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp ha : a∈FirstDirections.heavy r)).1
  exact ⟨abs_le.mpr (Finset.mem_Icc.mp bd.1),abs_le.mpr (Finset.mem_Icc.mp bd.2)⟩

theorem nz_dir {r d} (h : d∈directions r) : d.x≠0∨d.y≠0 := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
  have ht := (Finset.mem_filter.mp (Finset.mem_toList.mp ha : a∈FirstDirections.heavy r)).2.1
  change a.1 ≠ 0 ∨ a.2 ≠ 0
  unfold forward at ht
  omega

private theorem align {n} (d : ℤ×ℤ) (p q : Site n) : parallel (point d) (FirstSource.label p) (FirstSource.label q) ↔
    FirstLineGraph.intercept d p=FirstLineGraph.intercept d q := by
  dsimp [parallel,point,FirstSource.label,FirstLineGraph.intercept]
  constructor <;> intro h <;> linarith

private theorem true_axis {n r} (i : Dir r) (p u : Site n) (ne : u≠p) (al : FirstLineGraph.intercept (direction r i) u=FirstLineGraph.intercept (direction r i) p) :
    ProbeGraph.axisOf (coordinates p) (coordinates u)∈Pools.axes (directions r) r n :=
  Pools.axis_in (directions r) (inside_dirs r i) (nz_dir (inside_dirs r i)) (small_dir (inside_dirs r i))
    (on_board p) (on_board u) (fun e=>ne (label_inj e.symm)) ((align _ p u).mpr al.symm)

private theorem mirror_old {n} (M : Finset (Site n)) (p u : Site n) (seen : u∈M) (ne : p≠u) :
    FirstSource.label u∈mirror n (ProbeGraph.axisOf (coordinates p) (coordinates u)) (FirstSource.label p) ∧
    FirstSource.label u∈M.image FirstSource.label := ⟨mirror_mem.mpr ⟨on_board u,fun h=>ne (label_inj h.symm),rfl⟩,Finset.mem_image_of_mem _ seen⟩

/-- Every common axis introduced by the actual two-layer graph appears
among the enumerated geometric events. -/
theorem failed_target_matching {n r} (M : Finset (Site n)) (Q : List (Site n)) (nd : Q.Nodup)
    (legal : JointPattern.Grid.compatible n (directions r) (Q.map FirstSource.label).toFinset)
    (failed : ¬(secondGraph r M).IsMatching Q) :
    geomBad n (Pools.resources (directions r) r n) (Pools.axes (directions r) r n)
      (Q.map FirstSource.label).toFinset (M.image FirstSource.label) := by
  classical
  obtain ⟨p,hp,q,hq,pq,dis⟩ : ∃p∈Q,∃q∈Q,p≠q ∧ ¬(secondGraph r M).EdgeDisjoint p q := by
    by_contra! h
    exact failed ⟨nd,h⟩
  have pm := List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩ : FirstSource.label p∈Q.map FirstSource.label)
  have qm := List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩ : FirstSource.label q∈Q.map FirstSource.label)
  have neq : FirstSource.label p≠FirstSource.label q := fun he=>pq (label_inj he)
  rw [disjoint_iff M p q pq] at dis
  push_neg at dis
  obtain ⟨i,issue⟩:=dis
  have no : FirstLineGraph.intercept (direction r i) p≠FirstLineGraph.intercept (direction r i) q :=
    fun he=>legal.2 _ pm _ qm neq ⟨on_board p,_,inside_dirs r i,(align _ _ _).mpr he⟩
  obtain ⟨u,v,up,vq,pol⟩:=issue no
  obtain ⟨uM,unp,alon⟩:=partner_spec up
  obtain ⟨vM,vnq,along⟩:=partner_spec vq
  have eq := (equal_axes (direction r i) p u q v (nz_dir (inside_dirs r i)) unp.symm vnq.symm alon.symm along.symm).mpr pol
  refine Or.inr (Or.inr ⟨(FirstSource.label p,FirstSource.label q),Finset.mem_offDiag.mpr ⟨pm,qm,neq⟩,
    (FirstSource.label u,FirstSource.label v),?_,Finset.mem_image_of_mem _ uM,Finset.mem_image_of_mem _ vM⟩)
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr ⟨on_board u,on_board v⟩,fun h=>unp (label_inj h),fun h=>vnq (label_inj h),true_axis i p u unp alon,eq⟩

private theorem axisFiber {n r} (M : Finset (Site n)) (i : Dir r) (U : Finset (Site n))
    (p q : Site n) (hq : q∈U) (pq : p≠q)
    (same : ∀x∈U,key r M (slot 1 i) x=key r M (slot 1 i) p) :
    ∃u, partner M (direction r i) p=some u ∧
      ∀x∈U,(mirror n (ProbeGraph.axisOf (coordinates p) (coordinates u)) (FirstSource.label x)).Nonempty ∧
        mirror n (ProbeGraph.axisOf (coordinates p) (coordinates u)) (FirstSource.label x) ⊆ M.image FirstSource.label := by
  classical
  obtain ⟨u,_,hu,_,_⟩:=(axis_collision M i p q pq).mp (same q hq).symm
  have inf:=partner_spec hu
  refine ⟨u,hu,?_⟩
  intro x hx
  have witness : ∃v∈M,x≠v ∧ ProbeGraph.axisOf (coordinates x) (coordinates v)=ProbeGraph.axisOf (coordinates p) (coordinates u) := by
    by_cases e : x=p
    · subst x;exact ⟨u,inf.1,inf.2.1.symm,rfl⟩
    obtain ⟨v,w,hv,hw,pol⟩:=(axis_collision M i x p e).mp (same x hx)
    have id:=Option.some.inj (hw.symm.trans hu)
    subst w
    have vinf:=partner_spec hv
    exact ⟨v,vinf.1,vinf.2.1.symm,(equal_axes _ x v p u (nz_dir (inside_dirs r i)) vinf.2.1.symm inf.2.1.symm vinf.2.2.symm inf.2.2.symm).mpr pol⟩
  obtain ⟨v,seen,ne,hv⟩:=witness
  obtain ⟨hm,hold⟩:=mirror_old M x v seen ne
  rw [hv] at hm
  refine ⟨⟨_,hm⟩,?_⟩
  intro y hy
  rwa [(Finset.card_le_one_iff.mp (mirror_one ..)) hy hm]

private theorem both_lines {r n} {i j : Dir r} {p q : Site n} (differentSlots : i≠j)
    (hi : FirstLineGraph.intercept (direction r i) p=FirstLineGraph.intercept (direction r i) q)
    (hj : FirstLineGraph.intercept (direction r j) p=FirstLineGraph.intercept (direction r j) q) : p=q := by
  apply label_inj
  have det : (point (direction r i)).x*(point (direction r j)).y -
      (point (direction r i)).y*(point (direction r j)).x≠0 := sub_ne_zero.mpr (different r i j differentSlots)
  exact line_intersection_unique det ((align _ p p).mpr rfl) ((align _ p q).mpr hi) ((align _ p p).mpr rfl) ((align _ p q).mpr hj)

private theorem line_axis_count {n r} (M : Finset (Site n)) (i j : Dir r) (U : Finset (Site n))
    (p q : Site n) (hq : q∈U) (pq : p≠q)
    (linek : ∀x∈U,key r M (slot 0 i) x=key r M (slot 0 i) p)
    (axisk : ∀x∈U,key r M (slot 1 j) x=key r M (slot 1 j) p) :
    ∃a∈Pools.resources (directions r) r n,U.card≤PaperPattern.Rejection.count n (M.image FirstSource.label) a := by
  classical
  let d:= point (direction r i)
  let L:=Pools.line n d (Pools.intercept d (FirstSource.label p))
  obtain ⟨u,hu,each⟩:=axisFiber M j U p q hq pq axisk
  let A:=ProbeGraph.axisOf (coordinates p) (coordinates u)
  have inf:=partner_spec hu
  have hA : A∈Pools.axes (directions r) r n:=true_axis j p u inf.2.1 inf.2.2
  have hL : L∈Pools.lines (directions r) r n:= Pools.line_in _ (inside_dirs r i) (small_dir (inside_dirs r i)) (on_board p)
  refine ⟨.lineAxis L A,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(L,A),Finset.mem_product.mpr ⟨hL,hA⟩,rfl⟩),?_⟩
  apply Finset.card_le_card_of_injOn FirstSource.label _ label_inj.injOn
  intro x hx
  obtain ⟨found,all⟩:=each x hx
  change FirstSource.label x ∈ (active (oneRoots n L A) (mirror n A) (M.image FirstSource.label))
  unfold active
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨on_board x,(line_key M i x p).mp (linek x hx)⟩,found⟩,all⟩

private theorem axis_axis_count {n r} (M : Finset (Site n)) (i j : Dir r) (U : Finset (Site n))
    (p q : Site n) (hq : q∈U) (pq : p≠q) (diff : i≠j)
    (left : ∀x∈U,key r M (slot 1 i) x=key r M (slot 1 i) p)
    (right : ∀x∈U,key r M (slot 1 j) x=key r M (slot 1 j) p) :
    ∃a∈Pools.resources (directions r) r n,U.card≤PaperPattern.Rejection.count n (M.image FirstSource.label) a := by
  classical
  obtain ⟨u,hu,left⟩:=axisFiber M i U p q hq pq left
  obtain ⟨v,hv,right⟩:=axisFiber M j U p q hq pq right
  let A:=ProbeGraph.axisOf (coordinates p) (coordinates u)
  let B:=ProbeGraph.axisOf (coordinates p) (coordinates v)
  have ui:=partner_spec hu
  have vi:=partner_spec hv
  have ha : A∈Pools.axes (directions r) r n :=true_axis i p u ui.2.1 ui.2.2
  have hb : B∈Pools.axes (directions r) r n :=true_axis j p v vi.2.1 vi.2.2
  have distinct : A≠B := by
    intro eq
    have id : u=v:=coordinates_injective n (ProbeGraph.opposite_unique eq)
    subst v
    exact ui.2.1 (both_lines diff ui.2.2 vi.2.2)
  refine ⟨.twoAxes A B,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(A,B),Finset.mem_offDiag.mpr ⟨ha,hb,distinct⟩,rfl⟩),?_⟩
  apply Finset.card_le_card_of_injOn FirstSource.label _ label_inj.injOn
  intro x hx
  obtain ⟨lx,ls⟩:=left x hx
  obtain ⟨rx,rs⟩:=right x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨on_board x,lx,rx⟩,Finset.union_subset ls rs⟩


private theorem common_slots {n r} (M : Finset (Site n)) (k l : Role r) (ne : k≠l) (U : Finset (Site n))
    (p q : Site n) (hq : q∈U) (pq : p≠q)
    (hk : ∀x∈U,key r M k x=key r M k p) (hl : ∀x∈U,key r M l x=key r M l p) :
    ∃a∈Pools.resources (directions r) r n,U.card≤PaperPattern.Rejection.count n (M.image FirstSource.label) a := by
  obtain ⟨⟨a,i⟩,rfl⟩:=finProdFinEquiv.surjective k
  obtain ⟨⟨b,j⟩,rfl⟩:=finProdFinEquiv.surjective l
  fin_cases a <;> fin_cases b
  · have ij : i≠j:=fun e=>ne (congrArg (slot 0) e)
    exact (pq (both_lines ij ((line_key M i q p).mp (hk q hq)).symm ((line_key M j q p).mp (hl q hq)).symm)).elim
  · exact line_axis_count M i j U p q hq pq hk hl
  · exact line_axis_count M j i U p q hq pq hl hk
  · exact axis_axis_count M i j U p q hq pq (fun e=>ne (congrArg (slot 1) e)) hk hl

private theorem common_card {n r} (M : Finset (Site n)) (v w : (secondGraph r M).Vertex) :
    (secondGraph r M).codegree v w =
    (Finset.univ.filter (fun p : Site n=>v∈(secondGraph r M).verticesOf p ∧ w∈(secondGraph r M).verticesOf p)).card := by
  classical
  unfold FiniteTypedHypergraph.codegree
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext p
  simp

/-- On every old history, a failed **actual** graph codegree is witnessed
by a line--bisector or a distinct bisector--bisector resource in the
explicit finite pool. Private dummy vertices have codegree at most one. -/
theorem failed_codegree {n r : ℕ} (hn : 1≤n) (M : Finset (Site n))
    (failed : ¬(secondGraph r M).CodegreeCap ⌊(n:ℝ)^(1/10:ℝ)⌋₊) :
    ∃a∈Pools.resources (directions r) r n, (n:ℝ)^(1/10:ℝ)<PaperPattern.Rejection.count n (M.image FirstSource.label) a := by
  classical
  unfold FiniteTypedHypergraph.CodegreeCap at failed
  push_neg at failed
  obtain ⟨v,w,ne,large⟩:=failed
  let U:=Finset.univ.filter (fun p : Site n=>v∈(secondGraph r M).verticesOf p ∧ w∈(secondGraph r M).verticesOf p)
  have bound : ⌊(n:ℝ)^(1/10:ℝ)⌋₊<U.card := (common_card M v w) ▸ large
  have cap : 1≤⌊(n:ℝ)^(1/10:ℝ)⌋₊ := Nat.le_floor (by norm_num only [Nat.cast_one];exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  obtain ⟨p,hp,q,hq,pq⟩:=Finset.one_lt_card.mp (cap.trans_lt bound)
  let inv := (finProdFinEquiv : Role r × Site n ≃ Fin (2*(inventory r).length*(n*n))).symm
  have keys (x : Site n) (hx : x∈U) : key r M (inv v).1 x=(inv v).2 ∧ key r M (inv w).1 x=(inv w).2 := by
    obtain ⟨vh,wh⟩:=(Finset.mem_filter.mp hx).2
    exact ⟨(incident (key r M) _ _).mp vh,(incident (key r M) _ _).mp wh⟩
  have kp := keys p hp
  have ine : (inv v).1 ≠ (inv w).1 := by
    intro he
    have eq : (inv v).2=(inv w).2:=kp.1.symm.trans ((congrArg (fun l=>key r M l p) he).trans kp.2)
    exact ne (inv.injective (Prod.ext he eq))
  obtain ⟨a,ha,score⟩:=common_slots M (inv v).1 (inv w).1 ine U p q hq pq
    (fun x hx=>(keys x hx).1.trans kp.1.symm) (fun x hx=>(keys x hx).2.trans kp.2.symm)
  exact ⟨a,ha,Nat.lt_of_floor_lt (bound.trans_le score)⟩

theorem actual_codegree_covered {n : ℕ} (hn : 1≤n) (M : Finset (Site n)) (Q : Finset GridPoint)
    (failed : ¬(G₂ n M).CodegreeCap ⌊(n:ℝ)^(1/10:ℝ)⌋₊) :
    geomBad n (Pools.resources (directions (original n)) (original n) n) (Pools.axes (directions (original n)) (original n) n)
      Q (M.image FirstSource.label) := Or.inl (failed_codegree hn M failed)


/-- Prescribed old-to-new heavy chords have distinct bisectors. The
other conditions are the two individual heavy-line matchings and
disjointness of their site sets. -/
def distinctChords (n : ℕ) (ds : Finset GridPoint) (I Q : Finset GridPoint) : Prop :=
  ∀p∈Q,∀u∈I,∀q∈Q,∀v∈I,JointPattern.Grid.heavy n ds p u → JointPattern.Grid.heavy n ds q v →
    ProbeGraph.axisOf (site p) (site u)=ProbeGraph.axisOf (site q) (site v) → p=q ∧ u=v

theorem normal_align {p u d : GridPoint} {c : ℤ}
    (eq : ProbeGraph.axisOf (site p) (site u)=Pools.axis d c) : parallel d p u := by
  let mid:=ProbeGraph.doubledMid (site p) (site u)
  let z : ProbeGraph.Site := (mid.1-d.y,mid.2+d.x)
  have cent : Pools.axis d c mid := eq ▸ ProbeGraph.midpoint_on_axis (site p) (site u)
  have on : Pools.axis d c z := by
    unfold Pools.axis at cent ⊢
    dsimp only [z]
    linear_combination cent
  rw [←eq] at on
  unfold ProbeGraph.axisOf at on
  dsimp [z,mid,ProbeGraph.doubledMid,site] at on
  unfold parallel
  linear_combination on

/-- The paper's distinct-chord condition implies the exclusion of two
pinned reflections used by the finite history estimate. -/
theorem pinned_exclusion {n r : ℕ} {ds I Q : Finset GridPoint} (boardQ : Q⊆board n)
    (separate : distinctChords n ds I Q) :
    ∀pq∈Q.offDiag,∀uv∈options n (Pools.axes ds r n) pq.1 pq.2,uv.1∈I → uv.2∉I := by
  classical
  rintro ⟨p,q⟩ hpq ⟨u,v⟩ opt hu hv
  obtain ⟨hP,hQ,pq⟩:=Finset.mem_offDiag.mp hpq
  obtain ⟨_,_,a,e⟩:=option_props opt
  obtain ⟨⟨d,c⟩,mem,ax⟩:=Finset.mem_image.mp a
  have dmem := (Finset.mem_product.mp mem).1
  have left : ProbeGraph.axisOf (site p) (site u)=Pools.axis d c:=ax.symm
  have right : ProbeGraph.axisOf (site q) (site v)=Pools.axis d c:=e.symm.trans left
  exact pq (separate p hP u hu q hQ v hv ⟨boardQ hP,d,dmem,normal_align left⟩
    ⟨boardQ hQ,d,dmem,normal_align right⟩ e).1

/-- Forced coincident bisectors of prescribed old partners preclude joint
selection of the two target edges on each matching old history. -/
theorem forced_shared_axis {n r} (M : Finset (Site n)) (i : Dir r) (p u q v : Site n)
    (hu : u∈M) (hv : v∈M) (uq : u≠p) (vq : v≠q) (pq : p≠q)
    (along : FirstLineGraph.intercept (direction r i) u=FirstLineGraph.intercept (direction r i) p)
    (oldMatch : ∀x∈M,∀y∈M,FirstLineGraph.intercept (direction r i) x=FirstLineGraph.intercept (direction r i) y → x=y)
    (eq : ProbeGraph.axisOf (coordinates p) (coordinates u)=ProbeGraph.axisOf (coordinates q) (coordinates v)) :
    ¬(secondGraph r M).EdgeDisjoint p q := by
  have part : ProbeGraph.axisOf (coordinates p) (coordinates u)=
      Pools.axis (point (direction r i)) (SecondGraph.polar (direction r i) p u) := by
    funext z; apply propext
    exact axis_equation _ p u (nz_dir (inside_dirs r i)) uq.symm along.symm z
  have ql := (align _ q v).mp (normal_align (p:=FirstSource.label q) (u:=FirstSource.label v) (eq.symm.trans part))
  intro h
  exact ((disjoint_iff M p q pq).mp h i).2 ⟨u,v,partner_eq M _ p u hu uq along oldMatch,partner_eq M _ q v hv vq ql.symm oldMatch,
    (equal_axes _ p u q v (nz_dir (inside_dirs r i)) uq.symm vq.symm along.symm ql).mp eq⟩


end
end NoFourCircle.SecondGeometry
