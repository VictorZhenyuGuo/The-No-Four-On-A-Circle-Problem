import NoFourOnACircleV3_2_JointPopulation
import NoFourOnACircleV3_2_AxisClipping

/-! # The single shared vacancy in the two-root bisector moment -/
namespace NoFourCircle.MomentVacancy
open FirstDirections FirstLineGraph FirstSource SecondGraph SecondGeometry TwoColourPopulation
open SecondMatching FiniteTypedHypergraph RootTestGeometry RootTestVariance AxisAssignments
open JointPattern.Grid JointPattern.Codegree PaperScale SourceMatching RowConditional
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem lift_matching (G : FiniteTypedHypergraph) (ys : List G.Edge)
    (es : List (subgraph G ys).Edge) (ok : (subgraph G ys).IsMatching es) :
    G.IsMatching (es.map (kept ys).get) := by
  have nd : (kept ys).Nodup:=(List.nodup_finRange _).sublist List.filter_sublist
  refine ⟨ok.1.map (fun _ _ h=>nd.get_inj_iff.mp h),?_⟩
  intro p hp q hq ne
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hq
  exact ok.2 _ ha _ hb (fun h=>ne (congrArg (kept ys).get h))

theorem branch_matching (G : FiniteTypedHypergraph) (ys : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀ys,pass ys=true→(subgraph G ys).MatchingLaw) :
    ∀i,G.IsMatching ((branch G ys pass law).outcome i) := by
  by_cases h : pass ys=true
  · rw [branch,dif_pos h]
    intro i
    exact lift_matching G ys _ ((law ys h).matching _ (List.get_mem _ i))
  · rw [branch,dif_neg h];intro i; exact ⟨by simp [single],by simp [single]⟩

theorem layer_matches {n : ℕ} (w : Window n) (hn : 1≤n) (M : Finset (Site n)) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) :
    ∀i,(G₂ n M).IsMatching ((layer w hn M H σ hp lo hi).outcome i) := by
  by_cases h : (G₂ n M).CodegreeCap (codeLimit n)
  · rw [layer,dif_pos h];intro i;exact branch_matching _ _ _ _ i.2
  · rw [layer,dif_neg h];intro i;exact ⟨by simp [single],by simp [single]⟩

private theorem comp_line {n r} (M : Finset (Site n)) (o : List GridPoint) (image : M.image label=o.toFinset)
    (legal : compatible n (directions r) o.toFinset) (i : Dir r) (u v : Site n) (hu : u∈M) (hv : v∈M)
    (al : intercept (direction r i) u=intercept (direction r i) v) : u=v := by
  by_contra ne
  have a : label u∈o.toFinset:=image ▸Finset.mem_image_of_mem _ hu
  have b : label v∈o.toFinset:=image ▸Finset.mem_image_of_mem _ hv
  apply legal.2 _ a _ b (fun h=>ne (label_inj h))
  refine ⟨List.mem_toFinset.mpr ((board_label n _).mpr ⟨u,rfl⟩),point (direction r i),List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩),?_⟩
  unfold intercept at al
  dsimp [parallel,point,label]
  linarith only [al]

def present (o : List GridPoint×List GridPoint) (uv : RootPair) : ℚ :=
  occurs [uv.1] o.1 * occurs [uv.2] o.2

def hits (o : List GridPoint×List GridPoint) (rs : Finset RootPair) : Finset RootPair :=
  rs.filter (fun a => a.1∈o.1 ∧ a.2∈o.2)

/-- On every genuine two-layer outcome there is at most one oriented
old chord on any heavy bisector. This is the support assertion needed in
identifying the sum of the ordered probe indicators with occupancy. -/
theorem at_most_one {n r : ℕ} (M : Finset (Site n)) (o : List GridPoint) (image : M.image label=o.toFinset)
    (legal : compatible n (directions r) o.toFinset) (Q : List (Site n)) (matching : (secondGraph r M).IsMatching Q)
    (i : Dir r) (c : ℤ) :
    (hits (o,Q.map label) (pairs n (point (direction r i)) c).toFinset).card≤1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  rintro ⟨a,p⟩ ⟨b,q⟩ ax bx
  obtain ⟨ap,ao,ps⟩:=Finset.mem_filter.mp ax
  obtain ⟨bp,bo,qs⟩:=Finset.mem_filter.mp bx
  obtain ⟨A,am,rfl⟩:=Finset.mem_image.mp (image ▸List.mem_toFinset.mpr ao)
  obtain ⟨B,bm,rfl⟩:=Finset.mem_image.mp (image ▸List.mem_toFinset.mpr bo)
  obtain ⟨P,pm,rfl⟩:=List.mem_map.mp ps
  obtain ⟨Q',qm,rfl⟩:=List.mem_map.mp qs
  have ad:= (ReflectionCount.pair_mem (List.mem_toFinset.mp ap)).2.2
  have bd:= (ReflectionCount.pair_mem (List.mem_toFinset.mp bp)).2.2
  let d:=direction r i
  have pa : intercept d A=intercept d P := by
    have h:=ad.2.1;dsimp [parallel,point,label] at h;unfold intercept;linarith only [h]
  have pb : intercept d B=intercept d Q' := by
    have h:=bd.2.1;dsimp [parallel,point,label] at h;unfold intercept;linarith only [h]
  have eqc : polar d P A=polar d Q' B := by
    have a:=ad.2.2;have b:=bd.2.2
    dsimp [point,label] at a b;unfold polar;dsimp [d];linear_combination a-b
  have dn : d.1≠0 ∨ d.2≠0 := by
    obtain ⟨_,ht,_⟩:=Finset.mem_filter.mp (direction_mem r i)
    unfold forward at ht
    dsimp [d];omega
  have apne : A≠P:=fun e=>ad.1 (congrArg label e.symm)
  have bqne : B≠Q':=fun e=>bd.1 (congrArg label e.symm)
  have same := (equal_axes d P A Q' B dn apne.symm bqne.symm pa.symm pb.symm).mpr eqc
  by_cases e : P=Q'
  · subst Q'
    have ab := coordinates_injective n (ProbeGraph.opposite_unique same)
    subst B;rfl
  · exact (forced_shared_axis M i P A Q' B am bm apne bqne e pa (fun x hx y hy=>comp_line M o image legal i x y hx hy) same
      (matching.2 _ pm _ qm e)).elim

/-- The heavy relation on the actual two-colour square model. -/
def heavyB (r : ℕ) (p q : ProbeGraph.Site) := (dirs r).any (fun d=>decide (parallel d (point p) (point q)))

def vacancy (r : ℕ) (d : GridPoint) (c : ℤ) (o : List GridPoint×List GridPoint) :=
  ThirdLayer.vacancy (heavyB r) (o.1.map site) (o.2.map site) (PaperPattern.Rejection.Pools.axis d c)

theorem pair_character {n r : ℕ} (i : Dir r) (c : ℤ) (p u : GridPoint) (P : p∈squarePoints n) (U : u∈squarePoints n) :
    (p,u)∈pairs n (point (direction r i)) c ↔
    u≠p ∧ ProbeGraph.axisOf (site p) (site u)=PaperPattern.Rejection.Pools.axis (point (direction r i)) c := by
  let d:=direction r i
  let D:=point d
  have dn : d.1≠0 ∨ d.2≠0:=dirs_nonzero (point d) (List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩ : point d∈dirs r)
  constructor
  · intro h
    obtain ⟨_,_,ne,along,pol⟩:=ReflectionCount.pair_mem h
    obtain ⟨x,rfl⟩:=(board_label n _).mp P
    obtain ⟨y,rfl⟩:=(board_label n _).mp U
    have directionEq : intercept d x=intercept d y := by dsimp [parallel,point,label] at along;dsimp [intercept,d];linarith only [along]
    have eq : polar d x y=c := by dsimp [point,label] at pol;dsimp [polar,d];linear_combination pol
    refine ⟨ne,?_⟩
    funext z;apply propext
    change ProbeGraph.axisOf (coordinates x) (coordinates y) z ↔ d.1*z.1+d.2*z.2=c
    rw [axis_equation d x y dn (fun e=>ne (congrArg label e.symm)) directionEq z,eq]
  · rintro ⟨ne,e⟩
    have rev : ProbeGraph.axisOf (site u) (site p)=PaperPattern.Rejection.Pools.axis D c := (ProbeGraph.axis_symmetric ..).trans e
    have al:=normal_align rev
    have mid:=ProbeGraph.midpoint_on_axis (site p) (site u)
    rw [e] at mid
    unfold PaperPattern.Rejection.Pools.axis at mid
    dsimp [ProbeGraph.doubledMid,site] at mid
    exact List.mem_flatMap.mpr ⟨p,P,List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨U,decide_eq_true ⟨ne,al,by dsimp [D,d] at *;linear_combination mid⟩⟩,rfl⟩⟩

private theorem occupied_hits {n r : ℕ} (i : Dir r) (c : ℤ) (o : List GridPoint×List GridPoint)
    (boardS : ∀x∈o.1,x∈squarePoints n) (boardT : ∀x∈o.2,x∈squarePoints n) :
    ThirdLayer.occupied (heavyB r) (o.1.map site) (o.2.map site) (PaperPattern.Rejection.Pools.axis (point (direction r i)) c) ↔
      (hits o (pairs n (point (direction r i)) c).toFinset).Nonempty := by
  rw [ThirdLayer.occupied_iff_chord]
  constructor
  · rintro ⟨a,ha,b,hb,ne,_,ax⟩
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hb
    exact ⟨(p,u),Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((pair_character i c p u (boardS p hp) (boardT u hu)).mpr
      ⟨fun e=>ne (congrArg site e.symm),ax⟩),hp,hu⟩⟩
  · rintro ⟨⟨p,u⟩,h⟩
    obtain ⟨ab,hp,hu⟩:=Finset.mem_filter.mp h
    have inf:=(pair_character i c p u (boardS p hp) (boardT u hu)).mp (List.mem_toFinset.mp ab)
    refine ⟨site p,List.mem_map.mpr ⟨p,hp,rfl⟩,site u,List.mem_map.mpr ⟨u,hu,rfl⟩,
      fun eq=>inf.1 (congrArg point eq.symm),?_,inf.2⟩
    apply List.any_eq_true.mpr
    exact ⟨point (direction r i),List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩,decide_eq_true (normal_align inf.2)⟩

private theorem sum_hits (o : List GridPoint×List GridPoint) (R : Finset RootPair) :
    (∑a∈R,present o a) = ((hits o R).card:ℚ) := by
  classical
  rw [hits,Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl (fun a _=>by by_cases ha : a.1∈o.1 <;> by_cases hb : a.2∈o.2 <;> simp [present,occurs,ha,hb])

theorem atom_vacancy {n r : ℕ} (M : Finset (Site n)) (o : List GridPoint) (image : M.image label=o.toFinset)
    (legal : compatible n (directions r) o.toFinset) (Q : List (Site n)) (matchQ : (secondGraph r M).IsMatching Q)
    (i : Dir r) (c : ℤ) :
    vacancy r (point (direction r i)) c (o,Q.map label)=1-∑a∈(pairs n (point (direction r i)) c).toFinset,present (o,Q.map label) a := by
  have oldB (p) (hp : p∈o) : p∈squarePoints n:=List.mem_toFinset.mp (legal.1 (List.mem_toFinset.mpr hp))
  have newB (p) (hp : p∈Q.map label) : p∈squarePoints n:=by
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp hp;exact (board_label n _).mpr ⟨x,rfl⟩
  have equiv:=occupied_hits i c (o,Q.map label) oldB newB
  have cap:=at_most_one M o image legal Q matchQ i c
  rw [sum_hits]
  unfold vacancy ThirdLayer.vacancy
  split
  · next yes =>
      have positive:=Finset.card_pos.mpr (equiv.mp yes)
      have eq := Nat.le_antisymm cap positive
      simp [eq]
  · next no =>
      have emp:= Finset.not_nonempty_iff_eq_empty.mp (fun h=>no (equiv.mpr h));simp [emp]

/-- Exact finite formula for the vacant bisector in the *same* joint law
that supplies all two-colour marginals; applies to every integer intercept. -/
theorem joint_vacancy {n : ℕ} (w : Window n) (hn : 1≤n) (L : FiniteLaw GridPoint) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n)
    (support : ∀o∈L.outcomes,gridOK n (dirs (R n)) o=true) (i : Dir (R n)) (c : ℤ) :
    let P:=joint w hn L H σ hp lo hi
    let d:=point (direction (R n) i)
    P.average (vacancy (R n) d c)=1-∑a∈(pairs n d c).toFinset,P.average (fun o=>present o a) := by
  classical
  let P:=joint w hn L H σ hp lo hi
  let d:=point (direction (R n) i)
  let A:=(pairs n d c).toFinset
  have per (k : P.Ω) : vacancy (R n) d c (P.outcome k)=1-∑a∈A,present (P.outcome k) a := by
    let o:=L.outcomes.get k.1
    let M:=oldSites n o
    let ys:=(layer w hn M H σ hp lo hi).outcome k.2
    have good:= (PaperPattern.as_ok n (dirs (R n)) o).mpr (support _ (List.get_mem ..))
    have image :=old_sites_image o (fun x h=>List.mem_toFinset.mp (good.1 (List.mem_toFinset.mpr h)))
    exact atom_vacancy M o image good ys (layer_matches w hn M H σ hp lo hi k.2) i c
  change (∑k : P.Ω,P.mass k*vacancy (R n) d c (P.outcome k))=1-∑a∈A,∑k : P.Ω,P.mass k*present (P.outcome k) a
  simp_rw [per]
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,Population.total,Finset.mul_sum]
  congr 1
  exact Finset.sum_comm


private theorem singleton_pin (n : ℕ) (H : ℚ) (p u : GridPoint) (U : u∈board n) (D : List JointPattern.Grid.Dir) :
    pinnedKernel n H (splitLines n {u} (D.map (fun e=>⟨p,e⟩))).1 =
    products (fun e=>if parallel e p u then AllLine.gridKernel n H p e u else 1) (D.map dir) := by
  classical
  induction D with
  | nil => rfl
  | cons e es ih =>
    let l : Line:=⟨p,e⟩
    let tail := es.map (fun a=>(⟨p,a⟩ : Line))
    by_cases par : parallel (dir e) p u
    · have non : (l.carrier n∩{u}).Nonempty:=⟨u,Finset.mem_inter.mpr ⟨mem_carrier.mpr ⟨U,par⟩,Finset.mem_singleton_self _⟩⟩
      have id := Finset.mem_singleton.mp (Finset.mem_inter.mp non.choose_spec).2
      have eq : splitLines n {u} (l::tail)=((l,non.choose)::(splitLines n {u} tail).1,(splitLines n {u} tail).2) := by simp [splitLines,non]
      change pinnedKernel n H (splitLines n {u} (l::tail)).1=_
      rw [eq];simp only [pinnedKernel,List.map_cons,products,if_pos par,id,←ih];rfl
    · have non : ¬(l.carrier n∩{u}).Nonempty:=by
        rintro ⟨v,h⟩
        obtain ⟨a,b⟩:=Finset.mem_inter.mp h
        obtain rfl:=Finset.mem_singleton.mp b
        exact par (mem_carrier.mp a).2
      have eq : splitLines n {u} (l::tail)=((splitLines n {u} tail).1,l::(splitLines n {u} tail).2) := by simp [splitLines,non]
      change pinnedKernel n H (splitLines n {u} (l::tail)).1=_
      rw [eq];simp only [List.map_cons,products,if_neg par,one_mul,←ih];rfl

/-- On a prescribed reflection pair the Section 3 frozen product contains
only the kernel of the chord's own direction, with the new root first. -/
theorem singleton_kernel {r n : ℕ} (rp : 1≤r) (i : Dir r) (c : ℤ) (H : ℚ) {a : RootPair}
    (h : a∈pairs n (point (direction r i)) c) :
    PaperPattern.kernels n H [a.1] [a.2]=SecondAxisClipping.own n H (point (direction r i)) (a.2,a.1) := by
  let d:=point (direction r i)
  let f:=fun e=>if parallel e a.2 a.1 then AllLine.gridKernel n H a.2 e a.1 else 1
  have info:=ReflectionCount.pair_mem h
  have atChord : parallel d a.2 a.1:=info.2.2.2.1
  have hd : d∈dirs r:=List.mem_map.mpr ⟨_,List.get_mem ..,rfl⟩
  let F:=frame rp d hd
  have off (e : GridPoint) (he : e∈free d) : ¬parallel e a.2 a.1 := by
    intro extra
    apply info.2.2.1
    exact line_intersection_unique (F.transverse e he) (by simp [parallel]) atChord (by simp [parallel]) extra
  have flat (D : List GridPoint) (inc : ∀e∈D,e∈free d) : products f D=1 := by
    induction D with
    | nil => rfl
    | cons e es ih =>
      simp only [products,f,if_neg (off e (inc e (.head _))),one_mul]
      exact ih (fun x hx=>inc x (List.mem_cons_of_mem _ hx))
  change pinnedKernel n H (splitLines n [a.1].toFinset ([a.2].flatMap rootLines)).1=_
  simp only [List.toFinset_cons,List.toFinset_nil,Finset.insert_empty,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [show rootLines a.2=([.row,.column,.rising,.falling] : List JointPattern.Grid.Dir).map (fun e=>⟨a.2,e⟩) from rfl,
    singleton_pin n H a.2 a.1 (List.mem_toFinset.mpr info.1)]
  change products f four=_
  rw [divide_direction d f,flat _ (fun _ h=>h),mul_one]
  simp [f,SecondAxisClipping.own,atChord,d] at *


end
end NoFourCircle.MomentVacancy
