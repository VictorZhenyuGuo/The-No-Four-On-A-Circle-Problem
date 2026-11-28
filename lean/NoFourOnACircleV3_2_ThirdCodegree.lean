import NoFourOnACircleV3_2_ThirdIncidence
namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph FirstSource SecondGeometry PaperPattern.Rejection
open JointPattern.Grid JointPattern.Codegree JointPattern.SharedAxes RootTestGeometry
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

private theorem two_lines {n r} {i j : Dir r} {x y : Site n} (ne : i≠j)
    (hi : FirstLineGraph.intercept (direction r i) x=FirstLineGraph.intercept (direction r i) y)
    (hj : FirstLineGraph.intercept (direction r j) x=FirstLineGraph.intercept (direction r j) y) : x=y := by
  apply coordinates_injective n
  have det:=sub_ne_zero.mpr (FirstDirections.different r i j ne)
  unfold FirstLineGraph.intercept at hi hj
  have X : ((direction r i).1*(direction r j).2-(direction r i).2*(direction r j).1)*((coordinates x).1-(coordinates y).1)=0:=by
    linear_combination (direction r j).1*hi-(direction r i).1*hj
  have Y : ((direction r i).1*(direction r j).2-(direction r i).2*(direction r j).1)*((coordinates x).2-(coordinates y).2)=0:=by
    linear_combination (direction r j).2*hi-(direction r i).2*hj
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp X).resolve_left det)) (sub_eq_zero.mp ((mul_eq_zero.mp Y).resolve_left det))

private theorem line_axis {n r} (old : Bool→Finset (Site n)) (i j : Dir r) (a b : ℤ) (U : Finset (Site n))
    (p : Site n) (mem : p∈U) (line : ∀x∈U,touches old x (.line i a)) (ax : ∀x∈U,touches old x (.axis j b)) :
    ∃k∈Pools.resources (directions r) r n,U.card≤count n ((oldBoth old).image label) k := by
  let L:=Pools.line n (point (direction r i)) a
  let A:=axisOfLabel j b
  have first : L∈Pools.lines (directions r) r n:=by
    dsimp [L];rw [←(touches_line old p i a).mp (line p mem)]
    exact Pools.line_in _ (dir_mem i) (small_dir (dir_mem i)) (board_site p)
  have mb:=(axis_facts old p j b (ax p mem)).1
  refine ⟨.lineAxis L A,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(L,A),Finset.mem_product.mpr ⟨first,mb⟩,rfl⟩),?_⟩
  apply Finset.card_le_card_of_injOn FirstSource.label _ label_inj.injOn
  intro x hx
  have af:=axis_facts old x j b (ax x hx)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨board_site x,(touches_line old x i a).mp (line x hx)⟩,af.2.1⟩,af.2.2⟩

private theorem axis_axis {n r} (old : Bool→Finset (Site n)) (i j : Dir r) (a b : ℤ) (U : Finset (Site n))
    (p : Site n) (mem : p∈U) (ne : Resource.axis (n:=n) i a≠Resource.axis j b)
    (l : ∀x∈U,touches old x (.axis i a)) (q : ∀x∈U,touches old x (.axis j b)) :
    ∃k∈Pools.resources (directions r) r n,U.card≤count n ((oldBoth old).image label) k := by
  let A:=axisOfLabel i a;let B:=axisOfLabel j b
  have ha:=axis_facts old p i a (l p mem)
  have hb:=axis_facts old p j b (q p mem)
  have ab : A≠B:=by
    intro eq
    obtain ⟨t,u,hu,ua⟩:=(touches_axis old p i a).mp (l p mem)
    obtain ⟨s,v,hv,vb⟩:=(touches_axis old p j b).mp (q p mem)
    have us:=partner_spec hu;have vs:=partner_spec hv
    have ae : ProbeGraph.axisOf (coordinates p) (coordinates u)=A := by
      funext z;apply propext;rw [axis_equation _ p u (nz_dir (dir_mem i)) us.2.1.symm us.2.2.symm,ua];rfl
    have be : ProbeGraph.axisOf (coordinates p) (coordinates v)=B := by
      funext z;apply propext;rw [axis_equation _ p v (nz_dir (dir_mem j)) vs.2.1.symm vs.2.2.symm,vb];rfl
    have uv:=coordinates_injective n (ProbeGraph.opposite_unique (ae.trans (eq.trans be.symm)))
    subst v
    by_cases ij:i=j
    · subst j;exact ne (congrArg (Resource.axis i) (ua.symm.trans vb))
    · exact us.2.1 (two_lines ij us.2.2 vs.2.2)
  refine ⟨.twoAxes A B,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(A,B),Finset.mem_offDiag.mpr ⟨ha.1,hb.1,ab⟩,rfl⟩),?_⟩
  apply Finset.card_le_card_of_injOn FirstSource.label _ label_inj.injOn
  intro x hx
  have facts:=axis_facts old x i a (l x hx)
  have factb:=axis_facts old x j b (q x hx)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨board_site x,facts.2.1,factb.2.1⟩,Finset.union_subset facts.2.2 factb.2.2⟩

private theorem covered {n r} (old : Bool→Finset (Site n)) (U : Finset (Site n)) (p q : Site n) (hp : p∈U) (hq : q∈U)
    (pq : p≠q) (v w : Resource n r) (ne : v≠w) (hv : ∀x∈U,touches old x v) (hw : ∀x∈U,touches old x w) :
    ∃k∈Pools.resources (directions r) r n,U.card≤count n ((oldBoth old).image label) k := by
  have no (d : Dir r) t (z : Site n) (f : ∀x∈U,touches old x (.privateAxis d t z)) :=
    pq ((touches_private old p z d t (f p hp)).trans (touches_private old q z d t (f q hq)).symm)
  cases v with
  | privateAxis d t z => exact (no d t z hv).elim
  | line i a =>
    cases w with
    | privateAxis d t z => exact (no d t z hw).elim
    | axis j b => exact line_axis old i j a b U p hp hv hw
    | line j b =>
      have hA (x) (hx : x∈U):= (touches_line old x i a).mp (hv x hx)
      have hB (x) (hx : x∈U):= (touches_line old x j b).mp (hw x hx)
      by_cases h:i=j
      · subst j;exact (ne (congrArg (Resource.line i) ((hA p hp).symm.trans (hB p hp)))).elim
      · exact (pq (two_lines h ((hA p hp).trans (hA q hq).symm) ((hB p hp).trans (hB q hq).symm))).elim
  | axis i a =>
    cases w with
    | privateAxis d t z => exact (no d t z hw).elim
    | line j b => exact line_axis old j i b a U p hp hw hv
    | axis j b => exact axis_axis old i j a b U p hp ne hv hw

theorem failed_codegree {n r} (old : Bool→Finset (Site n)) (hn : 1≤n)
    (bad : ¬(ThirdGraph.graph r old).CodegreeCap ⌊(n:ℝ)^(1/10:ℝ)⌋₊) :
    ∃k∈Pools.resources (directions r) r n,(n:ℝ)^(1/10:ℝ)<count n ((oldBoth old).image label) k := by
  let G:=ThirdGraph.graph r old
  unfold FiniteTypedHypergraph.CodegreeCap at bad;push_neg at bad
  obtain ⟨v,w,ne,large⟩:=bad
  let U:=Finset.univ.filter (fun p : Site n=>v∈G.verticesOf p ∧ w∈G.verticesOf p)
  have card : G.codegree v w=U.card:=by
    unfold FiniteTypedHypergraph.codegree
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1;ext x;simp [U]
  have hh : ⌊(n:ℝ)^(1/10:ℝ)⌋₊<U.card:=card ▸large
  have floor : 1≤⌊(n:ℝ)^(1/10:ℝ)⌋₊:=Nat.le_floor (by norm_num only [Nat.cast_one];exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  obtain ⟨p,hp,q,hq,pq⟩:=Finset.one_lt_card.mp (floor.trans_lt hh)
  let val:=fun v : G.Vertex=>((vertexCode old).symm v).val
  obtain ⟨k,hk,count⟩:=covered old U p q hp hq pq (val v) (val w)
    (fun h=>ne ((vertexCode old).symm.injective (Subtype.ext h)))
    (fun x hx=>(incident old v x).mp (Finset.mem_filter.mp hx).2.1)
    (fun x hx=>(incident old w x).mp (Finset.mem_filter.mp hx).2.2)
  exact ⟨k,hk,Nat.lt_of_floor_lt (hh.trans_le count)⟩

end
end NoFourCircle.ThirdGraph
