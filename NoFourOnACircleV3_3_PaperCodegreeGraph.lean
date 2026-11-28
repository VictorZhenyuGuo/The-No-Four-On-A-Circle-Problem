import NoFourOnACircleV3_3_PaperCodegreeMoments
import NoFourOnACircleV3_2_GeometricChecks

namespace NoFourCircle.PaperCodegree
open JointPattern JointPattern.Codegree JointPattern.Grid
open PaperPattern.Rejection RootTestGeometry SecondGeometry FirstSource Filter
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

/-- Geometric vertices, with an arbitrary family of private vertices.
Equal geometric lines/axes are the same vertex. -/
inductive Vertex (n R : ℕ) (η : Type*) where
  | line : {L : Finset GridPoint // L ∈ Pools.lines (directions R) R n} → Vertex n R η
  | axis : {a : ProbeGraph.Axis // a ∈ Pools.axes (directions R) R n} → Vertex n R η
  | privateVertex : η → Vertex n R η

/-- Every heavy chord to every point of A introduces its bisector.
There is no one-partner or matching assumption on A. -/
def incident {n R : ℕ} {η : Type*} (owner : η → GridPoint) (A : Finset GridPoint)
    (p : GridPoint) : Vertex n R η → Prop
  | .line L => p ∈ L.val
  | .axis a => ∃ u ∈ A, u ∈ board n ∧ u ≠ p ∧
      (∃ d ∈ directions R, parallel d p u) ∧ ProbeGraph.axisOf (site p) (site u) = a.val
  | .privateVertex z => p = owner z

def codegree {n R : ℕ} {η : Type*} (owner : η → GridPoint) (A : Finset GridPoint)
    (v w : Vertex n R η) : ℕ :=
  ((board n).filter (fun p => incident owner A p v ∧ incident owner A p w)).card

def CodegreeCap {n R : ℕ} {η : Type*} (owner : η → GridPoint) (A : Finset GridPoint)
    (bound : ℕ) : Prop := ∀ v w : Vertex n R η, v ≠ w → codegree owner A v w ≤ bound

private theorem directions_different {R : ℕ} {d e : GridPoint}
    (hd : d ∈ directions R) (he : e ∈ directions R) (ne : d ≠ e) :
    d.x*e.y-d.y*e.x ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  apply sub_ne_zero.mpr
  exact FirstDirections.nonparallel (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb)
    (fun h => ne (congrArg point h))

private theorem line_intersection {n R : ℕ}
    (L K : {L : Finset GridPoint // L ∈ Pools.lines (directions R) R n})
    (ne : L ≠ K) {p q : GridPoint} (pl : p ∈ L.val) (pk : p ∈ K.val)
    (ql : q ∈ L.val) (qk : q ∈ K.val) : p = q := by
  obtain ⟨⟨d,a⟩,hd,ld⟩ := Finset.mem_image.mp L.property
  obtain ⟨⟨e,b⟩,he,ke⟩ := Finset.mem_image.mp K.property
  have hd' := (Finset.mem_product.mp hd).1
  have he' := (Finset.mem_product.mp he).1
  rw [←ld] at pl ql
  rw [←ke] at pk qk
  have pd := (Finset.mem_filter.mp pl).2
  have qd := (Finset.mem_filter.mp ql).2
  have pe := (Finset.mem_filter.mp pk).2
  have qe := (Finset.mem_filter.mp qk).2
  by_cases eq : d = e
  · subst e
    have ab : a = b := pd.symm.trans pe
    exact (ne (Subtype.ext (ld.symm.trans (ab ▸ ke)))).elim
  · apply line_intersection_unique (directions_different hd' he' eq)
      (p:=p) (q:=p) (x:=p) (y:=q)
    · unfold parallel; ring
    · unfold parallel Pools.intercept at *; linarith only [pd, qd]
    · unfold parallel; ring
    · unfold parallel Pools.intercept at *; linarith only [pe, qe]

private theorem axis_facts {n R : ℕ} {η : Type*} (owner : η → GridPoint)
    (A : Finset GridPoint) (p : GridPoint)
    (a : {a : ProbeGraph.Axis // a ∈ Pools.axes (directions R) R n})
    (h : incident owner A p (.axis a)) :
    (mirror n a.val p).Nonempty ∧ mirror n a.val p ⊆ A := by
  obtain ⟨u,hu,ub,un,_,eq⟩ := h
  have um : u ∈ mirror n a.val p := mirror_mem.mpr ⟨ub,un,eq⟩
  refine ⟨⟨u,um⟩,?_⟩
  intro z hz
  rw [Finset.card_le_one_iff.mp (mirror_one ..) hz um]
  exact hu

/-- Every large codegree of the full paper graph is covered by the finite
pool used for the forty-witness estimates. Private vertices are harmless. -/
theorem failed_graph_covered {n R : ℕ} {η : Type*} (hn : 1 ≤ n)
    (owner : η → GridPoint) (A : Finset GridPoint)
    (bad : ¬CodegreeCap (n:=n) (R:=R) owner A ⌊(n : ℝ)^(1/10 : ℝ)⌋₊) :
    ∃ r ∈ Pools.resources (directions R) R n, (n : ℝ)^(1/10 : ℝ) < count n A r := by
  unfold CodegreeCap at bad
  push_neg at bad
  obtain ⟨v,w,ne,large⟩ := bad
  let U := (board n).filter (fun p => incident owner A p v ∧ incident owner A p w)
  change ⌊(n : ℝ)^(1/10 : ℝ)⌋₊ < U.card at large
  have one : 1 ≤ ⌊(n : ℝ)^(1/10 : ℝ)⌋₊ := Nat.le_floor (by
    norm_num only [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (one.trans_lt large)
  have facts (x) (hx : x ∈ U) := Finset.mem_filter.mp hx
  have noPrivate (z : η) (side : ∀ x ∈ U, x = owner z) : False :=
    pq ((side p hp).trans (side q hq).symm)
  have lineAxis (L : {L : Finset GridPoint // L ∈ Pools.lines (directions R) R n})
      (a : {a : ProbeGraph.Axis // a ∈ Pools.axes (directions R) R n})
      (lines : ∀ x ∈ U, x ∈ L.val) (axes : ∀ x ∈ U, incident owner A x (.axis a)) :
      ∃ r ∈ Pools.resources (directions R) R n, (n : ℝ)^(1/10 : ℝ) < count n A r := by
    refine ⟨.lineAxis L.val a.val,Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(L.val,a.val),Finset.mem_product.mpr ⟨L.property,a.property⟩,rfl⟩),?_⟩
    have sub : U ⊆ active (oneRoots n L.val a.val) (mirror n a.val) A := by
      intro x hx
      have f := axis_facts owner A x a (axes x hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨lines x hx,f.1⟩,f.2⟩
    exact Nat.lt_of_floor_lt (large.trans_le (Finset.card_le_card sub))
  cases v with
  | privateVertex z => exact (noPrivate z (fun x hx => (facts x hx).2.1)).elim
  | line L =>
    cases w with
    | privateVertex z => exact (noPrivate z (fun x hx => (facts x hx).2.2)).elim
    | line K =>
      exact (pq (line_intersection L K (fun e => ne (congrArg Vertex.line e))
        (facts p hp).2.1 (facts p hp).2.2 (facts q hq).2.1 (facts q hq).2.2)).elim
    | axis a => exact lineAxis L a (fun x hx => (facts x hx).2.1) (fun x hx => (facts x hx).2.2)
  | axis a =>
    cases w with
    | privateVertex z => exact (noPrivate z (fun x hx => (facts x hx).2.2)).elim
    | line L => exact lineAxis L a (fun x hx => (facts x hx).2.2) (fun x hx => (facts x hx).2.1)
    | axis b =>
      have ab : a.val ≠ b.val := fun eq => ne (congrArg Vertex.axis (Subtype.ext eq))
      refine ⟨.twoAxes a.val b.val,Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(a.val,b.val),Finset.mem_offDiag.mpr ⟨a.property,b.property,ab⟩,rfl⟩),?_⟩
      have sub : U ⊆ active (twoRoots n a.val b.val) (fun x => mirror n a.val x ∪ mirror n b.val x) A := by
        intro x hx
        have fa := axis_facts owner A x a (facts x hx).2.1
        have fb := axis_facts owner A x b (facts x hx).2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(facts x hx).1,fa.1,fb.1⟩,
          Finset.union_subset fa.2 fb.2⟩
      exact Nat.lt_of_floor_lt (large.trans_le (Finset.card_le_card sub))

end
end NoFourCircle.PaperCodegree
