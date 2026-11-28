import NoFourOnACircleV3_2_ConcreteRecords
/-! # Shared-axis idempotence in the Section 3 leading polynomial -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph
open RootTestGeometry JointPattern.Grid PaperScale SecondGeometry FirstDirections RowConditional SecondGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev LawValue := Finset ThirdLayer.Site→Finset ThirdLayer.Site→ℚ
def afterChord (L : LawValue) (e : Chord) : LawValue := fun I Q=>L (insert e.1 I) (insert e.2 Q)

private theorem left_read (P Q : Poly) (L : LawValue) :
    predicted (times P Q) L=(P.map (fun x=>x.coeff*predicted Q (fun I J=>L (x.first∪I) (x.second∪J)))).sum := by
  have one (x : Monomial) (Y : Poly) :
      predicted (Y.map (mulMon x)) L=x.coeff*predicted Y (fun I J=>L (x.first∪I) (x.second∪J)) := by
    induction Y with
    | nil => simp [predicted]
    | cons y ys ih => simp only [predicted,List.map_cons,List.sum_cons] at ih ⊢;rw [ih];unfold mulMon;ring
  induction P with
  | nil => simp [times,predicted]
  | cons x xs ih =>
    change predicted (Q.map (mulMon x)++times xs Q) L=_
    rw [show ∀U V : Poly,predicted (U++V) L=predicted U L+predicted V L by intro U V;simp [predicted],one,ih]
    rfl

/-- Reading a vacancy against an arbitrary signed cylinder law first
reads the continuation, then subtracts its reading with each old chord. -/
theorem vacancy_read (board : Finset ThirdLayer.Site) (hb : ThirdLayer.Site→ThirdLayer.Site→Bool)
    (a : Axis) (P : Poly) (L : LawValue) :
    predicted (times (vacancyPoly board hb a) P) L=predicted P L-
      ∑e∈reflectedPairs board hb a,predicted P (afterChord L e) := by
  rw [left_read]
  simp only [vacancyPoly,mon,neg,occupancyPoly,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,
    Finset.empty_union,one_mul,List.map_map,Function.comp_def,neg_mul,Finset.singleton_union]
  rw [←List.sum_toFinset _ (reflectedPairs board hb a).nodup_toList,Finset.toList_toFinset]
  simp [sub_eq_add_neg]
  rfl

theorem distinct_forbidden {n : ℕ} (a : Axis) (e f : Chord)
    (he : e∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a)
    (hf : f∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a)
    (ne : e≠f) (I Q : Finset ThirdLayer.Site) :
    ¬QueryCompatible n (insert e.1 (insert f.1 I)) (insert e.2 (insert f.2 Q)) := by
  intro ok
  let A:=(insert e.1 (insert f.1 I)).image point
  let B:=(insert e.2 (insert f.2 Q)).image point
  have ea : point e.1∈A := by simp [A]
  have eb : point e.2∈B := by simp [B]
  have fa : point f.1∈A := by simp [A]
  have fb : point f.2∈B := by simp [B]
  have edge (g : Chord) (hg : g∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a) (inB : point g.2∈B) :
      JointPattern.Grid.heavy n (directions (R n)) (point g.2) (point g.1) := by
    obtain ⟨d,hd,par⟩:=List.any_eq_true.mp ((mem_pairs _ _ _ _).1 hg).2.2.2.1
    refine ⟨ok.2.2.1.1 inB,d,List.mem_toFinset.mpr hd,?_⟩
    have val:=of_decide_eq_true par
    unfold parallel at val ⊢
    linarith only [val]
  have eq : ProbeGraph.axisOf e.2 e.1=ProbeGraph.axisOf f.2 f.1 :=
    (ProbeGraph.axis_symmetric ..).trans (((mem_pairs _ _ _ _).1 he).2.2.2.2.trans
      (((mem_pairs _ _ _ _).1 hf).2.2.2.2.symm.trans (ProbeGraph.axis_symmetric ..)))
  have id:=ok.2.2.2 _ eb _ ea _ fb _ fa (edge e he eb) (edge f hf fb) eq
  exact ne (Prod.ext (point_inj id.2) (point_inj id.1))

private theorem probed_vacancy {n : ℕ} (α β H : ℚ) (a : Axis) (P : Poly) (e : Chord)
    (he : e∈reflectedPairs (grid n) (MomentVacancy.heavyB (R n)) a) :
    let L:=leading n α β H
    predicted (times (vacancyPoly (grid n) (MomentVacancy.heavyB (R n)) a) P) (afterChord L e)=0 := by
  intro L
  rw [vacancy_read,Finset.sum_eq_single e]
  · have eq : afterChord (afterChord L e) e=afterChord L e := by funext I Q;simp [afterChord]
    rw [eq,sub_self]
  · intro f hf ne
    have eq (I Q : Finset ThirdLayer.Site) : afterChord (afterChord L e) f I Q=0 := by
      unfold afterChord
      exact if_neg (distinct_forbidden a e f he hf ne.symm I Q)
    simp [predicted,eq]
  · intro no;exact (no he).elim

/-- Double testing the shared vacancy is exactly single testing even
after replacing all cylinders by Section 3's leading expression.
The continuation is arbitrary and may itself contain signed tests. -/
theorem shared_vacancy_leading (n : ℕ) (α β H : ℚ) (a : Axis) (P : Poly) :
    let V:=vacancyPoly (grid n) (MomentVacancy.heavyB (R n)) a
    let L:=leading n α β H
    predicted (times V (times V P)) L=predicted (times V P) L := by
  intro V L
  rw [vacancy_read,Finset.sum_eq_zero (fun e he=>probed_vacancy α β H a P e he),sub_zero]

end
end NoFourCircle.ThirdLayer.PopulationTransfer
