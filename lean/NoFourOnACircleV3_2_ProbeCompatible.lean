import NoFourOnACircleV3_2_ProbeKernel
import NoFourOnACircleV3_2_JointSupport

namespace NoFourCircle.MomentVacancy
open ThirdLayer ThirdLayer.LocalProbeLoss ThirdLayer.TwoAxisRoots FirstSource FirstDirections
open JointPattern.Grid JointPattern.Codegree RootTestGeometry SecondGeometry TwoColourPopulation
noncomputable section
attribute [local instance] Classical.propDecidable

def markSet (I : List ThirdLayer.Site) : Finset GridPoint := (I.map point).toFinset

/-- Any cross-heavy chord on a prescribed axis already forces its
occupancy. Excluding such axes is the line-stage hypothesis. -/
def freeAxes (n r : ℕ) (I Q : List ThirdLayer.Site) (A : List ThirdLayer.Axis) : Prop :=
  ∀v∈markSet Q,∀u∈markSet I,JointPattern.Grid.heavy n (directions r) v u→ProbeGraph.axisOf (site v) (site u)∉A

private theorem fresh (r : ℕ) (I Q : List ThirdLayer.Site) (g : Chord)
    (off : ¬nearPins (inventory r).toFinset (I.toFinset∪Q.toFinset) g)
    (x : GridPoint) (hx : x∈markSet I∪markSet Q) (b : Bool) :
    x≠point (endpoint b g) ∧ ∀d∈directions r,¬parallel d x (point (endpoint b g)) := by
  have pre : ∃t∈I.toFinset∪Q.toFinset,point t=x := by
    rcases Finset.mem_union.mp hx with hi|hq
    · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hi)
      exact ⟨t,Finset.mem_union_left _ (List.mem_toFinset.mpr ht),rfl⟩
    · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hq)
      exact ⟨t,Finset.mem_union_right _ (List.mem_toFinset.mpr ht),rfl⟩
  obtain ⟨t,ht,rfl⟩:=pre
  obtain ⟨ne,dir⟩:=detached r _ _ off b t ht
  exact ⟨fun h=>ne (point_inj h),fun d hd=>dir d (List.mem_toFinset.mp hd)⟩

private theorem matching_insert {n r : ℕ} {J : Finset GridPoint} (Jok : compatible n (directions r) J)
    (x : GridPoint) (boardX : x∈board n) (safe : ∀t∈J,∀d∈directions r,¬parallel d t x) :
    compatible n (directions r) (insert x J) := by
  refine ⟨Finset.insert_subset boardX Jok.1,?_⟩
  intro p hp q hq ne h
  obtain ⟨_,d,hd,par⟩:=h
  rcases Finset.mem_insert.mp hp with rfl|ip <;> rcases Finset.mem_insert.mp hq with rfl|iq
  · exact ne rfl
  · exact no_align_both (safe _ iq _ hd) par
  · exact safe _ ip _ hd par
  · exact Jok.2 _ ip _ iq ne ⟨Jok.1 ip,d,hd,par⟩

theorem regular_extension {n r : ℕ} (I Q : List ThirdLayer.Site) (A : List ThirdLayer.Axis) (a : ThirdLayer.Axis)
    (g : Chord) (apart : g.1≠g.2) (uBoard : point g.1∈board n) (vBoard : point g.2∈board n)
    (find : ProbeGraph.axisOf g.1 g.2=a) (newAxis : a∉A)
    (old : PaperCompatible n r (markSet I) (markSet Q)) (free : freeAxes n r I Q (a::A))
    (off : ¬nearPins (inventory r).toFinset (I.toFinset∪Q.toFinset) g) :
    PaperCompatible n r (markSet (g.1::I)) (markSet (g.2::Q)) ∧ freeAxes n r (g.1::I) (g.2::Q) A ∧
    g.1∉I ∧ g.2∉Q := by
  let ax:=fun v u=>ProbeGraph.axisOf (site v) (site u)
  have rev : ax (point g.2) (point g.1)=a := (ProbeGraph.axis_symmetric ..).trans find
  have inv (p) (hp : p∈insert (point g.2) (markSet Q)) (u) (hu : u∈insert (point g.1) (markSet I))
      (h : JointPattern.Grid.heavy n (directions r) p u) :
      (p=point g.2 ∧ u=point g.1) ∨ (p∈markSet Q ∧ u∈markSet I) := by
    obtain ⟨_,d,hd,par⟩:=h
    rcases Finset.mem_insert.mp hp with rfl|ip <;> rcases Finset.mem_insert.mp hu with rfl|iu
    · exact Or.inl ⟨rfl,rfl⟩
    · exact (no_align_both ((fresh _ _ _ _ off u (Finset.mem_union_left _ iu) true).2 d hd) par).elim
    · exact ((fresh _ _ _ _ off p (Finset.mem_union_right _ ip) false).2 d hd par).elim
    · exact Or.inr ⟨ip,iu⟩
  have ieq : markSet (g.1::I)=insert (point g.1) (markSet I):=by simp [markSet]
  have qeq : markSet (g.2::Q)=insert (point g.2) (markSet Q):=by simp [markSet]
  have compat : PaperCompatible n r (markSet (g.1::I)) (markSet (g.2::Q)) := by
    rw [ieq,qeq]
    refine ⟨Finset.disjoint_left.mpr ?_,matching_insert old.2.1 _ uBoard (fun t ht=> (fresh _ _ _ _ off t (Finset.mem_union_left _ ht) false).2),
      matching_insert old.2.2.1 _ vBoard (fun t ht=> (fresh _ _ _ _ off t (Finset.mem_union_right _ ht) true).2),?_⟩
    · intro x ho hq
      rcases Finset.mem_insert.mp ho with eq|oi <;> rcases Finset.mem_insert.mp hq with ei|qi
      · exact apart (point_inj (eq.symm.trans ei))
      · exact (fresh _ _ _ _ off x (Finset.mem_union_right _ qi) false).1 eq
      · exact (fresh _ _ _ _ off x (Finset.mem_union_left _ oi) true).1 ei
      · exact Finset.disjoint_left.mp old.1 oi qi
    · intro p hp u hu q hq v hv h1 h2 eq
      rcases inv p hp u hu h1 with ⟨rfl,rfl⟩|⟨po,uo⟩ <;> rcases inv q hq v hv h2 with ⟨rfl,rfl⟩|⟨qo,vo⟩
      · exact ⟨rfl,rfl⟩
      · exact (free _ qo _ vo h2 (List.mem_cons.mpr (Or.inl (eq.symm.trans rev)))).elim
      · exact (free _ po _ uo h1 (List.mem_cons.mpr (Or.inl (eq.trans rev)))).elim
      · exact old.2.2.2 _ po _ uo _ qo _ vo h1 h2 eq
  refine ⟨compat,?_,?_,?_⟩
  · intro p hp u hu h add
    rcases inv _ (qeq ▸hp) _ (ieq ▸hu) h with ⟨rfl,rfl⟩|⟨po,uo⟩
    · exact newAxis (rev ▸add)
    · exact free _ po _ uo h (.tail _ add)
  · intro m;exact (detached _ _ _ off false g.1 (Finset.mem_union_left _ (List.mem_toFinset.mpr m))).1 rfl
  · intro m;exact (detached _ _ _ off true g.2 (Finset.mem_union_right _ (List.mem_toFinset.mpr m))).1 rfl

end
end NoFourCircle.MomentVacancy
