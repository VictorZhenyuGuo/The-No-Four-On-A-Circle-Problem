import NoFourOnACircleV3_2_GeometryCoverage

/-! # Clean record geometry specified only by the supporting lines and positive demands -/
namespace NoFourCircle.FrozenLine.Local
open RootTestGeometry FirstSource TwoColourPopulation PaperScale RegularDensity ThirdLayer.PopulationTransfer ThirdLayer.LineExceptions
open ThirdLayer SecondGeometry JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

structure CleanDemands {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) : Prop where
  distinctLines : ∀i j,i≠j→transverse r i j ∨ ¬parallel (r i).d (r i).p (r j).p
  freeIntersections : ∀i j,i≠j→∀x∈supp r i,x∈supp r j→loc x∉desired r
  positiveMarks : ¬obstruction r (prescribedEntry r)

private theorem nonzero {d : GridPoint} (nz : d.x≠0∨d.y≠0) : loc d≠(0,0) :=
  fun h=>nz.elim (fun x=>x (congrArg Prod.fst h)) (fun y=>y (congrArg Prod.snd h))

private theorem swap_det {u v : ThirdLayer.Site} (h : det u v=0) : det v u=0:=by
  unfold det at *;linear_combination -h

private theorem axis_det {u v : ThirdLayer.Site} (z : det u v=0) : aligned u (0,0) v=true:=by
  unfold det at z;apply decide_eq_true;dsimp;linarith only [z]

private theorem det_axis {u v : ThirdLayer.Site} (h : aligned u (0,0) v=true) : det u v=0:=by
  have eq:=of_decide_eq_true h;unfold det;dsimp at eq;linarith only [eq]

private theorem selected_on {n} {s : Demand n} {u : Entry s} {p} (h : p∈members u) : p∈line n s.d s.p:=by
  have one {v : Option (line n s.d s.p)} (h : p∈points v) : p∈line n s.d s.p:=by obtain ⟨t,_,rfl⟩:=List.mem_map.mp h;exact t.property
  exact (List.mem_append.mp h).elim one one

private theorem owner {ι : Type*} [Fintype ι] {n} {r : ι→Demand n} (C : CleanDemands r) {i y}
    (on : y∈supp r i) (pin : loc y∈desired r) : y∈members (prescribedEntry r i):=by
  obtain ⟨j,z,extent,eq⟩:=(needed_iff r (prescribedEntry r) _).mp pin
  have zy : z=y:=congrArg point eq
  subst z
  by_cases ij : i=j
  · exact ij ▸extent
  · exact (C.freeIntersections i j ij y on (selected_on extent) pin).elim

private theorem unoriented {n} (r : Demand n) (x y : GridPoint) (xy : x≠y)
    (h : x∈members (prescribedEntry (fun _ : Unit=>r) ())) (g : y∈members (prescribedEntry (fun _ : Unit=>r) ())) :
    ∃b∈points r.second,∃a∈points r.first,ProbeGraph.axisOf (loc x) (loc y)=ProbeGraph.axisOf (loc b) (loc a) := by
  have uniq (v : Option (line n r.d r.p)) (hx : x∈points v) (hy : y∈points v) : x=y:=by
    cases v with
    | none=>simp [points] at hx
    | some w=>simp [points] at hx hy;exact hx.trans hy.symm
  rcases List.mem_append.mp h with hx|hx <;> rcases List.mem_append.mp g with hy|hy
  · exact (xy (uniq _ hx hy)).elim
  · exact ⟨y,hy,x,hx,ProbeGraph.axis_symmetric ..⟩
  · exact ⟨x,hx,y,hy,rfl⟩
  · exact (xy (uniq _ hx hy)).elim

/-- Absence of duplicate supporting lines, frozen points at crossings, and
initially prescribed extra geometric incidences implies all nonidentity
conditions for the subsequent signed expansion. -/
theorem from_demands {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (nz : ∀k,(r k).d.x≠0 ∨ (r k).d.y≠0)
    (C : CleanDemands r) : Clean r nz:=by
  have heading {d : GridPoint} (hd : d∈directions (R n)) : loc d≠(0,0):=nonzero (dirs_nonzero d (List.mem_toFinset.mp hd))
  have along {i} {x} (h : x∈supp r i) : aligned (loc (r i).d) (loc (r i).p) (loc x)=true :=(List.mem_filter.mp (List.mem_toFinset.mp h)).2
  refine ⟨?_,C.freeIntersections,?_,?_,?_,?_⟩
  · intro i j ij
    by_cases tr : transverse r i j
    · exact Or.inl tr
    · right;apply Finset.disjoint_left.mpr;intro x ix jx
      have hd : det (loc (r i).d) (loc (r j).d)=0:=not_ne_iff.mp tr
      have a:=of_decide_eq_true (along ix);have b:=of_decide_eq_true (turn (nonzero (nz j)) (swap_det hd) (along jx))
      apply (C.distinctLines i j ij).resolve_left tr
      unfold parallel
      change (r i).d.x*(x.y-(r i).p.y)=(r i).d.y*(x.x-(r i).p.x) at a
      change (r i).d.x*(x.y-(r j).p.y)=(r i).d.y*(x.x-(r j).p.x) at b
      linarith only [a,b]
  · intro i j ij d hd
    by_cases h : det (loc (r i).d) (loc d)≠0
    · exact Or.inl h
    right
    by_cases g : det (loc (r j).d) (loc d)≠0
    · exact Or.inl g
    right
    have li:=swap_det (not_ne_iff.mp h);have lj:=swap_det (not_ne_iff.mp g)
    have ijdet : det (loc (r i).d) (loc (r j).d)=0 :=det_axis (turn (heading hd) li (axis_det lj))
    have off:=(C.distinctLines i j ij).resolve_left (fun nos=>nos ijdet)
    apply Bool.eq_false_iff.mpr
    intro eq
    exact off (of_decide_eq_true (turn (heading hd) li eq))
  · intro i j ij y oy pin d hd
    by_cases h : det (loc (r i).d) (loc d)≠0
    · exact Or.inl h
    right;apply Bool.eq_false_iff.mpr
    intro hit
    have al:=turn (heading hd) (swap_det (not_ne_iff.mp h)) hit
    have board:=(List.mem_filter.mp (List.mem_toFinset.mp oy)).1
    exact C.freeIntersections i j ij y (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨board,al⟩)) oy pin
  · intro i j ij x ix y jy xp yp e
    exact C.positiveMarks (Or.inr (Or.inl ⟨i,j,ij,x,owner C ix xp,y,owner C jy yp,e⟩))
  · intro i j ij x sup pin inj ax
    have a := owner C (i:=i) (y:=x (false,false)) (sup (false,false)) (pin _)
    have b := owner C (i:=i) (y:=x (false,true)) (sup (false,true)) (pin _)
    have c := owner C (i:=j) (y:=x (true,false)) (sup (true,false)) (pin _)
    have d := owner C (i:=j) (y:=x (true,true)) (sup (true,true)) (pin _)
    obtain ⟨s,hs,t,ht,eq⟩:=unoriented (r i) _ _ (fun same=>by have e:=inj same;simp at e) a b
    obtain ⟨v,hv,w,hw,eq'⟩:=unoriented (r j) _ _ (fun same=>by have e:=inj same;simp at e) c d
    exact C.positiveMarks (Or.inr (Or.inr ⟨i,j,ij,s,hs,t,ht,v,hv,w,hw,eq.symm.trans (ax.trans eq')⟩))

theorem demand_size {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (rp : 1≤R n) (C : CleanDemands r) :
    (desired r).card=prescribed r :=by
  let e:=prescribedEntry r
  have regular' : regular r e:=by by_contra bad;exact C.positiveMarks (irregular_witness r e rp bad)
  have reg:=regular'
  change _ ∧ _ ∧ PaperCompatible n (R n) _ _ ∧ _ at reg
  change (needed r e).card=_
  rw [needed,Finset.card_image_of_injective _ (fun _ _ (eq : loc _=loc _)=>congrArg point eq),
    Finset.card_union_of_disjoint reg.2.2.1.1,List.toFinset_card_of_nodup reg.1,List.toFinset_card_of_nodup reg.2.1]
  exact dimension r e

theorem diagonal_clean {ι : Type*} [Fintype ι] {n} (r : ι→Demand n) (C : CleanDemands r) :
    ∀i p,(r i).first=some p→(r i).second≠some p:=by
  intro i p f g
  apply C.positiveMarks;left;refine ⟨i,p.val,?_,?_⟩ <;> simp [prescribedEntry,points,f,g]

end
end NoFourCircle.FrozenLine.Local
