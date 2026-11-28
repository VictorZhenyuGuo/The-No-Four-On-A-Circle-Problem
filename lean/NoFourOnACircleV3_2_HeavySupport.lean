import NoFourOnACircleV3_2_ThirdDisjoint

/-! # Heavy lines and heavy-chord bisectors on every third-stage outcome -/
namespace NoFourCircle.ThirdGraph
open ThirdLayer ThirdLayer.SquareReference ThirdLayer.PopulationTransfer ThirdLayer.TwoAxisRoots ThirdLayer.AxisVacancy
open FirstDirections FirstLineGraph SecondGraph FirstSource PaperScale TwoColourPopulation ProbeGraph
noncomputable section
attribute [local instance] Classical.propDecidable

private def sourceUnion {n} (S T : List ThirdLayer.Site) (N : List (FirstLineGraph.Site n)) :=
  S.toFinset∪T.toFinset∪(N.map coordinates).toFinset

private theorem along_join {d p x y : ThirdLayer.Site} (hx : aligned d p x=true) (hy : aligned d p y=true) : aligned d x y=true:=by
  have xeq:=of_decide_eq_true hx
  have yeq:=of_decide_eq_true hy
  apply decide_eq_true;change d.1*(y.2-x.2)=d.2*(y.1-x.1)
  linarith only [xeq,yeq]

private theorem reverse_heavy (m : Model) (x y : ThirdLayer.Site) (h : m.heavy x y=true) : m.heavy y x=true:=by
  obtain ⟨d,hd,on⟩:=List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨d,hd,?_⟩
  exact along_join on (by simp [aligned])

structure Support {c n} (E : Construction c n) (S T : List ThirdLayer.Site) (N : List (FirstLineGraph.Site n)) : Prop where
  old : ThirdLayer.PopulationTransfer.History n (model E) S T
  matching : (physicalGraph S T).IsMatching N
  active : ∀x∈N,x∈activeBase E S T

private theorem new_line {c n} {E : Construction c n} {S T N} (h : Support E S T N)
    {d p x y : ThirdLayer.Site} (dir : d∈(model E).dirs) (nx : x∈N.map coordinates) (ny : y∈N.map coordinates)
    (ax : aligned d p x=true) (ay : aligned d p y=true) : x=y:=by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp nx
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ny
  by_contra eq
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp dir
  change direction (R n) i=d at hi
  have off:=line_disjoint (historyOld S T) i a b (h.matching.2 a ha b hb (fun v=>eq (congrArg coordinates v)))
  rw [hi,along_join ax ay] at off;contradiction

theorem support_line {c n} {E : Construction c n} {S T N} (h : Support E S T N)
    (d p : ThirdLayer.Site) (hd : d∈(model E).dirs) :
    ((sourceUnion S T N).filter (fun u=>aligned d p u)).card≤3:=by
  let f (X : Finset ThirdLayer.Site):=X.filter (fun u=>aligned d p u)
  have small (s : List ThirdLayer.Site) (unique : ∀u∈s,aligned d p u=true→∀v∈s,aligned d p v=true→u=v) :
      (f s.toFinset).card≤1:=by
    apply Finset.card_le_one_iff.mpr;intro x y hx hy
    obtain ⟨x0,x1⟩:=Finset.mem_filter.mp hx;obtain ⟨y0,y1⟩:=Finset.mem_filter.mp hy
    exact unique x (List.mem_toFinset.mp x0) x1 y (List.mem_toFinset.mp y0) y1
  have fs:=small S (h.old.line₁ p d hd)
  have ft:=small T (h.old.line₂ p d hd)
  have fn:=small (N.map coordinates) (fun _ hx ax _ hy ay=>new_line h hd hx hy ax ay)
  simp only [sourceUnion,Finset.filter_union]
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add (Finset.card_union_le ..) (le_refl _)).trans (by change (f S.toFinset).card+(f T.toFinset).card+(f (N.map coordinates).toFinset).card≤3;omega))

private def oriented {n} (S T : List ThirdLayer.Site) (N : List (FirstLineGraph.Site n)) (x y : ThirdLayer.Site) :=
  (x∈S ∧ y∈T) ∨ (x∈N.map coordinates ∧ y∈S++T)

private theorem orient {c n} {E : Construction c n} {S T N} (h : Support E S T N)
    {x y} (hx : x∈sourceUnion S T N) (hy : y∈sourceUnion S T N) (ne : x≠y) (hit : (model E).heavy x y=true) :
    oriented S T N x y ∨ oriented S T N y x:=by
  obtain ⟨d,hd,al⟩:=List.any_eq_true.mp hit
  have self : aligned d x x=true:=by simp [aligned]
  simp only [sourceUnion,Finset.mem_union,List.mem_toFinset] at hx hy
  rcases hx with (s|t)|u <;> rcases hy with (v|w)|z
  · exact (ne (h.old.line₁ x d hd x s self y v al)).elim
  · exact Or.inl (Or.inl ⟨s,w⟩)
  · exact Or.inr (Or.inr ⟨z,List.mem_append_left _ s⟩)
  · exact Or.inr (Or.inl ⟨v,t⟩)
  · exact (ne (h.old.line₂ x d hd x t self y w al)).elim
  · exact Or.inr (Or.inr ⟨z,List.mem_append_right _ t⟩)
  · exact Or.inl (Or.inr ⟨u,List.mem_append_left _ v⟩)
  · exact Or.inl (Or.inr ⟨u,List.mem_append_right _ w⟩)
  · exact (ne (new_line h hd u z self al)).elim

private theorem equal_oriented {c n} {E : Construction c n} {S T N} (h : Support E S T N)
    {a : ThirdLayer.Axis} {x y z t : ThirdLayer.Site} (xy : oriented S T N x y) (zt : oriented S T N z t)
    (nx : x≠y) (nz : z≠t) (hx : (model E).heavy x y=true) (hz : (model E).heavy z t=true)
    (ex : axisOf x y=a) (ez : axisOf z t=a) : x=z ∧ y=t:=by
  let m:=model E
  have oldPair {u v} (s:u∈S) (b:v∈T) (ne:u≠v) (hd:m.heavy u v=true) (ax:axisOf u v=a) :
      (u,v)∈reflectedPairs (grid n) m.heavy a:=
    (mem_pairs ..).mpr ⟨h.old.first u s,h.old.second v b,ne,hd,ax⟩
  have collision {u v p q} (us:u∈S) (vt:v∈T) (uv:u≠v) (hv:m.heavy u v=true) (ea:axisOf u v=a)
      (pn:p∈N.map coordinates) (qo:q∈S++T) (pq:p≠q) (hq:m.heavy p q=true) (eb:axisOf p q=a) : False:=by
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp pn
    have free:=(active_support E S T i (h.active i hi)).2 a ⟨q,qo,pq.symm,hq,eb⟩
    exact free ((occupied_iff_chord ..).mpr ⟨u,us,v,vt,uv,hv,ea⟩)
  rcases xy with ⟨xs,yt⟩|⟨xn,yo⟩ <;> rcases zt with ⟨zs,tt⟩|⟨zn,to'⟩
  · have e:=h.old.axes a (x,y) (oldPair xs yt nx hx ex) (z,t) (oldPair zs tt nz hz ez) xs yt zs tt
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  · exact (collision xs yt nx hx ex zn to' nz hz ez).elim
  · exact (collision zs tt nz hz ez xn yo nx hx ex).elim
  · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp xn
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp zn
    have id:i=k:=by
      by_contra ne
      exact required_disjoint E S T h.old i k (h.matching.2 i hi k hk ne) a ⟨y,yo,nx.symm,hx,ex⟩ ⟨t,to',nz.symm,hz,ez⟩
    subst k
    exact ⟨rfl,opposite_unique (ex.trans ez.symm)⟩

theorem support_axis {c n} {E : Construction c n} {S T N} (h : Support E S T N)
    (x y z t : ThirdLayer.Site) (ux : x∈sourceUnion S T N) (uy : y∈sourceUnion S T N)
    (uz : z∈sourceUnion S T N) (ut : t∈sourceUnion S T N)
    (nx : x≠y) (nz : z≠t) (hx : (model E).heavy x y=true) (hz : (model E).heavy z t=true)
    (eq : axisOf x y=axisOf z t) : (x=z ∧ y=t) ∨ (x=t ∧ y=z):=by
  have rx:=reverse_heavy (model E) x y hx
  have rz:=reverse_heavy (model E) z t hz
  have ex:=axis_symmetric y x;have ez:=axis_symmetric t z
  rcases orient h ux uy nx hx with o|o <;> rcases orient h uz ut nz hz with v|v
  · exact Or.inl (equal_oriented h o v nx nz hx hz eq rfl)
  · exact Or.inr (equal_oriented h o v nx nz.symm hx rz eq ez)
  · exact Or.inr (equal_oriented h o v nx.symm nz rx hz (ex.trans eq) rfl).symm
  · exact Or.inl (equal_oriented h o v nx.symm nz.symm rx rz (ex.trans eq) ez).symm

end
end NoFourCircle.ThirdGraph
