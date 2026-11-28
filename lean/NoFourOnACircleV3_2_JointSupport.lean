import NoFourOnACircleV3_2_AxisVacancy

/-! # Exact support of the physical two-colour law -/
namespace NoFourCircle.TwoColourPopulation
open FirstLineGraph FirstSource FirstDirections SecondGeometry SecondGraph
open FiniteTypedHypergraph NibbleProcess SecondMatching RootTestGeometry RootTestVariance
open JointPattern.Grid JointPattern.Codegree RowConditional SourceMatching PaperScale
noncomputable section
attribute [local instance] Classical.propDecidable

def PaperCompatible (n r : ℕ) (I Q : Finset GridPoint) : Prop :=
  Disjoint I Q ∧ compatible n (directions r) I ∧ compatible n (directions r) Q ∧ distinctChords n (directions r) I Q

private theorem sampled_map {α β : Type} (t : Draw α) (f : α→β) (P : β→Prop)
    (each : ∀i,P (f ((sampled t).outcome i))) :
    ∀j,P ((sampled (t.bind (fun a=>.pure (f a)))).outcome j) := by
  induction t with
  | pure a => exact fun _=>each ()
  | flip x h l t il it =>
    rintro (j|j)
    · exact il (fun i=>each (Sum.inl i)) j
    · exact it (fun i=>each (Sum.inr i)) j

theorem in_draw {α : Type} (ys : List α) (p : α→ℚ) (ok : ∀a,0≤p a ∧ p a≤1) :
    ∀i,((sampled (randomSubset ys p ok)).outcome i).Sublist ys := by
  induction ys with
  | nil => exact fun _=>.refl _
  | cons a ys ih =>
    rintro (j|j)
    · exact sampled_map _ (List.cons a) (fun zs=>zs.Sublist (a::ys)) (fun i=>(ih i).cons₂ a) j
    · exact (ih j).cons _

theorem in_branch (G : FiniteTypedHypergraph) (ys : List G.Edge) (pass : List G.Edge→Bool)
    (law : ∀ys,pass ys=true→(subgraph G ys).MatchingLaw) :
    ∀j,∀x∈(branch G ys pass law).outcome j,x∈ys := by
  by_cases h : pass ys=true
  · rw [branch,dif_pos h]
    intro j x hx
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hx
    exact of_decide_eq_true (List.mem_filter.mp (List.get_mem (kept ys) v)).2
  · rw [branch,dif_neg h];exact fun _ _ hx=>nomatch hx

theorem layer_outside {n : ℕ} (w : Window n) (hn : 1≤n) (M : Finset (Site n)) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n) :
    ∀j,∀p∈(layer w hn M H σ hp lo hi).outcome j,p∉M := by
  by_cases code : (G₂ n M).CodegreeCap (codeLimit n)
  · rw [layer,dif_pos code]
    rintro ⟨j,k⟩ p mem
    have drawn := in_branch _ _ _ _ k p mem
    have retained := (in_draw (eligible M H σ) (coin M H) (coin_valid M H hp) j).subset drawn
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp retained).1).2
  · rw [layer,dif_neg code];exact fun _ _ hx=>nomatch hx

private theorem direction_slot {r : ℕ} {d : GridPoint} (h : d∈directions r) :
    ∃i : Dir r,point (direction r i)=d := by
  obtain ⟨z,hz,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
  obtain ⟨i,eq⟩:=List.mem_iff_get.mp hz
  exact ⟨i,congrArg point eq⟩

private theorem aligned {n : ℕ} (d : ℤ×ℤ) (p u : Site n) :
    parallel (point d) (label p) (label u) ↔ intercept d p=intercept d u := by
  dsimp [parallel,point,label,intercept]
  constructor <;> intro h <;> linarith only [h]

theorem atom_compatible {n r : ℕ} (M : Finset (Site n)) (o : List GridPoint) (image : M.image label=o.toFinset)
    (legal : compatible n (directions r) o.toFinset) (Q : List (Site n)) (m : (secondGraph r M).IsMatching Q)
    (apart : ∀p∈Q,p∉M) : PaperCompatible n r o.toFinset (Q.map label).toFinset := by
  have rise {x : GridPoint} (hx : x∈(Q.map label).toFinset) : ∃p∈Q,label p=x:=List.mem_map.mp (List.mem_toFinset.mp hx)
  have liftOld {x : GridPoint} (hx : x∈o.toFinset) : ∃p∈M,label p=x:=Finset.mem_image.mp (image ▸hx)
  refine ⟨Finset.disjoint_left.mpr ?_,legal,⟨?_,?_⟩,?_⟩
  · intro x ho hq
    obtain ⟨p,hp,rfl⟩:=rise hq
    obtain ⟨u,hu,eq⟩:=liftOld ho
    exact apart p hp (label_inj eq ▸hu)
  · intro x hx;obtain ⟨p,_,rfl⟩:=rise hx
    exact List.mem_toFinset.mpr ((board_label n _).mpr ⟨p,rfl⟩)
  · intro x hx y hy ne inc
    obtain ⟨p,hp,rfl⟩:=rise hx
    obtain ⟨q,hq,rfl⟩:=rise hy
    obtain ⟨_,d,hd,par⟩:=inc
    obtain ⟨i,rfl⟩:=direction_slot hd
    have neq : p≠q:=fun e=>ne (congrArg label e)
    exact ((disjoint_iff M p q neq).mp (m.2 _ hp _ hq neq) i).1 ((aligned _ p q).mp par)
  · intro X Xq A Ao Y Yq B Bo XA _ axis
    obtain ⟨p,hp,rfl⟩:=rise Xq
    obtain ⟨q,hq,rfl⟩:=rise Yq
    obtain ⟨u,hu,rfl⟩:=liftOld Ao
    obtain ⟨v,hv,rfl⟩:=liftOld Bo
    by_cases qr : p=q
    · subst q;exact ⟨rfl,congrArg label (coordinates_injective n (ProbeGraph.opposite_unique axis))⟩
    · obtain ⟨_,d,hd,par⟩:=XA
      obtain ⟨i,rfl⟩:=direction_slot hd
      have uniq (x : Site n) (hx : x∈M) (y : Site n) (hy : y∈M) (eq : intercept (direction r i) x=intercept (direction r i) y) : x=y := by
        by_contra h
        have xold:=image ▸Finset.mem_image_of_mem label hx
        have yold:=image ▸Finset.mem_image_of_mem label hy
        exact legal.2 _ xold _ yold (fun f=>h (label_inj f)) ⟨legal.1 xold,_,hd,(aligned ..).mpr eq⟩
      exact (forced_shared_axis M i p u q v hu hv (fun e=>apart p hp (e ▸hu)) (fun e=>apart q hq (e ▸hv))
        qr ((aligned ..).mp par).symm uniq axis (m.2 _ hp _ hq qr)).elim

/-- All atoms (including zero-mass atoms) satisfy both individual
heavy-line matchings, cross-layer disjointness and distinct chord axes. -/
theorem joint_support {n : ℕ} (w : Window n) (hn : 1≤n) (L : FiniteLaw GridPoint) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n)
    (support : ∀o∈L.outcomes,gridOK n (dirs (R n)) o=true) :
    let P:=joint w hn L H σ hp lo hi
    ∀k,PaperCompatible n (R n) (P.outcome k).1.toFinset (P.outcome k).2.toFinset := by
  intro P k
  let o:=L.outcomes.get k.1
  let M:=oldSites n o
  let ys:=(layer w hn M H σ hp lo hi).outcome k.2
  have good:= (PaperPattern.as_ok n (dirs (R n)) o).mpr (support _ (List.get_mem ..))
  have image :=old_sites_image o (fun x h=>List.mem_toFinset.mp (good.1 (List.mem_toFinset.mpr h)))
  exact atom_compatible M o image good ys (MomentVacancy.layer_matches w hn M H σ hp lo hi k.2) (layer_outside w hn M H σ hp lo hi k.2)

theorem PaperCompatible.mono {n r : ℕ} {I Q S T : Finset GridPoint} (h : PaperCompatible n r S T)
    (il : I⊆S) (ql : Q⊆T) : PaperCompatible n r I Q := by
  obtain ⟨sep,old,new,axis⟩:=h
  refine ⟨sep.mono il ql,⟨il.trans old.1,?_⟩,⟨ql.trans new.1,?_⟩,?_⟩
  · intro u hu v hv;exact old.2 _ (il hu) _ (il hv)
  · intro u hu v hv;exact new.2 _ (ql hu) _ (ql hv)
  · intro p hp u hu q hq v hv;exact axis _ (ql hp) _ (il hu) _ (ql hq) _ (il hv)

/-- Every incompatible pair has probability exactly zero for the single
physical law, uniformly in its size and regardless of the bandwidth. -/
theorem incompatible_zero {n : ℕ} (w : Window n) (hn : 1≤n) (L : FiniteLaw GridPoint) (H σ : ℚ) (hp : 2<H)
    (lo : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ)≤2*n)
    (support : ∀o∈L.outcomes,gridOK n (dirs (R n)) o=true) (I Q : List GridPoint)
    (impossible : ¬PaperCompatible n (R n) I.toFinset Q.toFinset) :
    (joint w hn L H σ hp lo hi).average (fun o=>occurs I o.1*occurs Q o.2)=0 := by
  let P:=joint w hn L H σ hp lo hi
  unfold Population.average
  apply Finset.sum_eq_zero
  intro i _
  have legal:=joint_support w hn L H σ hp lo hi support i
  have off : ¬(I.toFinset⊆(P.outcome i).1.toFinset ∧ Q.toFinset⊆(P.outcome i).2.toFinset) := fun x=>impossible (legal.mono x.1 x.2)
  change P.mass i*(occurs I (P.outcome i).1*occurs Q (P.outcome i).2)=0
  simp only [occurs,List.all_eq_true,decide_eq_true_eq]
  by_cases old : ∀x∈I,x∈(P.outcome i).1
  · have no : ¬∀x∈Q,x∈(P.outcome i).2:=fun q=>off ⟨fun _ hx=>List.mem_toFinset.mpr (old _ (List.mem_toFinset.mp hx)),fun _ hx=>List.mem_toFinset.mpr (q _ (List.mem_toFinset.mp hx))⟩
    simp [no]
  · simp [old]

theorem singletons_compatible {n r : ℕ} (u p : GridPoint) (U : u∈squarePoints n) (P : p∈squarePoints n)
    (ne : u≠p) : PaperCompatible n r {u} {p} := by
  have ok (v : GridPoint) (m : v∈squarePoints n) : compatible n (directions r) {v} := by
    refine ⟨Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr m),?_⟩
    intro a ha b hb neq
    exact (neq ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
  refine ⟨Finset.disjoint_singleton.mpr ne,ok u U,ok p P,?_⟩
  rintro a ha b hb x hx y hy _ _ _
  exact ⟨(Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hx).symm,
    (Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hy).symm⟩


end
end NoFourCircle.TwoColourPopulation
