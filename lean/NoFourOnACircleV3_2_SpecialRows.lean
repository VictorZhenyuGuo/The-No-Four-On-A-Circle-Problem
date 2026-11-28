import NoFourOnACircleV3_2_MarkedRecursion
import NoFourOnACircleV3_2_SpreadMajorant
import NoFourOnACircleV3_2_ReferenceKernelRows
import NoFourOnACircleV3_2_ProjectedSquare

/-! # The physical support lines of at most four third-layer roots -/
namespace NoFourCircle.ThirdLayer.ThirdSpread
open TwoColourPopulation SquareReference TwoAxisRoots PopulationTransfer FirstSource FirstDirections
open JointPattern JointPattern.Grid RootTestGeometry SpecialProjection SpecialRanks
noncomputable section
attribute [local instance] Classical.propDecidable

def fourDirections : List Dir := [.row,.column,.rising,.falling]

abbrev MarkKey := Site × Dir
def keyLine (t : MarkKey) : Line:=⟨point t.1,t.2⟩
def keyRow {c n} (E : Construction c n) (t : MarkKey) : Row:=
  let d:=loc (dir t.2)
  ⟨supportLine n d t.1,(model E).K d t.1⟩
def rowKeys (P : Finset Site):=P ×ˢ fourDirections.toFinset
def rootRows {c n} (E : Construction c n) (P : Finset Site):=(rowKeys P).toList.map (keyRow E)

private theorem on_key {c n} (E : Construction c n) (t : MarkKey) (u : Site) (gu : u∈grid n) :
    u∈(keyRow E t).carrier ↔ point u∈(keyLine t).carrier n:=by
  rw [mem_carrier]
  have gp : point u∈board n:=List.mem_toFinset.mpr (PopulationTransfer.grid_point gu)
  change u∈(grid n).filter _ ↔ _
  simp only [Finset.mem_filter,gu,gp,true_and]
  exact decide_eq_true_iff

private theorem key_cross {c n} (E : Construction c n) (P : Finset Site) (safe : nonSpecial P)
    (a b : MarkKey) (ha : a∈rowKeys P) (hb : b∈rowKeys P) (diff : a≠b) :
    ((keyRow E a).carrier∩(keyRow E b).carrier).card≤1:=by
  have good : distinctLines (keyLine a) (keyLine b):=by
    by_cases eq:a.2=b.2
    · exact Or.inr (safe a.1 (Finset.mem_product.mp ha).1 b.1 (Finset.mem_product.mp hb).1 (fun q=>diff (Prod.ext q eq)) a.2)
    · exact Or.inl eq
  apply le_trans _ (separated _ _ n good)
  apply Finset.card_le_card_of_injOn point
  · intro x hx
    obtain ⟨l,r⟩:=Finset.mem_inter.mp hx
    have g:=(Finset.mem_filter.mp l).1
    exact Finset.mem_inter.mpr ⟨(on_key E a x g).mp l,(on_key E b x g).mp r⟩
  · intro x _ y _ eq;exact point_inj eq

def conflict (x y : Site):=∃e : Dir,parallel (dir e) (point x) (point y)

private theorem conflict_five {c n} (E : Construction c n) (t : MarkKey) (x : Site)
    (gx : x∈grid n) (outside : x∉(keyRow E t).carrier) :
    ((keyRow E t).carrier.filter (conflict x)).card≤5:=by
  let angles:=fourDirections.toFinset.image dir
  have full (e : Dir) : e∈fourDirections.toFinset:=by cases e <;> decide
  have nz (v) (hv:v∈angles) : v.x≠0 ∨ v.y≠0:=by obtain ⟨e,_,rfl⟩:=Finset.mem_image.mp hv;exact dir_nonzero e
  have count:=conflict_count n angles nz (keyLine t) (point x) (fun h=>outside ((on_key E t x gx).mpr h))
  have card : angles.card=4:=by decide
  rw [card] at count
  apply le_trans _ count
  apply Finset.card_le_card_of_injOn point
  · intro u hu
    obtain ⟨on,e,hit⟩:=Finset.mem_filter.mp hu
    have g:=(Finset.mem_filter.mp on).1
    exact Finset.mem_filter.mpr ⟨(on_key E t u g).mp on,List.mem_toFinset.mpr (PopulationTransfer.grid_point gx),dir e,Finset.mem_image.mpr ⟨e,full e,rfl⟩,hit⟩
  · intro _ _ _ _ eq;exact point_inj eq

private theorem extend_safe {A : Finset Site} (h : nonSpecial A) (u : Site) (off : ∀x∈A,¬conflict x u) : nonSpecial (insert u A):=by
  intro p hp q hq ne e hit
  by_cases hp' : p=u
  · subst p
    have qn : q≠u:=Ne.symm ne
    have qA:=(Finset.mem_insert.mp hq).resolve_left qn
    exact off q qA ⟨e,by unfold parallel at *;linarith only [hit]⟩
  have pA:=(Finset.mem_insert.mp hp).resolve_left hp'
  by_cases hq' : q=u
  · subst q;exact off p pA ⟨e,hit⟩
  exact h p pA q ((Finset.mem_insert.mp hq).resolve_left hq') ne e hit

theorem square_sparse {c n} (E : Construction c n) (P : Finset Site) (safe : nonSpecial P) : sparse n (rootRows E P):=by
  classical
  have pairs : (rootRows E P).Pairwise (fun r s=>(r.carrier∩s.carrier).card≤1):=by
    apply List.pairwise_map.mpr
    have nd:=(rowKeys P).nodup_toList
    exact nd.imp_of_mem (fun ha hb ne=>key_cross E P safe _ _ (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) ne)
  intro r rs sub A size ready
  have lkey : r∈rootRows E P:=sub.sublist.subset (by simp)
  obtain ⟨t,_,eq⟩:=List.mem_map.mp lkey
  subst r
  let r:=keyRow E t
  have cross : ∀s∈rs,(r.carrier∩s.carrier).card≤1:=(List.pairwise_cons.mp (pairs.sublist sub.sublist)).1
  let F:=A.biUnion (fun x=>r.carrier.filter (conflict x))
  let G:=rs.toFinset.biUnion (fun s=>r.carrier∩s.carrier)
  have cf : F.card≤A.card*5:=Finset.card_biUnion_le_card_mul _ _ 5
    (fun x hx=>conflict_five E t x (ready.2.1 hx) (Finset.disjoint_left.mp (ready.2.2 r (List.mem_cons_self)) hx))
  have cg : G.card≤rs.length:=(Finset.card_biUnion_le_card_mul _ _ 1 (fun s hs=>cross s (List.mem_toFinset.mp hs))).trans (by simpa only [Nat.mul_one] using List.toFinset_card_le rs)
  have inc : r.carrier.filter (fun u=>¬clear n (insert u A) rs)⊆F∪G:=by
    intro u hu
    obtain ⟨on,bad⟩:=Finset.mem_filter.mp hu
    by_contra miss
    have misses:=Finset.notMem_union.mp miss
    have off (x) (hx:x∈A):¬conflict x u:=fun hit=>misses.1 (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨on,hit⟩⟩)
    apply bad
    refine ⟨extend_safe ready.1 u off,Finset.insert_subset (Finset.mem_filter.mp on).1 ready.2.1,?_⟩
    intro s hs
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact misses.2 (Finset.mem_biUnion.mpr ⟨s,List.mem_toFinset.mpr hs,Finset.mem_inter.mpr ⟨on,hy'⟩⟩)
    · exact Finset.disjoint_left.mp (ready.2.2 s (List.mem_cons_of_mem _ hs)) hy hy'
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le ..).trans ((Nat.add_le_add cf cg).trans (by omega)))

theorem square_rows_bounded {c n} (E : Construction c n) (P : Finset Site) (box : P⊆grid n) :
    ∀r∈rootRows E P,r.bounded n E.H:=by
  intro r hr
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hr
  let d:=loc (dir t.2)
  let p:=t.1
  have gp : p∈grid n:=box (Finset.mem_product.mp (Finset.mem_toList.mp ht)).1
  obtain ⟨i,ei⟩:=key_index E t.2
  have ed : direction (PaperScale.R n) i=d:=congrArg loc ei
  have di : d∈(model E).dirs:=ed ▸ List.get_mem (inventory _) i
  have np : p∈(model E).line d p:=List.mem_filter.mpr ⟨Finset.mem_toList.mpr gp,by simp [aligned]⟩
  have eq : ((model E).line d p).toFinset=(keyRow E t).carrier:=by ext; simp [Model.line,supportLine,keyRow,model,d,p]
  have mean:=(stochastic E d p di np).1
  unfold LineRecords.average at mean
  have nn : (((model E).line d p).length:ℚ)≠0:=Nat.cast_ne_zero.mpr (List.length_pos_of_mem np).ne'
  have row:=(div_eq_iff nn).mp mean
  have nd:((model E).line d p).Nodup:=(grid n).nodup_toList.filter _
  have s:=List.sum_toFinset ((model E).K d p) nd
  rw [eq] at s
  have limit:=(lambda_range E d p di).2
  have hn : 0<(n:ℚ):=by exact_mod_cast E.positive
  change (((model E).line d p).length:ℚ)/n≤1 at limit
  refine ⟨fun u _=>true_kernel_cap E d p u,?_⟩
  apply s.trans_le
  exact (row.trans (one_mul _)).le.trans ((div_le_one hn).mp limit)

theorem square_rows_clear {c n} (E : Construction c n) (A P : Finset Site) (ga : A⊆grid n)
    (dis : Disjoint A P) (safe : nonSpecial (A∪P)) : clear n A (rootRows E P):=by
  refine ⟨fun x hx y hy=>safe x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy),ga,?_⟩
  intro r hr
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hr
  have p:=(Finset.mem_product.mp (Finset.mem_toList.mp ht)).1
  apply Finset.disjoint_left.mpr
  intro x hx here
  have h:=(mem_carrier.mp ((on_key E t x (ga hx)).mp here)).2
  exact safe t.1 (Finset.mem_union_right _ p) x (Finset.mem_union_left _ hx) (fun eq=>Finset.disjoint_left.mp dis hx (eq ▸p)) t.2 h

end
end NoFourCircle.ThirdLayer.ThirdSpread
