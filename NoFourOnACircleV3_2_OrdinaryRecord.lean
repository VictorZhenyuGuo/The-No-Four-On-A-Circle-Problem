import NoFourOnACircleV3_2_RootExpansion
/-! # Splitting each ordinary record into its two positive obstruction tests -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open TwoAxisRoots AxisVacancy
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def slotVac (heavy : Site→Site→Bool) (S T : List Site) (p : Site) (o : Option Site) :=
  ((o.toList.filter (fun x=>decide (x≠p))).map (fun x=>vacancy heavy S T (ProbeGraph.axisOf p x))).prod

theorem one_slot_obstruction (board : Finset Site) (heavy : Site→Site→Bool) (S T : List Site)
    (q : Test) (inside : ∀x∈(if q.label then T else S),x∈board)
    (one : ∀u∈(if q.label then T else S),aligned q.dir q.root u=true →
      ∀v∈(if q.label then T else S),aligned q.dir q.root v=true→u=v) :
    1-obstruction board heavy S T q=
      slotVac heavy S T q.root ((if q.label then T else S).find? (aligned q.dir q.root)) := by
  let G:=if q.label then T else S
  let L:=board.filter (fun u=>u≠q.root ∧ aligned q.dir q.root u=true)
  let f (u : Site) : ℚ:=(if u∈G then 1 else 0)*(1-vacancy heavy S T (ProbeGraph.axisOf q.root u))
  change 1-L.sum f=slotVac heavy S T q.root (G.find? (aligned q.dir q.root))
  cases e:G.find? (aligned q.dir q.root) with
  | none =>
    have z : L.sum f=0 := Finset.sum_eq_zero (fun u hu=>by
      have alt:=(Finset.mem_filter.mp hu).2.2
      have miss : u∉G := fun h=>(List.find?_eq_none.mp e u h) alt
      simp [miss])
    rw [z];simp [slotVac]
  | some x =>
    have inG:=List.mem_of_find?_eq_some e
    have alt:=List.find?_some e
    have zero (u) (hm : u∈L) (ne : u≠x) : f u=0 := by
      have miss : u∉G :=fun hg=>ne (one u hg (Finset.mem_filter.mp hm).2.2 x inG alt)
      simp [f,miss]
    by_cases xr : x=q.root
    · have sub := Finset.sum_eq_zero (s:=L) (fun u hu=>zero u hu (fun ux=>(Finset.mem_filter.mp hu).2.1 (ux.trans xr)))
      rw [sub];simp [slotVac,xr]
    · have chosen : x∈L:=Finset.mem_filter.mpr ⟨inside x inG,xr,alt⟩
      rw [Finset.sum_eq_single x zero (fun h=>(h chosen).elim)]
      simp [slotVac,xr,f,inG]

theorem obstruction_zero_or_one (board : Finset Site) (heavy : Site→Site→Bool) (S T : List Site)
    (q : Test) (inside : ∀x∈(if q.label then T else S),x∈board)
    (one : ∀u∈(if q.label then T else S),aligned q.dir q.root u=true →
      ∀v∈(if q.label then T else S),aligned q.dir q.root v=true→u=v) :
    obstruction board heavy S T q=0 ∨ obstruction board heavy S T q=1 := by
  have eq:=one_slot_obstruction board heavy S T q inside one
  cases e : (if q.label then T else S).find? (aligned q.dir q.root) with
  | none => rw [e] at eq;left; simp [slotVac] at eq; linarith
  | some x =>
    rw [e] at eq
    by_cases xr : x=q.root
    · simp [slotVac,xr] at eq;exact Or.inl (by linarith)
    · simp [slotVac,xr] at eq
      unfold vacancy at eq
      split at eq
      · right;linarith
      · left;linarith

theorem ordinary_response (m : Model) (d : Direction) (small : special d=false) (p : Site)
    (r : LineRecords.Record Site) : m.response d p r false none=1 := by
  have ones (n : ℕ) : Nibble.product (List.replicate n (1:ℚ))=1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,Nibble.product,ih,one_mul]
  simp [Model.response,small,ones]

theorem ordinary_line_gate (board : Finset Site) (heavy : Site→Site→Bool) (p : Site) (d : Direction)
    (S T : List Site) (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (oneS : ∀u∈S,aligned d p u=true →∀v∈S,aligned d p v=true→u=v)
    (oneT : ∀u∈T,aligned d p u=true →∀v∈T,aligned d p v=true→u=v) :
    ((axisList p (actualRecord d p S T)).map (vacancy heavy S T)).prod=
      (1-obstruction board heavy S T ⟨p,d,false⟩)*(1-obstruction board heavy S T ⟨p,d,true⟩) := by
  rw [one_slot_obstruction board heavy S T ⟨p,d,false⟩ hS oneS,one_slot_obstruction board heavy S T ⟨p,d,true⟩ hT oneT]
  have obs : unpackRecord (actualRecord d p S T)=(S.find? (aligned d p),T.find? (aligned d p)) := by
    unfold actualRecord
    cases S.find? _ <;> cases T.find? _ <;> rfl
  simp [axisList,slotVac,obs,Function.comp_def]

def remainingSlots (p : Site) (keep : Direction→Bool) (ds : List Direction) : List Test :=
  ds.flatMap (fun d=>if keep d then [] else [⟨p,d,false⟩,⟨p,d,true⟩])

def noObstructions (board : Finset Site) (heavy : Site→Site→Bool) (S T : List Site) (J : List Test) :=
  (J.map (fun t=>1-obstruction board heavy S T t)).prod

/-- Expand the finitely many directions selected by keep in full. Every
other direction is exactly the complement of its two ordinary obstructions.
No independence or interchange of limits occurs in this identity. -/
theorem split_line_product (m : Model) (board : Finset Site) (p : Site) (S T : List Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board m.heavy a,∀f∈reflectedPairs board m.heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f)
    (keep : Direction→Bool) (ds : List Direction) (full : ∀d∈ds,keep d=false→special d=false)
    (oneS : ∀d∈ds,∀u∈S,aligned d p u=true →∀v∈S,aligned d p v=true →u=v)
    (oneT : ∀d∈ds,∀u∈T,aligned d p u=true →∀v∈T,aligned d p v=true →u=v) :
    eval S T (lineProduct m board p ds)=eval S T (lineProduct m board p (ds.filter keep))*
      noObstructions board m.heavy S T (remainingSlots p keep ds) := by
  induction ds with
  | nil => simp [remainingSlots,noObstructions]
  | cons d ds ih =>
    have left:=eval_times S T (fullLinePoly board m.heavy d p (fun r=>m.response d p r false none)) (lineProduct m board p ds)
    change eval S T (lineProduct m board p (d::ds))=_ at left
    rw [left,ih (fun q hq=>full q (List.mem_cons_of_mem d hq)) (fun q hq=>oneS q (List.mem_cons_of_mem d hq))
      (fun q hq=>oneT q (List.mem_cons_of_mem d hq))]
    cases k: keep d with
    | false =>
      rw [eval_full_line _ _ d p _ S T hS hT (oneS d List.mem_cons_self) (oneT d List.mem_cons_self) uniq,
        ordinary_response _ _ (full d List.mem_cons_self k),one_mul,
        ordinary_line_gate _ _ p d S T hS hT (oneS d List.mem_cons_self) (oneT d List.mem_cons_self)]
      have no : ¬keep d=true := by simp [k]
      rw [List.filter_cons_of_neg no]
      simp only [remainingSlots,List.flatMap_cons,k,Bool.false_eq_true,ite_false,
        List.cons_append,List.nil_append,noObstructions,List.map_cons,List.prod_cons]
      ring
    | true =>
      rw [List.filter_cons_of_pos k]
      change _=eval S T (times _ (lineProduct m board p (ds.filter keep)))*_
      rw [eval_times]
      simp only [remainingSlots,List.flatMap_cons,k,ite_true,List.nil_append,mul_assoc]

theorem actual_truncated_base (m : Model) (board : Finset Site) (p : Site) (S T : List Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board m.heavy a,∀f∈reflectedPairs board m.heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) (keep : Direction→Bool) (full : ∀d∈m.dirs,keep d=false→special d=false)
    (oneS : ∀d∈m.dirs,∀u∈S,aligned d p u=true →∀v∈S,aligned d p v=true →u=v)
    (oneT : ∀d∈m.dirs,∀u∈T,aligned d p u=true →∀v∈T,aligned d p v=true →u=v) :
    m.actual S T p=(if p∈S++T then 0 else 1)*eval S T (lineProduct m board p (m.dirs.filter keep))*
      noObstructions board m.heavy S T (remainingSlots p keep m.dirs)/(2*m.G p) := by
  rw [actual_as_polynomial m board p S T hS hT uniq oneS oneT,
    split_line_product m board p S T hS hT uniq keep m.dirs full oneS oneT,mul_assoc]

end
end NoFourCircle.ThirdLayer.FixedOrder
