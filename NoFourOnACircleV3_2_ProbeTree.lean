import NoFourOnACircleV3_2_LocalProbeLoss
namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open TwoAxisRoots AxisVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

def queryTree (base : Axis→Finset Chord) (use : Chord→Prop) (D : Finset Direction)
    (T : Finset Site) : List Axis→Prop
  | [] => True
  | a::as => ∃g∈base a,use g ∧ ¬nearPins D T g ∧ queryTree base use D (T∪ends g) as

private theorem ends_endpoint (e : Chord) (x : Site) : x∈ends e ↔ ∃b : Bool,endpoint b e=x := by
  constructor
  · intro h;rcases Finset.mem_insert.mp h with eq|single
    · exact ⟨false,eq.symm⟩
    · exact ⟨true,(Finset.mem_singleton.mp single).symm⟩
  · rintro ⟨b,rfl⟩;cases b <;> simp [endpoint,ends]

private theorem symmetricNear (D : Finset Direction) (e g : Chord) (h : nearPins D (ends e) g) : nearPins D (ends g) e := by
  obtain ⟨x,hx,i,j,near⟩:=h
  obtain ⟨b,rfl⟩:=(ends_endpoint e x).mp hx
  refine ⟨endpoint j g,(ends_endpoint _ _).mpr ⟨j,rfl⟩,false,b,?_⟩
  have same : endpoint i (endpoint b e,endpoint b e)=endpoint b e:=by cases i <;> rfl
  rw [same] at near
  rcases near with eq|⟨d,hd,along⟩
  · exact Or.inl eq.symm
  · refine Or.inr ⟨d,hd,?_⟩
    change aligned d (endpoint j g) (endpoint b e)=true
    simp only [aligned,decide_eq_true_eq] at along ⊢
    linarith only [along]

private theorem pins_union (D : Finset Direction) (T S : Finset Site) (g : Chord) :
    nearPins D (T∪S) g ↔ nearPins D T g ∨ nearPins D S g := by
  simp [nearPins,or_and_right,exists_or]

/-- The order used for recursive summation and the order-free regular
gate in the physical exception bound describe the identical event. -/
theorem regular_tree {n heavy D T use} (A : List Axis) (nd : A.Nodup) :
    queryTree (reflectedPairs (grid n) heavy) use D T A ↔ regularChoices n heavy A.toFinset D T use := by
  induction A generalizing T with
  | nil =>
    constructor
    · intro _;refine ⟨fun a=>False.elim ((Finset.notMem_empty a.val a.prop)),?_,?_,?_⟩
      · intro a;exact False.elim ((Finset.notMem_empty a.val a.prop))
      · intro a;exact False.elim ((Finset.notMem_empty a.val a.prop))
      · intro a;exact False.elim ((Finset.notMem_empty a.val a.prop))
    · intro _;trivial
  | cons a as ih =>
    have fresh:= (List.nodup_cons.mp nd).1
    have sub (b : {b // b∈as.toFinset}) : b.val∈(a::as).toFinset := List.mem_toFinset.mpr (.tail _ (List.mem_toFinset.mp b.prop))
    constructor
    · rintro ⟨g,hg,gu,clean,tree⟩
      obtain ⟨f,hf,ok,between⟩:=(ih (List.nodup_cons.mp nd).2).mp tree
      let get (b : {b // b∈(a::as).toFinset}) : Chord :=
        if eq : b.val=a then g else f ⟨b.val,List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp b.prop)).resolve_left eq)⟩
      refine ⟨get,?_,?_,?_⟩
      · intro b;unfold get;split
        · next eq => exact ⟨eq.symm ▸ hg,gu⟩
        · exact hf _
      · intro b;unfold get;split
        · exact clean
        · exact fun h=>ok _ ((pins_union ..).mpr (Or.inl h))
      · intro b c ne;unfold get;split <;> split
        · next eb ec=>exact (ne (Subtype.ext (eb.trans ec.symm))).elim
        · exact fun h=>ok _ ((pins_union ..).mpr (Or.inr h))
        · exact fun h=>ok _ ((pins_union ..).mpr (Or.inr (symmetricNear _ _ _ h)))
        · exact between _ _ (fun e=>ne (Subtype.ext ((Subtype.mk.inj e))))
    · rintro ⟨f,hf,ok,between⟩
      let k : {b // b∈(a::as).toFinset}:=⟨a,List.mem_toFinset.mpr (.head _)⟩
      let lift (b : {b // b∈as.toFinset}) : {b // b∈(a::as).toFinset}:=⟨b.val,sub b⟩
      refine ⟨f k,(hf k).1,(hf k).2,ok k,(ih (List.nodup_cons.mp nd).2).mpr ⟨fun b=>f (lift b),fun b=>hf (lift b),?_,?_⟩⟩
      · intro b z
        rcases (pins_union ..).mp z with old|collision
        · exact ok _ old
        · exact between k (lift b) (fun h=>fresh (show a∈as from (show a=b.val from Subtype.mk.inj h) ▸ List.mem_toFinset.mp b.prop)) collision
      · intro b c ne;exact between (lift b) (lift c) (fun h=>ne (Subtype.ext (Subtype.mk.inj h)))

end
end NoFourCircle.ThirdLayer.LocalProbeLoss
