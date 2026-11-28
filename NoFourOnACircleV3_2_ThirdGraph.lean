import NoFourOnACircleV3_2_SecondGraph

/-! # Physical line and shared-bisector resources of the third graph -/
namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph FiniteTypedHypergraph
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1200000

inductive Resource (n r : ℕ) where
  | line (d : Dir r) (c : ℤ)
  | axis (d : Dir r) (c : ℤ)
  | privateAxis (d : Dir r) (tag : Bool) (p : Site n)
  deriving DecidableEq

def role {n r} : Resource n r → Role r
  | .line d _ => slot 0 d
  | .axis d _ => slot 1 d
  | .privateAxis d _ _ => slot 1 d

def address {n} (old : Finset (Site n)) (d : ℤ×ℤ) (p : Site n) : Option ℤ :=
  (partner old d p).map (polar d p)

def addressAt {n} (old : Bool→Finset (Site n)) (d : ℤ×ℤ) (p : Site n) (tag : Bool) : Option ℤ :=
  if tag && decide (address (old true) d p=address (old false) d p) then none else address (old tag) d p

def lineAt {n r} (d : Dir r) (p : Site n) : Resource n r := .line d (intercept (direction r d) p)
def axisAt {n r} (old : Bool→Finset (Site n)) (d : Dir r) (p : Site n) (tag : Bool) : Resource n r :=
  match addressAt old (direction r d) p tag with
  | some c => .axis d c
  | none => .privateAxis d tag p

@[simp] theorem role_line {n r} (d : Dir r) (p : Site n) : role (lineAt d p)=slot 0 d := rfl
@[simp] theorem role_axis {n r} (old : Bool→Finset (Site n)) (d : Dir r) (p : Site n) (t : Bool) :
    role (axisAt old d p t)=slot 1 d := by unfold axisAt;split <;> rfl

theorem different {n r} (old : Bool→Finset (Site n)) (d : Dir r) (p : Site n) :
    axisAt old d p false≠axisAt old d p true := by
  unfold axisAt addressAt
  cases h : address (old true) (direction r d) p <;> cases g : address (old false) (direction r d) p
  all_goals simp
  all_goals split
  all_goals simp_all
  all_goals grind

/-- The fibres from the two old colours are pooled before testing resource collisions. -/
theorem has_axis {n r} (old : Bool→Finset (Site n)) (d : Dir r) (p : Site n) (c : ℤ) :
    (∃t,axisAt old d p t=.axis d c) ↔ ∃t,address (old t) (direction r d) p=some c := by
  simp only [Bool.exists_bool]
  unfold axisAt addressAt
  cases h : address (old true) (direction r d) p <;> cases g : address (old false) (direction r d) p
  all_goals simp
  all_goals split
  all_goals simp_all

abbrev Col := Unit ⊕ Bool

def resource {n r} (old : Bool→Finset (Site n)) (p : Site n) (x : Col×Dir r) : Resource n r :=
  match x.1 with | .inl _ => lineAt x.2 p | .inr t => axisAt old x.2 p t

def pool {n r} (old : Bool→Finset (Site n)) : Finset (Resource n r) :=
  Finset.univ.image (fun x : (Col×Dir r)×Site n=>resource old x.2 x.1)

def vertexAt {n r} (old : Bool→Finset (Site n)) (p : Site n) (x : Col×Dir r) : (pool (r:=r) old) :=
  ⟨resource old p x,Finset.mem_image.mpr ⟨(x,p),Finset.mem_univ _,rfl⟩⟩

abbrev vertexCode {n r} (old : Bool→Finset (Site n)) := Fintype.equivFin ↥(pool (r:=r) old)

def incidentSet {n r} (old : Bool→Finset (Site n)) (p : Site n) :=
  Finset.univ.image (fun x : Col×Dir r=>vertexCode old (vertexAt old p x))

def graph {n} (r : ℕ) (old : Bool→Finset (Site n)) : FiniteTypedHypergraph where
  vertexCount := Fintype.card ↥(pool (r:=r) old)
  edgeCount := n*n
  typeCount := 2*(inventory r).length
  vertexType v := role ((vertexCode old).symm v).val
  verticesOf p := (incidentSet (r:=r) old p).toList
  distinctVertices _ := Finset.nodup_toList _

theorem incident {n r} (old : Bool→Finset (Site n)) (v : (graph r old).Vertex) (p : Site n) :
    v∈(graph r old).verticesOf p ↔ ∃x : Col×Dir r, resource old p x=((vertexCode old).symm v).val := by
  change v∈(incidentSet old p).toList ↔ _
  simp only [Finset.mem_toList,incidentSet,Finset.mem_image,Finset.mem_univ,true_and]
  apply exists_congr;intro x
  exact ((vertexCode old).apply_eq_iff_eq_symm_apply).trans Subtype.ext_iff

theorem vertex_bound {n r} (old : Bool→Finset (Site n)) :
    (graph r old).vertexCount≤3*(inventory r).length*(n*n) := by
  change Fintype.card ↥(pool (r:=r) old)≤_
  rw [Fintype.card_coe]
  apply (Finset.card_image_le).trans
  simp [Col]

def multiplicity {r} (i : Role r) : ℕ := if (finProdFinEquiv.symm i : Fin 2×Dir r).1=0 then 1 else 2

private theorem role_inj {r} {j j' : Fin 2} {d d' : Dir r} (h : slot j d=slot j' d') :
    j=j' ∧ d=d' := Prod.mk.inj (finProdFinEquiv.injective h)

private theorem filter_at {n r} (old : Bool→Finset (Site n)) (p : Site n) (j : Fin 2) (d : Dir r) :
    (incidentSet old p).filter (fun a=>(graph r old).vertexType a=slot j d) =
      if j=0 then {vertexCode old (vertexAt old p (.inl (),d))}
      else {vertexCode old (vertexAt old p (.inr false,d)),vertexCode old (vertexAt old p (.inr true,d))} := by
  let f := fun x : Col×Dir r=>vertexCode old (vertexAt old p x)
  have ht (x : Col×Dir r) : (graph r old).vertexType (f x)=role (resource old p x) := by
    change role ((vertexCode old).symm ((vertexCode old) _)).val=_
    rw [Equiv.symm_apply_apply];rfl
  have vl : (graph r old).vertexType (f (.inl (),d))=slot 0 d:=ht (.inl (),d)
  have va (t:Bool) : (graph r old).vertexType (f (.inr t,d))=slot 1 d:= (ht (.inr t,d)).trans (role_axis old d p t)
  ext a
  simp only [incidentSet,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨⟨k,e⟩,rfl⟩,he⟩
    change (graph r old).vertexType (f (k,e))=_ at he
    rw [ht] at he
    cases k with
    | inl u =>
      cases u
      obtain ⟨eq,ed⟩:=role_inj (show slot 0 e=slot j d from he)
      subst j;subst e;simp
    | inr t =>
      change role (axisAt old e p t)=_ at he
      rw [role_axis] at he
      obtain ⟨eq,ed⟩:=role_inj he
      subst j;subst e;cases t <;> simp
  · by_cases hj:j=0
    · subst j;simp only [if_true,Finset.mem_singleton];rintro rfl;exact ⟨⟨(.inl (),d),rfl⟩,vl⟩
    · have eq:j=1:=by fin_cases j <;> simp_all
      subst j;rw [if_neg (by decide : (1:Fin 2)≠0),Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl)
      · exact ⟨⟨(.inr false,d),rfl⟩,va false⟩
      · exact ⟨⟨(.inr true,d),rfl⟩,va true⟩

theorem fixed {n r} (old : Bool→Finset (Site n)) : (graph r old).FixedSlots multiplicity := by
  intro p i
  obtain ⟨⟨j,d⟩,rfl⟩:=finProdFinEquiv.surjective i
  change (incidentSet old p).toList.countP (fun v=>decide ((graph r old).vertexType v=slot j d))=_
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((Finset.nodup_toList _).filter _)]
  have eq : ((incidentSet old p).toList.filter (fun v=>decide ((graph r old).vertexType v=slot j d))).toFinset=
      (incidentSet old p).filter (fun v=>(graph r old).vertexType v=slot j d) := by ext;simp
  rw [eq,filter_at]
  have ne : vertexCode old (vertexAt old p (.inr false,d))≠vertexCode old (vertexAt old p (.inr true,d)) :=
    fun h=>different old d p (congrArg Subtype.val ((vertexCode old).injective h))
  fin_cases j <;> simp [multiplicity,ne]

end
end NoFourCircle.ThirdGraph
