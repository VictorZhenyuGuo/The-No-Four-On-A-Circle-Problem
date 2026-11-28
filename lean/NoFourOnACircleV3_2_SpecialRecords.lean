import NoFourOnACircleV3_2_RecordPoly
/-! # Full vacancy-gated response at a special line -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open AxisVacancy TwoAxisRoots LineRecords
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

def packRecord : Option Site × Option Site → Record Site
  | (none,none) => .empty
  | (some x,none) => .first x
  | (none,some y) => .second y
  | (some x,some y) => .both x y

theorem unpack_pack (q : Option Site × Option Site) : unpackRecord (packRecord q)=q := by
  obtain ⟨a,b⟩ := q; cases a <;> cases b <;> rfl
private theorem pack_unpack (r : Record Site) : packRecord (unpackRecord r)=r := by cases r <;> rfl

def axisList (p : Site) (r : Record Site) : List Axis :=
  (((unpackRecord r).1.toList++(unpackRecord r).2.toList).filter (fun u=>decide (u≠p))).map (ProbeGraph.axisOf p)

theorem axis_length (p : Site) (r : Record Site) : (axisList p r).length≤2 := by
  rw [axisList,List.length_map]
  apply (List.length_filter_le _ _).trans
  cases r <;> simp [unpackRecord]

def gatePoly (board : Finset Site) (heavy : Site→Site→Bool) (axes : List Axis) (P : Poly) : Poly :=
  axes.foldr (fun a Q=>times (vacancyPoly board heavy a) Q) P

private theorem vacancy_degree (board : Finset Site) (heavy : Site→Site→Bool) (a : Axis) :
    bounded (vacancyPoly board heavy a) 2 := by
  intro t ht
  change t∈(⟨∅,∅,1⟩ :: neg (occupancyPoly board heavy a)) at ht
  rcases List.mem_cons.mp ht with rfl|ht
  · simp [charge]
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
    simp [charge]

theorem gate_degree (board : Finset Site) (heavy : Site→Site→Bool) (axes : List Axis)
    (P : Poly) (b : ℕ) (hp : bounded P b) : bounded (gatePoly board heavy axes P) (b+2*axes.length) := by
  induction axes with
  | nil => simpa [gatePoly] using hp
  | cons a l ih =>
    simpa only [gatePoly,List.foldr_cons,List.length_cons,Nat.mul_succ,Nat.add_comm 2,Nat.add_assoc]
      using times_degree (vacancy_degree board heavy a) ih

theorem eval_gate (board : Finset Site) (heavy : Site→Site→Bool) (S T : List Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) (axes : List Axis) (P : Poly) :
    eval S T (gatePoly board heavy axes P)=(axes.map (vacancy heavy S T)).prod*eval S T P := by
  induction axes with
  | nil => simp [gatePoly]
  | cons a l ih =>
    change eval S T (times (vacancyPoly board heavy a) (gatePoly board heavy l P))=_
    rw [eval_times,eval_vacancy _ _ _ _ _ hS hT (uniq a),ih]
    simp [mul_assoc]

def choices (line : Finset Site) : Finset (Option Site × Option Site) :=
  let opts := insert none (line.image some)
  opts ×ˢ opts

private theorem in_options {line : Finset Site} {o : Option Site} :
    o∈insert none (line.image some) ↔ ∀x,o=some x→x∈line := by
  cases o <;> simp

private theorem in_choices {line : Finset Site} {q : Option Site×Option Site} :
    q∈choices line ↔ supportedRecord line (packRecord q) := by
  rw [choices,Finset.mem_product,supportedRecord,unpack_pack,in_options,in_options]

private theorem observed_supported (board : Finset Site) (S T : List Site) (d : Direction) (p : Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board) :
    supportedRecord (board.filter (fun x=>aligned d p x=true)) (actualRecord d p S T) := by
  have obs : unpackRecord (actualRecord d p S T)=(S.find? (aligned d p),T.find? (aligned d p)) := by
    unfold actualRecord
    cases S.find? _ <;> cases T.find? _ <;> rfl
  rw [supportedRecord,obs]
  exact ⟨fun _ h=>Finset.mem_filter.mpr ⟨hS _ (List.mem_of_find?_eq_some h),List.find?_some h⟩,
    fun _ h=>Finset.mem_filter.mpr ⟨hT _ (List.mem_of_find?_eq_some h),List.find?_some h⟩⟩

private theorem eval_scalar (S T : List Site) (c : ℚ) : eval S T (mon ∅ ∅ c)=c := by
  simp only [eval,mon,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  unfold score
  split
  · rfl
  · rename_i err
    change ¬ ((∀p∈(∅:Finset Site),p∈S) ∧ (∀p∈(∅:Finset Site),p∈T)) at err
    simp at err

def fullLinePoly (board : Finset Site) (heavy : Site→Site→Bool) (d : Direction) (p : Site)
    (response : Record Site→ℚ) : Poly :=
  let line := board.filter (fun x=>aligned d p x=true)
  (choices line).toList.flatMap (fun q=>
    let r := packRecord q
    times (mon ∅ ∅ (response r)) (gatePoly board heavy (axisList p r) (recordPoly line r)))

/-- A complete response retains its two marks and at most two queried
old chords. The degree bound is independent of the line length. -/
theorem full_line_degree (board : Finset Site) (heavy : Site→Site→Bool) (d : Direction) (p : Site)
    (response : Record Site→ℚ) : bounded (fullLinePoly board heavy d p response) 6 := by
  let line := board.filter (fun x=>aligned d p x=true)
  intro t ht
  obtain ⟨q,_,ht⟩ := List.mem_flatMap.mp ht
  let r := packRecord q
  have hconst : bounded (mon ∅ ∅ (response r)) 0 := by
    intro z hz; obtain rfl := List.mem_singleton.mp hz; simp [charge]
  have h := times_degree hconst (gate_degree board heavy (axisList p r) (recordPoly line r) 2 (record_degree _ _)) t ht
  have bound := axis_length p r
  omega

private theorem flat_eval {A : Type} (L : List A) (P : A→Poly) (S T : List Site) :
    eval S T (L.flatMap P)=(L.map (fun x=>eval S T (P x))).sum := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,eval,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

/-- The full signed expansion equals the actual line-record response
times the vacancy trials associated to precisely the recorded marks. -/
theorem eval_full_line (board : Finset Site) (heavy : Site→Site→Bool) (d : Direction) (p : Site)
    (response : Record Site→ℚ) (S T : List Site) (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (oneS : ∀x∈S, aligned d p x=true →∀y∈S,aligned d p y=true→x=y)
    (oneT : ∀x∈T, aligned d p x=true →∀y∈T,aligned d p y=true→x=y)
    (uniq : ∀a,∀e∈reflectedPairs board heavy a,∀f∈reflectedPairs board heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) :
    let r:=actualRecord d p S T
    eval S T (fullLinePoly board heavy d p response)=response r*((axisList p r).map (vacancy heavy S T)).prod := by
  intro r
  let line := board.filter (fun x=>aligned d p x=true)
  have obs : unpackRecord r∈choices line := in_choices.mpr ((pack_unpack r).symm ▸ observed_supported board S T d p hS hT)
  rw [fullLinePoly,flat_eval,←List.sum_toFinset _ (choices line).nodup_toList,Finset.toList_toFinset]
  rw [Finset.sum_eq_single (unpackRecord r)]
  · rw [pack_unpack,eval_times,eval_scalar,eval_gate _ _ _ _ hS hT uniq,
      eval_record S T board d p hS hT oneS oneT _ (observed_supported board S T d p hS hT)]
    simp only [show actualRecord d p S T=r from rfl,if_true,mul_one]
  · intro q hq neq
    have notr : actualRecord d p S T≠packRecord q := fun h=>neq ((unpack_pack q).symm.trans (congrArg unpackRecord h.symm))
    rw [eval_times,eval_gate _ _ _ _ hS hT uniq,eval_record S T board d p hS hT oneS oneT _ (in_choices.mp hq),
      if_neg notr,mul_zero,mul_zero]
  · exact fun h=>(h obs).elim

end
end NoFourCircle.ThirdLayer.FixedOrder
