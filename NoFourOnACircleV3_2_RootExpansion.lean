import NoFourOnACircleV3_2_SpecialRecords
/-! # Pointwise connection of the recorded line factors to the third-layer weight -/
namespace NoFourCircle.ThirdLayer.FixedOrder
open AxisVacancy TwoAxisRoots LineRecords
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem find_eq (G : List Site) (d : Direction) (p x : Site)
    (one : ∀u∈G,aligned d p u=true →∀v∈G,aligned d p v=true →u=v) :
    G.find? (aligned d p)=some x ↔ x∈G ∧ aligned d p x=true := by
  refine ⟨fun h=>⟨List.mem_of_find?_eq_some h,List.find?_some h⟩,?_⟩
  rintro ⟨hx,al⟩
  cases h : G.find? (aligned d p) with
  | none =>
    have z := List.find?_eq_none.mp h x hx
    simp [al] at z
  | some u => exact congrArg some (one u (List.mem_of_find?_eq_some h) (List.find?_some h) x hx al)

private theorem observed_pair (S T : List Site) (d : Direction) (p : Site) :
    unpackRecord (actualRecord d p S T)=(S.find? (aligned d p),T.find? (aligned d p)) := by
  unfold actualRecord
  cases S.find? _ <;> cases T.find? _ <;> rfl

private theorem in_record_axes (S T : List Site) (d : Direction) (p : Site) (a : Axis)
    (oneS : ∀u∈S,aligned d p u=true →∀v∈S,aligned d p v=true →u=v)
    (oneT : ∀u∈T,aligned d p u=true →∀v∈T,aligned d p v=true →u=v) :
    a∈axisList p (actualRecord d p S T) ↔
      ∃u∈S++T,u≠p ∧ aligned d p u=true ∧ ProbeGraph.axisOf p u=a := by
  simp only [axisList,observed_pair,List.mem_map,List.mem_filter,List.mem_append,Option.mem_toList,
    decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨hs|ht,ne⟩,eq⟩
    · exact ⟨u,Or.inl ((find_eq S d p u oneS).1 hs).1,ne,((find_eq S d p u oneS).1 hs).2,eq⟩
    · exact ⟨u,Or.inr ((find_eq T d p u oneT).1 ht).1,ne,((find_eq T d p u oneT).1 ht).2,eq⟩
  · rintro ⟨u,h|h,ne,al,eq⟩
    · exact ⟨u,⟨Or.inl ((find_eq S d p u oneS).2 ⟨h,al⟩),ne⟩,eq⟩
    · exact ⟨u,⟨Or.inr ((find_eq T d p u oneT).2 ⟨h,al⟩),ne⟩,eq⟩

def observedAxes (m : Model) (p : Site) (S T : List Site) : List Axis :=
  m.dirs.flatMap (fun d=>axisList p (actualRecord d p S T))

theorem recorded_axes (m : Model) (p : Site) (S T : List Site) (a : Axis)
    (oneS : ∀d∈m.dirs,∀u∈S,aligned d p u=true →∀v∈S,aligned d p v=true →u=v)
    (oneT : ∀d∈m.dirs,∀u∈T,aligned d p u=true →∀v∈T,aligned d p v=true →u=v) :
    a∈observedAxes m p S T ↔ requiresAxis m.heavy (S++T) p a := by
  simp only [observedAxes,List.mem_flatMap,requiresAxis,Model.heavy,List.any_eq_true]
  constructor
  · rintro ⟨d,hd,am⟩
    obtain ⟨u,hu,hn,al,ax⟩ := (in_record_axes S T d p a (oneS d hd) (oneT d hd)).1 am
    exact ⟨u,hu,hn,⟨d,hd,al⟩,ax⟩
  · rintro ⟨u,hu,hn,⟨d,hd,al⟩,ax⟩
    exact ⟨d,hd,(in_record_axes S T d p a (oneS d hd) (oneT d hd)).2 ⟨u,hu,hn,al,ax⟩⟩

theorem vacancy_product (heavy : Site→Site→Bool) (S T : List Site) (axes : List Axis) :
    (axes.map (vacancy heavy S T)).prod=if ∃a∈axes,occupied heavy S T a then 0 else 1 := by
  induction axes with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    by_cases h : occupied heavy S T a
    · rw [show vacancy heavy S T a=0 from if_pos h,zero_mul,if_pos ⟨a,List.mem_cons_self,h⟩]
    · rw [show vacancy heavy S T a=1 from if_neg h,one_mul]
      by_cases g : ∃b∈l,occupied heavy S T b
      · obtain ⟨b,hb,occ⟩ := g
        rw [if_pos ⟨b,hb,occ⟩,if_pos ⟨b,List.mem_cons_of_mem a hb,occ⟩]
      · have no : ¬∃b∈a::l,occupied heavy S T b := by
          rintro ⟨b,bm,occ⟩
          rcases List.mem_cons.mp bm with rfl|bm
          · exact h occ
          · exact g ⟨b,bm,occ⟩
        rw [if_neg g,if_neg no]

/-- Multiplicity poses no issue: the recorded product has the exact
historical gate, including equal queried bisectors. -/
theorem actual_observed_axes (m : Model) (p : Site) (S T : List Site)
    (oneS : ∀d∈m.dirs,∀u∈S,aligned d p u=true →∀v∈S,aligned d p v=true →u=v)
    (oneT : ∀d∈m.dirs,∀u∈T,aligned d p u=true →∀v∈T,aligned d p v=true →u=v) :
    m.actual S T p=(if p∈S++T then (0:ℚ) else 1)*m.raw S T p*
      ((observedAxes m p S T).map (vacancy m.heavy S T)).prod := by
  rw [vacancy_product]
  have eqv : (∃a∈observedAxes m p S T,occupied m.heavy S T a) ↔
      ∃a,requiresAxis m.heavy (S++T) p a ∧ occupied m.heavy S T a := by
    simp only [recorded_axes m p S T _ oneS oneT]
  unfold Model.actual weight
  by_cases a : p∈S++T <;> by_cases b : ∃x,requiresAxis m.heavy (S++T) p x ∧ occupied m.heavy S T x <;>
    simp [eqv,a,b]

def lineProduct (m : Model) (board : Finset Site) (p : Site) (lines : List Direction) :=
  lines.foldr (fun d P=>times (fullLinePoly board m.heavy d p (fun r=>m.response d p r false none)) P) (mon ∅ ∅ 1)

theorem line_product_degree (m : Model) (board : Finset Site) (p : Site) (lines : List Direction) :
    bounded (lineProduct m board p lines) (6*lines.length) := by
  induction lines with
  | nil =>
    intro t ht;obtain rfl:=List.mem_singleton.mp ht; simp [charge]
  | cons d ds ih =>
    simpa only [lineProduct,List.foldr_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      using times_degree (full_line_degree board m.heavy d p (fun r=>m.response d p r false none)) ih

private theorem prod_concat_map {A B : Type} (xs : List A) (f : A→List B) (g : B→ℚ) :
    ((xs.flatMap f).map g).prod=(xs.map (fun x=>((f x).map g).prod)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem eval_line_product (m : Model) (board : Finset Site) (p : Site) (S T : List Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board m.heavy a,∀f∈reflectedPairs board m.heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) (lines : List Direction)
    (oneS : ∀d∈lines,∀u∈S,aligned d p u=true →∀v∈S,aligned d p v=true →u=v)
    (oneT : ∀d∈lines,∀u∈T,aligned d p u=true →∀v∈T,aligned d p v=true →u=v) :
    eval S T (lineProduct m board p lines)=
      Nibble.product (lines.map (fun d=>m.response d p (actualRecord d p S T) false none)) *
      ((lines.flatMap (fun d=>axisList p (actualRecord d p S T))).map (vacancy m.heavy S T)).prod := by
  rw [prod_concat_map]
  induction lines with
  | nil =>
    change eval S T (mon ∅ ∅ 1)=_ 
    simp only [eval,mon,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Nibble.product,List.prod_nil,mul_one]
    unfold score
    split
    · rfl
    · rename_i no
      change ¬ ((∀q∈(∅:Finset Site),q∈S) ∧ (∀q∈(∅:Finset Site),q∈T)) at no
      simp at no
  | cons d ds ih =>
    have tail:=ih (fun e he=>oneS e (List.mem_cons_of_mem d he)) (fun e he=>oneT e (List.mem_cons_of_mem d he))
    change eval S T (times _ (lineProduct m board p ds))=_
    rw [eval_times,eval_full_line _ _ _ _ _ S T hS hT (oneS d List.mem_cons_self)
      (oneT d List.mem_cons_self) uniq,tail]
    simp only [List.map_cons,Nibble.product,List.prod_cons]
    ring

/-- All recorded weights and their true vacancy gates are a literal
polynomial in the old-site indicators. Cross-direction or cross-root
coincidences are retained by the union operation in polynomial products. -/
theorem actual_as_polynomial (m : Model) (board : Finset Site) (p : Site) (S T : List Site)
    (hS : ∀x∈S,x∈board) (hT : ∀x∈T,x∈board)
    (uniq : ∀a,∀e∈reflectedPairs board m.heavy a,∀f∈reflectedPairs board m.heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f)
    (oneS : ∀d∈m.dirs,∀u∈S,aligned d p u=true →∀v∈S,aligned d p v=true →u=v)
    (oneT : ∀d∈m.dirs,∀u∈T,aligned d p u=true →∀v∈T,aligned d p v=true →u=v) :
    m.actual S T p=(if p∈S++T then (0:ℚ) else 1)*eval S T (lineProduct m board p m.dirs)/(2*m.G p) := by
  rw [actual_observed_axes m p S T oneS oneT,eval_line_product m board p S T hS hT uniq m.dirs oneS oneT]
  unfold Model.raw observedAxes
  ring

end
end NoFourCircle.ThirdLayer.FixedOrder
