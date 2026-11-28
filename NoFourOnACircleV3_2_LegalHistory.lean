import NoFourOnACircleV3_2_SignedIdentities
import NoFourOnACircleV3_2_SharedGate
import NoFourOnACircleV3_2_CutoffMoment
/-! # Exact merging of arbitrary repeated vacancy and common-line data in the leading law -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open AxisVacancy TwoAxisRoots FixedOrder TwoColourPopulation FirstSource FirstLineGraph
open RootTestGeometry JointPattern.Grid PaperScale SecondGeometry FirstDirections RowConditional SecondGraph
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem legal_history {n : ℕ} (m : Model) (dm : m.dirs=inventory (R n)) (z : TagPair)
    (ok : QueryCompatible n z.1 z.2) : History n m z.1.toList z.2.toList := by
  have inside (x : GridPoint) (h : x∈squarePoints n) : loc x∈grid n := by
    obtain ⟨q,rfl⟩:=(board_label n x).1 h
    let v := (finProdFinEquiv.symm q : Fin n × Fin n)
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨v.1.val,Finset.mem_range.mpr v.1.isLt,rfl⟩,
      Finset.mem_image.mpr ⟨v.2.val,Finset.mem_range.mpr v.2.isLt,rfl⟩⟩
  have inc (T : Finset ThirdLayer.Site) (leg : compatible n (directions (R n)) (T.image point)) :
      ∀x∈T.toList,x∈grid n := fun x hx=> inside (point x) (List.mem_toFinset.mp (leg.1 (Finset.mem_image_of_mem _ (Finset.mem_toList.mp hx))))
  have unique (T : Finset ThirdLayer.Site) (leg : compatible n (directions (R n)) (T.image point))
      (p) (d) (hd : d∈m.dirs) :
      ∀u∈T.toList,aligned d p u=true→∀v∈T.toList,aligned d p v=true→u=v := by
    have idset : (T.toList.map point).toFinset=T.image point := by ext x;simp
    have okT : compatible n (directions (R n)) (T.toList.map point).toFinset := idset ▸ leg
    have ids : (T.toList.map point).map loc=T.toList := by simp [List.map_map,show loc ∘ point=id from rfl]
    rw [←ids]
    exact actual_line_unique _ okT d (List.mem_toFinset.mpr (dm ▸ hd)) p
  refine ⟨inc _ ok.2.1,inc _ ok.2.2.1,?_,unique _ ok.2.1,unique _ ok.2.2.1⟩
  rw [heavy_eq m dm]
  intro a e he f hf eo en fo fn'
  by_contra ne
  apply distinct_forbidden a e f he hf ne z.1 z.2
  simpa [Finset.insert_eq_of_mem (Finset.mem_toList.mp eo),Finset.insert_eq_of_mem (Finset.mem_toList.mp en),
    Finset.insert_eq_of_mem (Finset.mem_toList.mp fo),Finset.insert_eq_of_mem (Finset.mem_toList.mp fn')] using ok

theorem leading_history_identity {n : ℕ} (m : Model) (dm : m.dirs=inventory (R n)) (α β H : ℚ) (P Q : Poly)
    (eq : ∀ S T,History n m S T→eval S T P=eval S T Q) :
    predicted P (leading n α β H)=predicted Q (leading n α β H) :=
  leading_identity n α β H P Q (fun s legal=>eq _ _ (legal_history m dm s legal))

private theorem canonical_vacancies (hb : ThirdLayer.Site→ThirdLayer.Site→Bool) (S T : List ThirdLayer.Site) (A B : List Axis) :
    ((A++B).toFinset.toList.map (vacancy hb S T)).prod=
      (A.map (vacancy hb S T)).prod*(B.map (vacancy hb S T)).prod := by
  calc _ = ((A++B).map (vacancy hb S T)).prod := by rw [vacancy_product,vacancy_product];simp
       _ = _ := by simp

/-- All unprescribed coincidences of queries and the compulsory shared
bisector are merged exactly, with arbitrary polynomial continuations. -/
theorem merge_gates_leading {n : ℕ} (m : Model) (dm : m.dirs=inventory (R n)) (α β H : ℚ)
    (A B : List Axis) (P Q : Poly) :
    let gate:=gatePoly (grid n) m.heavy
    let L:=leading n α β H
    predicted (times (gate A P) (gate B Q)) L=predicted (gate (A++B).toFinset.toList (times P Q)) L := by
  intro gate L
  apply leading_history_identity m dm α β H
  intro S T hist
  simp only [gate,eval_times,eval_gate _ _ _ _ hist.first hist.second hist.axes,canonical_vacancies]
  ring

theorem common_record (d : Direction) (p q : ThirdLayer.Site) (eq : aligned d p q=true) (S T : List ThirdLayer.Site) :
    actualRecord d p S T=actualRecord d q S T := by
  have same : aligned d p=aligned d q := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [aligned,decide_eq_true_eq] at eq ⊢
    constructor <;> intro h <;> linarith only [eq,h]
  simp [actualRecord,same]

/-- On a common line the two roots read exactly the one frozen record.
Their special response coefficients remain distinct; every coincident
old-axis query among the two lists is entered just once. The continuation
may contain all remaining probes and all other directions. -/
theorem frozen_common_leading {n : ℕ} (m : Model) (dm : m.dirs=inventory (R n)) (α β H : ℚ)
    (b : Direction) (hb : b∈m.dirs) (base p q : ThirdLayer.Site)
    (hp : aligned b base p=true) (hq : aligned b base q=true)
    (F : LineRecords.Record ThirdLayer.Site) (supported : supportedRecord ((grid n).filter (fun x=>aligned b base x=true)) F)
    (f g : LineRecords.Record ThirdLayer.Site→ℚ) (P : Poly) :
    let line:=fullLinePoly (grid n) m.heavy b
    let mark:=recordPoly ((grid n).filter (fun x=>aligned b base x=true)) F
    let L:=leading n α β H
    let axes:=(axisList p F++axisList q F).toFinset.toList
    predicted (times mark (times (line p f) (times (line q g) P))) L =
      predicted (times (mon ∅ ∅ (f F*g F)) (gatePoly (grid n) m.heavy axes (times mark P))) L := by
  intro line mark L axes
  apply leading_history_identity m dm α β H
  intro S T h
  simp only [line,mark,axes,eval_times,scalar_eval,eval_record _ _ _ b base h.first h.second (h.line₁ base b hb) (h.line₂ base b hb) _ supported,
    eval_full_line _ _ b p _ _ _ h.first h.second (h.line₁ p b hb) (h.line₂ p b hb) h.axes,
    eval_full_line _ _ b q _ _ _ h.first h.second (h.line₁ q b hb) (h.line₂ q b hb) h.axes,
    eval_gate _ _ _ _ h.first h.second h.axes,canonical_vacancies]
  by_cases hit : actualRecord b base S T=F
  · have one:=(common_record b base p hp S T).symm.trans hit
    have two:=(common_record b base q hq S T).symm.trans hit
    rw [if_pos hit,one,two];ring
  · rw [if_neg hit];ring

end
end NoFourCircle.ThirdLayer.PopulationTransfer
