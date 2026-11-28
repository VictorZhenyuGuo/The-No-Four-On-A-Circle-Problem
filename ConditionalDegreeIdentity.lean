import NoFourOnACircleV3_3_NibbleConditionalSurvival

/-! The normalized conditional mean in Section 2 and Appendix A, written
with numerator and denominator both taken in the actual sampling tree. -/
namespace NoFourCircle.ConditionalDegreeIdentity
open NibbleProcess NibbleConditionalSurvival
noncomputable section

private theorem indices {α : Type} (xs : List α) :
    (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem <;> simp

private theorem edge_mass {G : FiniteTypedHypergraph} (s : State G) (nd : s.live.Nodup)
    (r : Round G) (hp : r.proposal < 1) (i : (residual G s).Edge)
    (hne : G.verticesOf (s.live.get i) ≠ []) :
    (drawChoices s r).expect (fun b => indicator (decide (s.live.get i ∈ (step s b).live))) =
      Nibble.survives (residual G s) r.proposal (G.verticesOf (s.live.get i)) (r.head s) := by
  classical
  let e := s.live.get i
  let U := G.verticesOf e
  let Q := Nibble.product (U.map (fun v => r.head s v * (1-r.proposal)^liveDegree G s v))
  have inside : e ∈ s.live := List.get_mem _ _
  have law := actual_assignment_identity G s nd r [e] (fun _ => false) Q
    (by simp [FiniteTypedHypergraph.IsMatching]) (by simpa using inside) (by simpa using hne)
    (by simp) (by simp [Q,U])
  have ev (b : Choices G) : assigned s b [e] (fun _ => false) ↔ e ∈ (step s b).live := by
    simpa [NibbleProcess.gate] using (gate_iff_assigned s b [] [e] (by simpa using inside) (by simp)).symm
  have zero (xs : List G.Edge) : xs.countP (fun _ => false) = 0 := by
    induction xs <;> simp_all
  simp [ev,zero,targetVertices] at law
  have cor := Nibble.survival_correction (residual G s) r.proposal U (r.head s)
  have flat := congrArg (fun l => (l.map (fun f => Nibble.contacts G U f - 1)).sum) (indices s.live)
  have exc : Nibble.overlapExcess (residual G s) U = liveExcess G s U := by
    simpa only [Nibble.overlapExcess,liveExcess,List.map_map,Function.comp_def] using flat
  rw [exc] at cor
  have prod : Nibble.product (U.map (Nibble.marginal (residual G s) r.proposal (r.head s))) = Q := by
    unfold Q
    congr 1
    apply List.map_congr_left
    intro w _
    simp [Nibble.marginal,residual_degree]
  rw [prod] at cor
  have h : (drawChoices s r).expect (fun b => indicator (decide (e∈(step s b).live))) *
      (1-r.proposal)^liveExcess G s U = Q := law
  exact mul_right_cancel₀ (pow_ne_zero _ (ne_of_gt (sub_pos.mpr hp))) (h.trans cor.symm)

private theorem expect_sum {A B : Type} (tree : Draw A) (xs : List B) (f : A → B → ℚ) :
    tree.expect (fun a => (xs.map (f a)).sum) = (xs.map (fun b => tree.expect (fun a => f a b))).sum := by
  induction tree with
  | pure a => rfl
  | flip p hp l r hl hr =>
    simp only [Draw.expect,hl,hr]
    clear hl hr
    induction xs with
    | nil => simp
    | cons x xs h => simp only [List.map_cons,List.sum_cons,mul_add] at *; linarith

private theorem count_intersection {A : Type} (xs : List A) (keep meets : A → Bool) :
    (((xs.filter keep).countP meets : ℕ) : ℚ) = ((xs.filter meets).map (fun a => indicator (keep a))).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases hk : keep a <;> cases hm : meets a <;> simp [hk,hm,ih,indicator,add_comm]

/-- The degree of a surviving root, averaged in the actual draw and
divided by the actual probability of survival, agrees with the sum of
incident edge-survival probabilities used in the capacity estimate. -/
theorem actual_conditional_mean {G : FiniteTypedHypergraph} (s : State G) (nd : s.live.Nodup)
    (r : Round G) (hp : r.proposal < 1) (v : G.Vertex)
    (positive : 0 < (drawChoices s r).expect (fun b => indicator (rootSurvives s v b))) :
    let tree := drawChoices s r
    let d := fun b => (liveDegree G (step s b) v : ℚ)
    0 < tree.expect (fun b => indicator (rootSurvives s v b)) ∧
    tree.expect (fun b => if rootSurvives s v b then d b else 0) /
      tree.expect (fun b => indicator (rootSurvives s v b)) =
      Nibble.conditionalDegree (residual G s) r.proposal (r.head s) v := by
  classical
  refine ⟨positive,?_⟩
  dsimp only
  let H := residual G s
  let es := Nibble.through H v
  have point (b : Choices G) :
      (if rootSurvives s v b then (liveDegree G (step s b) v : ℚ) else 0) =
        (es.map (fun i => indicator (decide (s.live.get i ∈ (step s b).live)))).sum := by
    have proj := congrArg (List.filter (fun e => decide (v∈G.verticesOf e))) (indices s.live)
    rw [List.filter_map] at proj
    change es.map s.live.get = s.live.filter (fun e => decide (v∈G.verticesOf e)) at proj
    have intersection := count_intersection s.live (fun e => decide (Survive (Proposed s.live b) b e))
        (fun e => decide (v∈G.verticesOf e))
    change (liveDegree G (step s b) v : ℚ) = _ at intersection
    rw [←proj,List.map_map] at intersection
    have member (i : H.Edge) : s.live.get i ∈ (step s b).live ↔ Survive (Proposed s.live b) b (s.live.get i) := by
      simp [step]
    simp only [member,Function.comp_def] at *
    split
    · exact intersection
    · rename_i dead
      symm
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have inc : v ∈ G.verticesOf (s.live.get i) := of_decide_eq_true (List.mem_filter.mp hi).2
      have kill : ¬Survive (Proposed s.live b) b (s.live.get i) := by
        intro alive
        apply dead
        apply (rootSurvives_iff s v b).mpr
        refine ⟨alive.2.1 v inc,?_⟩
        intro f hf hits
        cases choice : b.propose f with
        | false => rfl
        | true => exact False.elim (alive.2.2 f (List.mem_filter.mpr ⟨hf,choice⟩) v inc hits)
      rw [decide_eq_false kill]; rfl
  simp only [point]
  rw [expect_sum,root_survival_mass s nd r v,Nibble.conditionalDegree,Nibble.survives_single]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have inc : v ∈ G.verticesOf (s.live.get i) := of_decide_eq_true (List.mem_filter.mp hi).2
    exact edge_mass s nd r hp i (List.ne_nil_of_mem inc)
  · simp [Nibble.marginal,residual_degree]

end
end NoFourCircle.ConditionalDegreeIdentity
