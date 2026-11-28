import NoFourOnACircleV3_3_NibbleExponentialBounds

/-! Literal conditional degree tail for the actual compensated nibble.
The denominator below is the probability of survival in `drawChoices`,
not an assumed marginal or a separately chosen auxiliary law. -/
namespace NoFourCircle.NibbleConditionalSurvival
open NibbleScale NibbleSchedule NibbleProcess NibbleExponentialBounds
noncomputable section
set_option exponentiation.threshold 310000
set_option maxHeartbeats 600000

/-- A root survives exactly when its head coin is true and no currently
live edge incident with it is proposed. -/
def rootSurvives {G : FiniteTypedHypergraph} (state : State G) (v : G.Vertex) (b : Choices G) : Bool :=
  satisfies state.live (fun e=>if v∈G.verticesOf e then some false else none) b.propose &&
    satisfies (List.finRange G.vertexCount) (fun w=>if w=v then some true else none) b.heads

theorem rootSurvives_iff {G : FiniteTypedHypergraph} (state : State G) (v : G.Vertex) (b : Choices G) :
    rootSurvives state v b=true ↔ b.heads v=true ∧
      ∀ e∈state.live, v∈G.verticesOf e → b.propose e=false := by
  simp only [rootSurvives,Bool.and_eq_true,satisfies,List.all_eq_true]
  constructor
  · rintro ⟨he,hv⟩
    refine ⟨?_,?_⟩
    · have h:=hv v (by simp)
      simpa [Nibble.allows] using h
    · intro e hel inc
      have h:=he e hel
      simpa [inc,Nibble.allows] using h
  · rintro ⟨hv,he⟩
    constructor
    · intro e hel
      by_cases inc : v∈G.verticesOf e
      · simp [inc,Nibble.allows,he e hel inc]
      · simp [inc,Nibble.allows]
    · intro w _
      by_cases eq : w=v
      · subst w; simpa [Nibble.allows] using hv
      · simp [eq,Nibble.allows]

private theorem proposal_cylinder {G : FiniteTypedHypergraph} (es : List G.Edge) (v : G.Vertex) (p : ℚ) :
    Nibble.cylinder (es.map (fun e=>⟨p,if v∈G.verticesOf e then some false else none⟩)) =
      (1-p)^(es.countP (fun e=>decide (v∈G.verticesOf e))) := by
  induction es with
  | nil => simp [Nibble.cylinder]
  | cons e es ih =>
    rw [List.map_cons,Nibble.cylinder_cons,List.countP_cons]
    by_cases inc : v∈G.verticesOf e
    · simp [inc,ih,pow_succ,mul_comm]
    · simp [inc,ih]

private theorem head_cylinder {G : FiniteTypedHypergraph} (vs : List G.Vertex) (nd : vs.Nodup)
    (v : G.Vertex) (head : G.Vertex→ℚ) :
    Nibble.cylinder (vs.map (fun w=>⟨head w,if w=v then some true else none⟩)) =
      if v∈vs then head v else 1 := by
  induction vs with
  | nil => simp [Nibble.cylinder]
  | cons w vs ih =>
    rw [List.map_cons,Nibble.cylinder_cons]
    have pair:=List.nodup_cons.mp nd
    rw [ih pair.2]
    by_cases eq : w=v
    · subst w
      simp [pair.1]
    · have ne : v≠w:=Ne.symm eq
      simp [eq,ne]

theorem root_survival_mass {G : FiniteTypedHypergraph} (state : State G) (nd : state.live.Nodup)
    (r : Round G) (v : G.Vertex) :
    (drawChoices state r).expect (fun b=>indicator (rootSurvives state v b)) =
      r.head state v*(1-r.proposal)^liveDegree G state v := by
  have law:=drawChoices_cylinder state nd r
    (fun e=>if v∈G.verticesOf e then some false else none)
    (fun w=>if w=v then some true else none)
  change (drawChoices state r).expect (fun b=>indicator (rootSurvives state v b))=_ at law
  rw [Nibble.cylinder_append,proposal_cylinder,
    head_cylinder _ (List.nodup_finRange _) v (r.head state)] at law
  simpa only [List.mem_finRange,ite_true,liveDegree,mul_comm] using law

private theorem expect_le {A : Type} (tree : Draw A) (f g : A→ℚ) (h : ∀a,f a≤g a) :
    tree.expect f≤tree.expect g := by
  induction tree with
  | pure a => exact h a
  | flip p hp a b ha hb =>
    have l:=mul_le_mul_of_nonneg_left ha hp.1
    have r:=mul_le_mul_of_nonneg_left hb (show 0≤1-p by linarith only [hp.2])
    simp only [Draw.expect]
    linarith only [l,r]

/-- The literal conditional probability in the actual sampler, at any
legal incoming history. Both numerator and denominator are actual
`drawChoices` expectations. No equality of this compensated process with
the original, unrevised manuscript's real-power schedule is asserted. -/
theorem actual_conditional_vertex_exp {n : ℕ} (w : PaperScale.Window n)
    {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {R C : ℕ} (inp : Input G k θ D (PaperScale.B n) R C)
    (t : ℕ) (ht : t<numberOfRounds (PaperScale.B n)) (state : State G)
    (nd : state.live.Nodup) (cap : CheckedRound.Cap k θ D (PaperScale.B n) t state) (v : G.Vertex) :
    let r:=windowRound inp t ht
    let survival:=(drawChoices state r).expect (fun b=>indicator (rootSurvives state v b))
    let joint:=(drawChoices state r).expect (fun b=>indicator (rootSurvives state v b &&
      decide (r.nextCap v<(liveDegree G (step state b) v:ℚ))))
    0<survival ∧ (joint:ℝ)/(survival:ℝ)≤Real.exp (-(n:ℝ)^(55/100:ℝ)) := by
  let B:=PaperScale.B n
  let r:=windowRound inp t ht
  let pp:=CheckedRound.p G k θ D B t
  let qq:=q (canonicalSlots G k) θ ((1/(B:ℚ))^4) ((1/(B:ℚ))^5000) D t (G.vertexType v)
  let survival:=(drawChoices state r).expect (fun b=>indicator (rootSurvives state v b))
  let joint:=(drawChoices state r).expect (fun b=>indicator (rootSurvives state v b &&
    decide (r.nextCap v<(liveDegree G (step state b) v:ℚ))))
  let bad:=(drawChoices state r).expect (fun b=>indicator (decide (r.nextCap v<(liveDegree G (step state b) v:ℚ))))
  have env:=schedule_envelope (canonicalSlots G k) θ B R t D inp.base ht.le inp.logScale
    inp.rankCap inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
  obtain ⟨_,hp,_,qs,_,hu⟩:=env
  change 0≤pp ∧ pp<1 at hp
  have qlo:= (qs (G.vertexType v)).1
  change 1-2*(1/(B:ℚ))^3≤qq at qlo
  have half : 1≤2*qq:=by linarith only [qlo,hu.2]
  have positive : 0<qq:=by linarith only [half]
  have identity : survival=qq := by
    rw [show survival=(drawChoices state r).expect (fun b=>indicator (rootSurvives state v b)) from rfl,
      root_survival_mass state nd r v]
    exact exact_compensation pp _ _ hp positive.le (cap v)
  have sp : 0<survival:=identity ▸ positive
  have dom : joint≤bad := by
    apply expect_le
    intro b
    change indicator (_&&_) ≤ indicator _
    cases rootSurvives state v b <;>
      cases decide (r.nextCap v<(liveDegree G (step state b) v:ℚ)) <;> norm_num [indicator]
  have comparison:=draw_degree_to_product G state nd r v (r.nextCap v)
  have raw:=sharper_vertex_quantified inp t ht state nd cap v
  have tail : (2:ℚ)^(B^57341)*joint≤1*(2:ℚ)^(B^55011) := by
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left dom (by positivity)).trans
      ((mul_le_mul_of_nonneg_left comparison (by positivity)).trans raw)
  have base : 1≤((((2*B^100006)^1:ℕ):ℚ))*survival := by
    rw [pow_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,identity]
    have power : (1:ℚ)≤(B:ℚ)^100006 := one_le_pow₀ (by exact_mod_cast (show 1≤B by have:=inp.base; omega))
    have grow:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left power (by norm_num : (0:ℚ)≤2)) positive.le
    norm_num only [mul_one] at grow
    exact half.trans grow
  have ex:=relative_exp_bound (V:=1) (s:=1) w
    (Nat.one_le_pow _ _ (by have:=w.base; omega))
    (Nat.one_le_pow _ _ (by have:=w.base; omega)) joint survival tail base
  change 0<survival ∧ (joint:ℝ)/(survival:ℝ)≤Real.exp (-(n:ℝ)^(55/100:ℝ))
  refine ⟨sp,?_⟩
  exact (div_le_iff₀ (by exact_mod_cast sp : (0:ℝ)<survival)).mpr ex

end
end NoFourCircle.NibbleConditionalSurvival
