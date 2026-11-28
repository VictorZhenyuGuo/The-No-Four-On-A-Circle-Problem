import NoFourOnACircleV3_3_NibbleExponentialBounds

/-! Section 2 and Appendix A of the 3.3.4 paper use the larger integer
execution cutoff throughout the one-round target calculation. These
corollaries expose that cutoff directly for the checked probability
of the actual finite random process, including empty target lists. -/

namespace NoFourCircle.ExecutionRange
open NibbleScale NibbleSchedule NibbleProcess NibbleExponentialBounds
noncomputable section
set_option exponentiation.threshold 310000
set_option maxHeartbeats 1400000

private instance {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) (due future : List G.Edge) :
    Decidable (NibbleProcess.gate s b due future) := by unfold NibbleProcess.gate; infer_instance

private theorem window_one {n : ℕ} (w : PaperScale.Window n) : (1:ℝ)≤n := by
  have np : 0<n := by
    by_contra! h
    have eq : n=0:=by omega
    have low:=w.base
    rw [eq] at low
    norm_num [PaperScale.B,PaperScale.x] at low
  exact_mod_cast np

/-- Even after dividing by an entire prescribed target-round baseline,
including all s surviving targets, the degree-check loss is exp(-n^0.2).
The count of due targets may be any u<=s. -/
theorem target_check_loss_on_execution_range {n : ℕ} (w : PaperScale.Window n)
    {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {R C : ℕ} (inp : Input G k θ D (PaperScale.B n) R C) (vertices : G.vertexCount≤n^3)
    (t : ℕ) (ht : t<numberOfRounds (PaperScale.B n)) (state : State G)
    (nd : state.live.Nodup) (cap : CheckedRound.Cap k θ D (PaperScale.B n) t state)
    (s u : ℕ) (su : u≤s) (size : s ≤ (PaperScale.B n)^10001) :
    let r:=windowRound inp t ht
    let W:=CheckedRound.p G k θ D (PaperScale.B n) t^u * CheckedRound.Q G k θ D (PaperScale.B n) t^s
    (((drawChoices state r).expect (fun b=>indicator (!(degreeCheck (step state b) r.nextCap)))):ℝ)
      ≤Real.exp (-(n:ℝ)^(1/5:ℝ))*(W:ℝ) := by
  let B:=PaperScale.B n
  let pp:=CheckedRound.p G k θ D B t
  let qq:=CheckedRound.Q G k θ D B t
  let W:=pp^u*qq^s
  let r:=windowRound inp t ht
  let bad:=(drawChoices state r).expect (fun b=>indicator (!(degreeCheck (step state b) r.nextCap)))
  have env:=schedule_envelope (canonicalSlots G k) θ B R t D inp.base ht.le inp.logScale
    inp.rankCap inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
  obtain ⟨pr,hp,_,_,hQ,_⟩:=env
  change scale B (-100006)≤pp ∧ pp≤scale B (-97348) at pr
  change 0≤pp ∧ pp<1 at hp
  change 1≤2*qq ∧ qq≤1 at hQ
  have qq0 : 0≤qq:=by linarith only [hQ.1]
  have bp : (0:ℚ)<B:=by exact_mod_cast (show 0<B by have:=inp.base; omega)
  have lower : 1≤((B^100006:ℕ):ℚ)*pp := by
    have l : ((B:ℚ)^100006)⁻¹≤pp := by simpa only [scale,zpow_neg,zpow_natCast] using pr.1
    have h:=(inv_le_iff_one_le_mul₀ (pow_pos bp _)).mp l
    simpa only [Nat.cast_pow,mul_comm pp] using h
  have floor:=assignment_mass_floor B s u s su le_rfl pp qq ⟨hp.1,hp.2.le⟩ ⟨qq0,hQ.2⟩ lower hQ.1
  have raw:=sharper_stop_quantified inp t ht state nd cap
  have ex:=relative_exp_bound w (w.vertex_bound vertices) size bad W raw floor
  have powers:=Real.rpow_le_rpow_of_exponent_le (window_one w) (show (1/5:ℝ)≤55/100 by norm_num)
  have W0 : (0:ℝ)≤(W:ℝ):=by exact_mod_cast (mul_nonneg (pow_nonneg hp.1 u) (pow_nonneg qq0 s))
  exact ex.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg powers)) W0)

private theorem count_due {α : Type} [DecidableEq α] (live due : List α) (ld : live.Nodup)
    (nd : due.Nodup) (h : ∀ e∈due,e∈live) :
    live.countP (fun e=>decide (e∈due))=due.length := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (ld.sublist List.filter_sublist) nd).mpr
  intro a
  simp only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  exact h a

/-- Exact one-round target-cylinder statement with the exponentially small
cost of the degree check. Multiplying by the positive overlap correction Z
expresses the pre-check probability as W/Z, exactly as in the paper. -/
theorem target_checked_on_execution_range {n : ℕ} (w : PaperScale.Window n)
    {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {R C : ℕ} (inp : Input G k θ D (PaperScale.B n) R C) (vertices : G.vertexCount≤n^3)
    (t : ℕ) (ht : t<numberOfRounds (PaperScale.B n)) (state : State G) (sound : Sound state)
    (cap : CheckedRound.Cap k θ D (PaperScale.B n) t state) (due later : List G.Edge)
    (matching : G.IsMatching (due++later)) (live : ∀e∈due++later,e∈state.live)
    (size : (due++later).length ≤ (PaperScale.B n)^10001) :
    let r:=windowRound inp t ht
    let W:=CheckedRound.p G k θ D (PaperScale.B n) t^due.length *
      CheckedRound.Q G k θ D (PaperScale.B n) t^(due++later).length
    let Z:=(1-r.proposal)^(due.length+liveExcess G state (targetVertices G (due++later)))
    let checked:=(drawChoices state r).expect (fun x=>
      indicator (degreeCheck (step state x) r.nextCap && decide (NibbleProcess.gate state x due later)))
    0<(Z:ℝ) ∧ (1-Real.exp (-(n:ℝ)^(1/5:ℝ)))*(W:ℝ)≤(checked:ℝ)*(Z:ℝ) ∧
      (checked:ℝ)*(Z:ℝ)≤(W:ℝ) := by
  let B:=PaperScale.B n
  let pp:=CheckedRound.p G k θ D B t
  let qq:=CheckedRound.Q G k θ D B t
  let W:=pp^due.length*qq^(due++later).length
  let r:=windowRound inp t ht
  let bad:=(drawChoices state r).expect (fun x=>indicator (!(degreeCheck (step state x) r.nextCap)))
  have env:=schedule_envelope (canonicalSlots G k) θ B R t D inp.base ht.le inp.logScale
    inp.rankCap inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
  obtain ⟨pr,hp,_,qs,hQ,hu⟩:=env
  change scale B (-100006)≤pp ∧ pp≤scale B (-97348) at pr
  change 0≤pp ∧ pp<1 at hp
  change 1≤2*qq ∧ qq≤1 at hQ
  have bp : (0:ℚ)<B:=by exact_mod_cast (show 0<B by have:=inp.base; omega)
  have pp0 : 0<pp:=(zpow_pos bp _).trans_le pr.1
  have qq0 : 0<qq:=by linarith only [hQ.1]
  have Wpos : 0<W:=mul_pos (pow_pos pp0 _) (pow_pos qq0 _)
  have ncount:=count_due state.live due sound.2.1 (List.nodup_append.mp matching.1).1
    (fun e he=>live e (List.mem_append_left _ he))
  have common:=round_common_marginals G k inp.fixed θ ((CheckedRound.b B)^4) ((CheckedRound.b B)^5000)
    D t hp state cap (fun i=>by have h:=(qs i).1; linarith only [h,hu.2])
  have raw:=checked_cylinder G state sound r due later qq W bad Wpos matching live
    (by
      intro e _ empty
      have len:=length_of_fixed G k inp.fixed e
      rw [empty] at len
      have h:=inp.rankPos
      simp only [List.length_nil] at len
      omega)
    (fun e _=>common e) (by rw [ncount]; rfl) (le_refl _)
  rw [ncount] at raw
  have lo:=raw.1
  have hi:=raw.2
  change (1-bad/W)*W≤_ at lo
  rw [sub_mul,one_mul,div_mul_cancel₀ _ Wpos.ne'] at lo
  let Z:=(1-r.proposal)^(due.length+liveExcess G state (targetVertices G (due++later)))
  let chk:=(drawChoices state r).expect (fun x=>
    indicator (degreeCheck (step state x) r.nextCap && decide (NibbleProcess.gate state x due later)))
  change W-bad≤chk*Z at lo
  change chk*Z≤W at hi
  have LR : (W:ℝ)-(bad:ℝ)≤(chk:ℝ)*(Z:ℝ) := by exact_mod_cast lo
  have UR : (chk:ℝ)*(Z:ℝ)≤(W:ℝ) := by exact_mod_cast hi
  have loss:=target_check_loss_on_execution_range w inp vertices t ht state sound.2.1 cap
    (due++later).length due.length (by simp) size
  change (bad:ℝ)≤Real.exp (-(n:ℝ)^(1/5:ℝ))*(W:ℝ) at loss
  change 0<(Z:ℝ) ∧ (1-Real.exp (-(n:ℝ)^(1/5:ℝ)))*(W:ℝ)≤(chk:ℝ)*(Z:ℝ) ∧
    (chk:ℝ)*(Z:ℝ)≤(W:ℝ)
  refine ⟨?_,?_,UR⟩
  · have z : 0<(1-r.proposal)^(due.length+liveExcess G state (targetVertices G (due++later))) :=
      pow_pos (by change 0<1-pp; linarith only [hp.2]) _
    exact_mod_cast z
  · nlinarith only [LR,loss]

private theorem sharp_count (B r C s : ℕ) (rank : r ≤ B) (codegree : C ≤ B^25001)
    (targets : s ≤ B^10001) : r^2*s^2*C ≤ B^45005 := calc
  _ ≤ B^2*(B^10001)^2*B^25001 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left rank 2) (Nat.pow_le_pow_left targets 2)) codegree
  _ = _ := by rw [←pow_mul, ←pow_add, ←pow_add]

private theorem total_count (B r C s T : ℕ) (sharp : r^2*s^2*C ≤ B^45005)
    (small : s ≤ B^45005) (time : T ≤ B^4) : T*(s+r^2*s^2*C) ≤ 2*B^45009 := calc
  _ ≤ B^4*(2*B^45005) := Nat.mul_le_mul time (by simpa only [two_mul] using Nat.add_le_add small sharp)
  _ = 2*(B^4*B^45005) := by ac_rfl
  _ = _ := by rw [←pow_add]

private theorem large_scale_product (B : ℕ) (bp : 0 < B) :
    (2*(B:ℝ)^45009)*(B:ℝ)^(-97348:ℤ) = 2*(B:ℝ)^(-52339:ℤ) := by
  rw [mul_assoc]
  rw [←zpow_natCast (B:ℝ) 45009]
  have nonzero : (B:ℝ) ≠ 0 := by exact_mod_cast bp.ne'
  rw [←zpow_add₀ nonzero, show ((45009:ℕ):ℤ)+(-97348:ℤ)=-52339 by norm_num]

private theorem real_count (B r C s T : ℕ) (count : T*(s+r^2*s^2*C) ≤ 2*B^45009) :
    (T:ℝ) * (s+(r:ℝ)^2*(s:ℝ)^2*C) ≤ 2*(B:ℝ)^45009 := by exact_mod_cast count

private theorem smaller_power (B s : ℕ) (bp : 0 < B) (targets : s ≤ B^10001) :
    s ≤ B^45005 := targets.trans (Nat.pow_le_pow_right bp (by norm_num))

/-- With the numerical envelopes of Section 2, the all-round overlap
charge keeps the constant 2 and the stated exponent −52339. -/
theorem overlap_charge (B r C s T : ℕ) (base : 2 ≤ B)
    (rank : r ≤ B) (codegree : C ≤ B^25001) (targets : s ≤ B^10001)
    (time : T ≤ B^4) (p : ℝ) (p0 : 0 ≤ p) (pmax : p ≤ (B:ℝ)^(-97348:ℤ)) :
    (T:ℝ) * p * (s + (r:ℝ)^2 * (s:ℝ)^2 * C) ≤ 2*(B:ℝ)^(-52339:ℤ) := by
  have bp : 0 < B := by omega
  have count := total_count B r C s T (sharp_count B r C s rank codegree targets)
    (smaller_power B s bp targets) time
  calc
    _ = ((T:ℝ) * (s + (r:ℝ)^2*(s:ℝ)^2*C))*p := by ring
    _ ≤ (2*(B:ℝ)^45009)*(B:ℝ)^(-97348:ℤ) :=
      (mul_le_mul_of_nonneg_right (real_count B r C s T count) p0).trans
        (mul_le_mul_of_nonneg_left pmax (by positivity))
    _ = _ := large_scale_product B bp

/-- Simultaneous overlap bounds along any entire history. The exponent at
each round may depend on the history. For target timetables it is the
number due plus the live excess of their union. -/
theorem overlap_product (B r C s T : ℕ) (base : 2 ≤ B)
    (rank : r ≤ B) (codegree : C ≤ B^25001) (targets : s ≤ B^10001)
    (time : T ≤ B^4) (p : Fin T → ℝ) (m : Fin T → ℕ)
    (p0 : ∀ t, 0 ≤ p t) (pmax : ∀ t, p t ≤ (B:ℝ)^(-97348:ℤ))
    (charge : ∀ t, m t ≤ s + r^2*s^2*C) :
    1 ≤ ∏ t, ((1-p t)^m t)⁻¹ ∧
      (∏ t, ((1-p t)^m t)⁻¹) ≤ Real.exp (4*(B:ℝ)^(-52339:ℤ)) := by
  let M := s+r^2*s^2*C
  let P := (B:ℝ)^(-97348:ℤ)
  have bge : (2:ℝ) ≤ B := by exact_mod_cast base
  have P0 : 0 ≤ P := by dsimp [P]; positivity
  have half : P ≤ 1/2 := calc
    _ ≤ (B:ℝ)^(-1:ℤ) := zpow_le_zpow_right₀ (by linarith only [bge]) (by decide)
    _ = (1:ℝ)/B := by simp
    _ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) bge
  have hpos (t : Fin T) : 0 < 1-p t := by linarith only [half, pmax t]
  have invpos (t : Fin T) : 0 ≤ (1-p t)⁻¹ := (inv_pos.mpr (hpos t)).le
  have lower (t : Fin T) : 1 ≤ (1-p t)⁻¹ := (one_le_inv₀ (hpos t)).mpr (by linarith only [p0 t])
  have single (t : Fin T) : ((1-p t)^m t)⁻¹ ≤ Real.exp (2*(M:ℝ)*P) := by
    have cross := mul_nonneg (p0 t) (show 0 ≤ 1-2*p t by linarith only [half,pmax t])
    have h : (1-p t)⁻¹ ≤ 1+2*p t :=
      (inv_le_iff_one_le_mul₀ (hpos t)).mpr (by nlinarith only [cross])
    have e : (1-p t)⁻¹ ≤ Real.exp (2*p t) :=
      h.trans (by linarith only [Real.add_one_le_exp (2*p t)])
    have mcap : (m t:ℝ) ≤ M := by exact_mod_cast charge t
    have bound := mul_le_mul mcap (pmax t) (p0 t) (Nat.cast_nonneg M)
    rw [←inv_pow]
    calc
      _ ≤ Real.exp (2*p t)^m t := pow_le_pow_left₀ (invpos t) e _
      _ = Real.exp ((m t:ℝ)*(2*p t)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [bound])
  constructor
  · calc
      (1:ℝ) = ∏ _ : Fin T, (1:ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => by rw [←inv_pow]; exact one_le_pow₀ (lower i))
  · calc
      _ ≤ ∏ _t : Fin T, Real.exp (2*(M:ℝ)*P) :=
        Finset.prod_le_prod (fun i _ => by positivity [hpos i]) (fun i _ => single i)
      _ = Real.exp ((T:ℝ)*(2*(M:ℝ)*P)) := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h := overlap_charge B r C s T base rank codegree targets time P P0 le_rfl
        change (T:ℝ)*(2*((s+r^2*s^2*C:ℕ):ℝ)*P)≤_
        push_cast
        linarith only [h]

private theorem vertices_nodup (G : FiniteTypedHypergraph) (ts : List G.Edge)
    (hm : G.IsMatching ts) : (targetVertices G ts).Nodup := by
  induction ts with
  | nil => exact .nil
  | cons e es ih =>
    have mt : G.IsMatching es :=
      ⟨(List.nodup_cons.mp hm.1).2,fun a ha f hf h => hm.2 a (List.mem_cons_of_mem e ha) f (List.mem_cons_of_mem e hf) h⟩
    apply List.nodup_append.mpr
    refine ⟨G.distinctVertices e,ih mt,?_⟩
    intro v hv u hu eq
    obtain ⟨f,hf,hu⟩ := List.mem_flatMap.mp hu
    have nef : e≠f := fun h => (List.nodup_cons.mp hm.1).1 (h ▸ hf)
    exact hm.2 e (by simp) f (List.mem_cons_of_mem _ hf) nef v hv (eq ▸ hu)

private theorem vertices_length (G : FiniteTypedHypergraph) (k : G.VertexType→ℕ)
    (fixed : G.FixedSlots k) (ts : List G.Edge) :
    (targetVertices G ts).length=(canonicalSlots G k).length*ts.length := by
  induction ts with
  | nil => simp [targetVertices]
  | cons e es ih =>
    change (G.verticesOf e ++ targetVertices G es).length=_
    simp only [List.length_append,length_of_fixed G k fixed,ih,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega


/-- Section 2's overlap product on the actual states and actual proposal
probabilities. A history may choose the due and surviving targets at
each round, subject only to the matching and execution size bounds. -/
theorem actual_overlap_product {G : FiniteTypedHypergraph} {k : G.VertexType → ℕ}
    {θ : G.VertexType → ℚ} {D : ℚ} {B R C : ℕ} (inp : Input G k θ D B R C)
    (s : ℕ) (maxTargets : s ≤ B^10001) (state : Fin (numberOfRounds B) → State G)
    (due later : Fin (numberOfRounds B) → List G.Edge) (nd : ∀ t, (state t).live.Nodup)
    (disjoint : ∀ t, G.IsMatching (due t ++ later t))
    (size : ∀ t, (due t ++ later t).length ≤ s) :
    let pp := fun t : Fin (numberOfRounds B) => ((windowRound inp t.val t.isLt).proposal : ℝ)
    let m := fun t => (due t).length + liveExcess G (state t) (targetVertices G (due t ++ later t))
    1 ≤ ∏ t, ((1-pp t)^m t)⁻¹ ∧
      (∏ t, ((1-pp t)^m t)⁻¹) ≤ Real.exp (4*(B:ℝ)^(-52339:ℤ)) := by
  let r := (canonicalSlots G k).length
  have Cmax : C ≤ B^25001 := by
    have cast : (C:ℚ) ≤ (B:ℚ)^25001 := by simpa only [scale,zpow_natCast] using inp.codeScale
    exact_mod_cast cast
  have Tmax : numberOfRounds B ≤ B^4 := by
    change B^3*(B-2) ≤ B^4
    rw [pow_succ B 3]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have proposals (t : Fin (numberOfRounds B)) :
      0 ≤ ((windowRound inp t.val t.isLt).proposal:ℝ) ∧
      ((windowRound inp t.val t.isLt).proposal:ℝ) ≤ (B:ℝ)^(-97348:ℤ) := by
    have env := schedule_envelope (canonicalSlots G k) θ B R t.val D inp.base
      t.isLt.le inp.logScale inp.rankCap inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
    have lower := env.2.1.1
    have upper := env.1.2
    change 0 ≤ (windowRound inp t.val t.isLt).proposal at lower
    change (windowRound inp t.val t.isLt).proposal ≤ (B:ℚ)^(-97348:ℤ) at upper
    constructor
    · exact_mod_cast lower
    · have h : ((windowRound inp t.val t.isLt).proposal:ℝ) ≤ (((B:ℚ)^(-97348:ℤ):ℚ):ℝ) := by exact_mod_cast upper
      simpa only [Rat.cast_zpow,Rat.cast_natCast] using h
  apply overlap_product B r C s (numberOfRounds B) inp.base inp.rankCap Cmax maxTargets Tmax
      _ _ (fun t => (proposals t).1) (fun t => (proposals t).2)
  intro t
  let ts := due t ++ later t
  let U := targetVertices G ts
  have excess := live_excess_le G (state t) (nd t) C inp.codegree U (vertices_nodup G ts (disjoint t))
  have len : U.length = r*ts.length := vertices_length G k inp.fixed ts
  have maxlen : U.length ≤ r*s := len.le.trans (Nat.mul_le_mul_left _ (size t))
  have twice := Nibble.twice_pair_count U.length
  have prodBound := Nat.mul_le_mul maxlen ((Nat.sub_le U.length 1).trans maxlen)
  have square : Nibble.pairCount U.length ≤ r^2*s^2 := by
    have relation : r*s*(r*s)=r^2*s^2 := by ring
    omega
  have dlen : (due t).length ≤ s :=
    (Nat.le_add_right _ _).trans (by simpa only [List.length_append] using size t)
  exact Nat.add_le_add dlen (excess.trans (Nat.mul_le_mul_right C square))

end
end NoFourCircle.ExecutionRange
