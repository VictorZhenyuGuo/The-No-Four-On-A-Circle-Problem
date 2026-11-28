import NoFourOnACircleV3_1
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Checked joint-target events at one round in the typed matching process -/
namespace NoFourCircle.CheckedRound
open NibbleScale NibbleProcess NibbleSchedule
set_option exponentiation.threshold 310000

private instance {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) (due future : List G.Edge) :
    Decidable (NibbleProcess.gate s b due future) := by unfold NibbleProcess.gate; infer_instance

abbrev b (B : ℕ) : ℚ := 1/(B:ℚ)
abbrev p (G : FiniteTypedHypergraph) (k : G.VertexType→ℕ) (θ : G.VertexType→ℚ) (D : ℚ) (B t : ℕ) :=
  probability (canonicalSlots G k) θ ((b B)^4) ((b B)^5000) D t
abbrev Q (G : FiniteTypedHypergraph) (k : G.VertexType→ℕ) (θ : G.VertexType→ℚ) (D : ℚ) (B t : ℕ) :=
  slotProduct (canonicalSlots G k) (q (canonicalSlots G k) θ ((b B)^4) ((b B)^5000) D t)
abbrev Cap {G : FiniteTypedHypergraph} (k : G.VertexType→ℕ) (θ : G.VertexType→ℚ) (D : ℚ)
    (B t : ℕ) (s : State G) := ∀ v, (liveDegree G s v : ℚ)≤
      capacity (canonicalSlots G k) θ ((b B)^4) ((b B)^5000) D t (G.vertexType v)

theorem loss_range (B : ℕ) (hb : 2≤B) : 0<scale B (-51010) ∧ scale B (-51010)<1 := by
  have h : (1:ℚ)<B := by exact_mod_cast (show 1<B by omega)
  exact ⟨zpow_pos (lt_trans zero_lt_one h) _,by
    change (B:ℚ)^(-51010:ℤ)<1
    exact zpow_lt_one_of_neg₀ h (by decide)⟩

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

private theorem count_due {α : Type} [DecidableEq α] (live due : List α) (ld : live.Nodup)
    (nd : due.Nodup) (h : ∀ e∈due,e∈live) :
    live.countP (fun e=>decide (e∈due))=due.length := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (ld.sublist List.filter_sublist) nd).mpr
  intro a
  simp only [List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
  exact h a

private theorem pair_mono {a b : ℕ} (h : a≤b) : Nibble.pairCount a≤Nibble.pairCount b := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ b _ ih => simpa only [Nibble.pairCount] using (show Nibble.pairCount a≤b+Nibble.pairCount b by omega)

theorem one_round {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {B R C : ℕ} (inp : Input G k θ D B R C) (verts : G.vertexCount≤B^300003)
    (t : ℕ) (ht : t<numberOfRounds B) (s : State G) (sound : Sound s)
    (cap : Cap k θ D B t s) (due later : List G.Edge) (matchAll : G.IsMatching (due++later))
    (live : ∀ e∈due++later,e∈s.live) (size : (due++later).length≤B^10001) :
    let r := windowRound inp t ht
    let weight := p G k θ D B t ^ due.length * Q G k θ D B t ^ (due++later).length
    let checked := (drawChoices s r).expect (fun x =>
      indicator (degreeCheck (step s x) r.nextCap && decide (NibbleProcess.gate s x due later)))
    (1-scale B (-51010))*weight≤checked ∧ checked≤(1-scale B (-51010))⁻¹*weight := by
  let d := scale B (-51010)
  let r := windowRound inp t ht
  let ts := due++later
  let pp := p G k θ D B t
  let qq := Q G k θ D B t
  let W := pp^due.length*qq^ts.length
  let Z := (1-pp)^(due.length+liveExcess G s (targetVertices G ts))
  let chk := (drawChoices s r).expect (fun x=> indicator (degreeCheck (step s x) r.nextCap && decide (NibbleProcess.gate s x due later)))
  let bad := (drawChoices s r).expect (fun x=>indicator (!(degreeCheck (step s x) r.nextCap)))
  have env := schedule_envelope (canonicalSlots G k) θ B R t D inp.base ht.le inp.logScale
    inp.rankCap inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
  obtain ⟨pr,hp,_,qs,hQ,hu⟩ := env
  change scale B (-100006)≤pp ∧ pp≤scale B (-97348) at pr
  change 0≤pp ∧ pp<1 at hp
  change 1≤2*qq ∧ qq≤1 at hQ
  have big : (1:ℚ)<B := by exact_mod_cast (show 1<B by have := inp.base; omega)
  have big0 : (0:ℚ)<B := by linarith
  have pp0 : 0<pp := lt_of_lt_of_le (zpow_pos big0 _) pr.1
  have qq0 : 0<qq := by linarith [hQ.1]
  have Wpos : 0<W := mul_pos (pow_pos pp0 _) (pow_pos qq0 _)
  have floor := assignment_mass_floor B ts.length due.length ts.length (by simp [ts]) (le_refl _) pp qq
    ⟨hp.1,hp.2.le⟩ ⟨qq0.le,hQ.2⟩ (by
      push_cast
      have lower : ((B:ℚ)^100006)⁻¹≤pp := by simpa [scale,zpow_neg] using pr.1
      simpa only [mul_comm pp] using (inv_le_iff_one_le_mul₀ (pow_pos big0 _)).mp lower) hQ.1
  have budget := stop_relative_loss B G.vertexCount ts.length inp.base verts size W bad
    (actual_stop_quantified inp t ht s sound.2.1 cap) floor
  have ncount := count_due s.live due sound.2.1 (List.nodup_append.mp matchAll.1).1
    (fun e he=>live e (List.mem_append_left _ he))
  have common := round_common_marginals G k inp.fixed θ ((b B)^4) ((b B)^5000) D t hp s cap
    (fun i=>by have hh := (qs i).1; linarith [hu.2]) 
  have hc := checked_cylinder G s sound r due later qq W (d*W) Wpos matchAll live (by
    intro e _ empty
    have len := length_of_fixed G k inp.fixed e
    rw [empty] at len
    have := inp.rankPos
    simp at len; omega) (fun e _=>common e) (by rw [ncount]; rfl) budget
  rw [ncount] at hc
  change (1-d*W/W)*W≤chk*Z ∧ chk*Z≤W at hc
  rw [mul_div_cancel_right₀ d Wpos.ne'] at hc
  have whole : (targetVertices G ts).length=(canonicalSlots G k).length*ts.length :=
    vertices_length G k inp.fixed ts
  have ov := live_excess_le G s sound.2.1 C inp.codegree (targetVertices G ts) (vertices_nodup G ts matchAll)
  rw [whole] at ov
  have rhs := (overlap_budgets B (canonicalSlots G k).length C ts.length 1 inp.base pp ⟨hp.1,pr.2⟩
    (by simpa [scale] using (Rat.natCast_le_natCast.mpr inp.rankCap))
    inp.codeScale (by simpa [scale,ts] using (Rat.natCast_le_natCast.mpr size))
    (by change (1:ℚ)≤(B:ℚ)^(4:ℤ); exact one_le_pow₀ big.le)).2
  have s0 : due.length≤ts.length := by simp [ts]
  have ex : due.length+liveExcess G s (targetVertices G ts)≤ts.length+Nibble.pairCount ((canonicalSlots G k).length*ts.length)*C := by omega
  have charged := mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr ex) hp.1
  have ds : scale B (-52337)≤d := zpow_le_zpow_right₀ big.le (by decide)
  have total_nn : 0≤((ts.length+Nibble.pairCount ((canonicalSlots G k).length*ts.length)*C:ℕ):ℚ)*pp :=
    mul_nonneg (Nat.cast_nonneg _) hp.1
  have per : ((due.length+liveExcess G s (targetVertices G ts):ℕ):ℚ)*pp≤d := by
    simp only [Nat.cast_one,one_mul] at rhs
    linarith
  have z1 : Z≤1 := pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1])
  have zlo : 1-d≤Z := le_trans (sub_le_sub_left per 1) (Nibble.power_survival_lower pp ⟨hp.1,hp.2.le⟩ _)
  have dpos := (loss_range B inp.base)
  change 0<d ∧ d<1 at dpos
  have zp : 0<Z := by linarith
  have chk_nn : 0≤chk := by
    apply nonneg_of_mul_nonneg_left _ zp
    exact le_trans (mul_nonneg (by linarith) Wpos.le) hc.1
  change (1-d)*W≤chk ∧ chk≤(1-d)⁻¹*W
  constructor
  · exact le_trans hc.1 (mul_le_of_le_one_right chk_nn z1)
  · rw [inv_mul_eq_div,le_div_iff₀ (by linarith : 0<1-d)]
    exact le_trans (mul_le_mul_of_nonneg_left zlo chk_nn) hc.2

end NoFourCircle.CheckedRound
