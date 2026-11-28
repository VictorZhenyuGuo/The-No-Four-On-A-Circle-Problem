import NoFourOnACircleV3_2_CheckedRound
import NoFourOnACircleV3_2_PaperScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Stronger exponential bounds for the existing compensated rational nibble.
This is the actual implemented law; no equality with the manuscript's
real-power coin schedule is asserted. -/
namespace NoFourCircle.NibbleExponentialBounds
open NibbleScale NibbleSchedule NibbleProcess
noncomputable section
set_option exponentiation.threshold 310000
set_option maxHeartbeats 1400000

private instance {G : FiniteTypedHypergraph} (s : State G) (b : Choices G) (due future : List G.Edge) :
    Decidable (NibbleProcess.gate s b due future) := by unfold NibbleProcess.gate; infer_instance

private theorem pos (B : Nat) (hB : 2≤B) (i : Int) : 0<scale B i := by
  have bound : (2:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr hB
  exact Rat.zpow_pos (show 0<(B:Rat) by grind only)

private theorem nn (B : Nat) (hB : 2≤B) (i : Int) : 0≤scale B i := Rat.le_of_lt (pos B hB i)

private theorem mul (B : Nat) (hB : 2≤B) (i j : Int) : scale B i*scale B j=scale B (i+j) := by
  have bound : (2:Rat)≤(B:Rat) := Rat.natCast_le_natCast.mpr hB
  exact (Rat.zpow_add (q:=(B:Rat)) (by grind only) i j).symm

private theorem mono (B : Nat) (hB : 2≤B) (i j : Int) (h : i≤j) : scale B i≤scale B j := by
  exact zpow_le_zpow_right₀ (by exact_mod_cast (show 1≤B by omega)) h

private theorem constant_le (B : Nat) (hB : 2≤B) (c : Nat) (a : Nat)
    (small : c≤2^a) : (c:Rat)≤scale B (a:Int) := by
  have h := Rat.natCast_le_natCast.mpr (Nat.le_trans small (Nat.pow_le_pow_left hB a))
  simpa only [scale,Rat.zpow_natCast,Rat.natCast_pow] using h

private theorem mult_bound (B : Nat) (hB : 2≤B) {x y : Rat} (i j : Int)
    (hx : x≤scale B i) (hy : y≤scale B j) (y0 : 0≤y) :
    x*y≤scale B (i+j) := by
  rw [←mul B hB]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hx y0)
    (Rat.mul_le_mul_of_nonneg_left hy (nn B hB i))

private theorem lift_bound (B : Nat) (hB : 2≤B) {x : Rat} {i : Int}
    (hx : x≤scale B i) (j : Int) (h : i≤j) : x≤scale B j :=
  Rat.le_trans hx (mono B hB i j h)


private theorem pow_scale (B : Nat) (hB : 2≤B) (i : Int) (j : Nat) :
    (scale B i)^j=scale B ((j:Int)*i) := by
  induction j with
  | zero => simp [scale]
  | succ j ih =>
    rw [Rat.pow_succ,ih,mul B hB]
    congr 1
    simp [Int.add_mul]

private theorem reciprocal (B : Nat) : (1/(B:Rat)) = scale B (-1) := by
  change _=(B:Rat)^(-(1:Int))
  rw [Rat.zpow_neg,Rat.zpow_one,Rat.div_def,Rat.one_mul]


theorem sharper_freedman_budgets (B r C d : Nat) (hB : 2≤B) (rk : (r:Rat)≤scale B 1)
    (cc : (C:Rat)≤scale B 25001) (dd : (d:Rat)≤scale B 100004)
    (load η next : Rat) (weight : 0≤load ∧ load≤1)
    (infl : scale B (-5000)≤η) (nextCap : scale B 97343≤next) :
    let slope := scale B (-35000)
    let x := scale B 92341
    let j := B^57341
    let m := B^55011
    0<slope ∧ 0≤x ∧ 4*x≤η*next ∧
    2*slope*((r*C:Nat):Rat)≤1 ∧ (j:Rat)≤slope*x ∧
    4*slope^2*(((r*C:Nat):Rat)*((d:Rat)*((r:Rat)*load))) ≤ (m:Rat) := by
  let slope := scale B (-35000)
  let x := scale B 92341
  have nat0 (v:Nat) : (0:Rat)≤v := Rat.natCast_nonneg
  have n0 : 0≤next := Rat.le_trans (nn B hB 97343) nextCap
  have s0 : 0<slope := pos B hB _
  have x0 : 0≤x := nn B hB _
  have a := Rat.mul_le_mul_of_nonneg_right infl n0
  have b := Rat.mul_le_mul_of_nonneg_left nextCap (nn B hB (-5000))
  have margin := mult_bound B hB 2 92341 (constant_le B hB 4 2 (by decide)) (Rat.le_refl (a:=x)) x0
  rw [mul B hB] at b
  have dx := Rat.le_trans margin (Rat.le_trans b a)
  have maxj := mult_bound B hB 1 25001 rk cc (nat0 C)
  rw [←Rat.natCast_mul] at maxj
  have jScale := mult_bound B hB 1 (-35000) (constant_le B hB 2 1 (by decide))
      (Rat.le_refl (a:=slope)) (Rat.le_of_lt s0)
  have jump := mult_bound B hB _ _ jScale maxj (nat0 _)
  have lim := lift_bound B hB jump 0 (by decide)
  have exactJ : (↑(B^57341):Rat)=slope*x := by
    change _=scale B (-35000)*scale B 92341
    rw [mul B hB,show (-35000:Int)+92341=57341 by decide]
    exact Rat.natCast_pow B 57341
  have sSq : slope^2=scale B (-70000) := by
    change (scale B (-35000))^2=_
    rw [Rat.pow_succ,Rat.pow_one,mul B hB]
    rfl
  have row := Rat.mul_le_mul_of_nonneg_left weight.2 (nat0 r)
  rw [Rat.mul_one] at row
  have vrow := mult_bound B hB 100004 1 dd (Rat.le_trans row rk) (Rat.mul_nonneg (nat0 _) weight.1)
  have inc := mult_bound B hB _ _ maxj vrow
    (Rat.mul_nonneg (nat0 d) (Rat.mul_nonneg (nat0 r) weight.1))
  have scale4 := mult_bound B hB 2 (-70000) (constant_le B hB 4 2 (by decide))
    (Rat.le_refl (a:=scale B (-70000))) (nn _ hB _)
  have var := mult_bound B hB _ _ scale4 inc
    (Rat.mul_nonneg (nat0 _) (Rat.mul_nonneg (nat0 d) (Rat.mul_nonneg (nat0 r) weight.1)))
  have byBudget := lift_bound B hB var 55011 (by decide)
  rw [←sSq] at byBudget
  have mEq : scale B 55011=((B^55011:Nat):Rat) := by rw [Rat.natCast_pow]; rfl
  rw [mEq] at byBudget
  have jle : (↑(B^57341):Rat)≤slope*x := by rw [exactJ]
  exact ⟨s0,x0,dx,lim,jle,byBudget⟩

private theorem product_positive {I : Type} (xs : List I) (f : I → Rat)
    (hp : ∀ i∈xs, 0<f i) : 0<slotProduct xs f := by
  induction xs with
  | nil => change (0:Rat)<1; decide
  | cons i xs ih =>
    exact Rat.mul_pos (hp i (by simp)) (ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)))

private theorem slot_nonzero {I : Type} (slots : List I) (θ : I→Rat) (B t : Nat) (D : Rat)
    (hB : 2≤B) (ht : t≤numberOfRounds B) (dlo : scale B 98000≤D) (theta : ∀ i, scale B (-1)≤θ i ∧ θ i≤1) :
    let b := 1/(B:Rat)
    (D*P slots θ (b^4) (b^5000) t≠0) ∧ (∀ i, z (θ i) (b^4) (b^5000) t≠0) := by
  let b : Rat := 1/(B:Rat)
  obtain ⟨bp,_,tm,small⟩ := integer_round_parameters B hB
  have b0 := Rat.le_of_lt bp
  have b1 : b≤1 := by rw [show b=scale B (-1) from reciprocal _]; exact mono B hB (-1) 0 (by decide)
  have tau : (numberOfRounds B : Rat)*b^4≤1-2*b := by rw [show (numberOfRounds B:Rat)*b^4=1-2*b from tm]
  have zpos (i) : 0<z (θ i) (b^4) (b^5000) t := by
    have lb := (z_range (θ i) b _ _ _ t ht ⟨b0,b1⟩ ⟨Rat.le_trans (nn B hB _) (theta i).1,(theta i).2⟩
      (Rat.pow_nonneg b0) (Rat.pow_nonneg b0) tau small).1
    exact Rat.not_le.mp (fun bad => (Rat.not_le.mpr bp) (Rat.le_trans lb bad))
  have dpos := Rat.not_le.mp (fun bad => (Rat.not_le.mpr (pos B hB _)) (Rat.le_trans dlo bad))
  exact ⟨Rat.ne_of_gt (Rat.mul_pos dpos (product_positive slots _ (fun i _ => zpos i))),
    fun i => Rat.ne_of_gt (zpos i)⟩


private theorem qpositive' (u q : Rat) (small : 2*u≤1) (qlo : 1-u≤q) : 0<q := by grind only
private theorem Qnonnegative' (Q : Rat) (lo : 1≤2*Q) : 0≤Q := by grind only


private theorem tail_valid {p : ℚ} (hp : 0≤p ∧ p≤1) : 0≤1-p ∧ 1-p≤1 := by
  constructor <;> linarith only [hp.1,hp.2]

/-- Degree failure in the independent conditional experiment obtained by
forcing the root's own coin to heads and all its incident proposals to false. -/
def conditionalFailure {G : FiniteTypedHypergraph} (state : State G) (r : Round G) (v : G.Vertex) : ℚ :=
  let H := residual G state
  let tails := fun w => 1-r.head state w
  let ks := NibbleTail.conditionalCoordinates H v r.proposal r.proposalValid tails
    (fun w => tail_valid (r.headValid state w))
  let es := Nibble.through H v
  NibbleTail.average (ks.map (NibbleTail.killerCoordinate es)) (fun bits =>
    indicator (decide (r.nextCap v < (NibbleTail.survivingCount es (fun _=>true) ks bits : ℚ))))

private theorem average_le (cs : List NibbleTail.Coordinate) (f g : List Bool→ℚ)
    (h : ∀ bs, f bs≤g bs) : NibbleTail.average cs f≤NibbleTail.average cs g := by
  induction cs generalizing f g with
  | nil => exact h []
  | cons c cs ih =>
    have lo := ih (fun bs => f (false::bs)) (fun bs => g (false::bs)) (fun bs => h (false::bs))
    have hi := ih (fun bs => f (true::bs)) (fun bs => g (true::bs)) (fun bs => h (true::bs))
    have a:=mul_le_mul_of_nonneg_left hi c.bounds.1
    have b:=mul_le_mul_of_nonneg_left lo (show 0≤1-c.probability by linarith only [c.bounds.2])
    simp only [NibbleTail.average]
    linarith only [a,b]

theorem sharper_vertex_quantified {G : FiniteTypedHypergraph} {k : G.VertexType→Nat} {θ : G.VertexType→Rat} {D : Rat}
    {B R C : Nat} (inp : Input G k θ D B R C) (t : Nat) (ht : t<numberOfRounds B)
    (state : State G) (nd : state.live.Nodup)
    (cap : ∀ v, (liveDegree G state v:Rat)≤capacity (canonicalSlots G k) θ ((1/(B:Rat))^4) ((1/(B:Rat))^5000) D t (G.vertexType v)) :
    let r := windowRound inp t ht
    ∀ v, (2:Rat)^(B^57341)*conditionalFailure state r v ≤ (2:Rat)^(B^55011) := by
  let b := 1/(B:Rat)
  let h := b^4
  let η := b^5000
  let slots := canonicalSlots G k
  let Q := slotProduct slots (q slots θ h η D t)
  let qq := q slots θ h η D t
  let p := probability slots θ h η D t
  let u := 2*b^3
  let r := windowRound inp t ht
  let H := residual G state
  have env (m) (hm : m≤numberOfRounds B) := schedule_envelope slots θ B R m D inp.base hm inp.logScale
    inp.rankCap inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
  obtain ⟨pBounds,hp,typeB,hq,qB,uB⟩ := env t (Nat.le_of_lt ht)
  change 0≤p ∧ p<1 at hp
  have typeNext := (env (t+1) ht).2.2.1
  have nz := slot_nonzero slots θ B t D inp.base (Nat.le_of_lt ht) inp.lowerD inp.typeRange
  have nz' := slot_nonzero slots θ B (t+1) D inp.base ht inp.lowerD inp.typeRange
  have load := scheduled_row_load G state k θ h η D u t hp uB.1 uB.2 (fun i => (hq i).1) cap
  let maxD := maxLiveDegree G state
  change p*(maxD:Rat)+u≤1 ∧ 0≤p*(maxD:Rat)+u ∧ (∀ w, 1-r.head state w≤u) ∧
    (∀ w, 0<Nibble.marginal H p (r.head state) w) at load
  have qr : ∀ i, 0<qq i := fun i => qpositive' u _ uB.2 (hq i).1
  have rankRat : (slots.length : Rat)≤scale B 1 := by
    unfold scale; rw [Rat.zpow_one]; exact Rat.natCast_le_natCast.mpr inp.rankCap
  have marginFee := (overlap_budgets B slots.length C 0 0 inp.base p ⟨hp.1,pBounds.2⟩
    rankRat inp.codeScale (nn B inp.base _) (nn B inp.base _)).1
  have ηeq : η=scale B (-5000) := by change (1/(B:Rat))^5000=_; rw [reciprocal]; exact pow_scale B inp.base (-1) 5000
  have ηlo : scale B (-5000)≤η := by rw [ηeq]
  have ηrange : 0≤η ∧ η≤1 := by rw [ηeq]; exact ⟨nn B inp.base _,mono B inp.base (-5000) 0 (by decide)⟩
  have common (e : H.Edge) : Nibble.product ((H.verticesOf e).map (Nibble.marginal H p (r.head state)))=Q := by
    have orig := round_common_marginals G k inp.fixed θ h η D t hp state cap (fun i => Rat.le_of_lt (qr i)) (state.live.get e)
    change Nibble.product ((G.verticesOf (state.live.get e)).map (fun w => r.head state w*(1-p)^(liveDegree G state w)))=Q at orig
    rw [←orig]
    change Nibble.product ((G.verticesOf (state.live.get e)).map (Nibble.marginal H p (r.head state)))=_
    congr 1
    apply List.map_congr_left
    intro w _
    change r.head state w*(1-p)^(H.degree w)=_
    rw [show H.degree w=liveDegree G state w from residual_degree G state w]
  change ∀ v, (2:ℚ)^(B^57341)*conditionalFailure state r v≤(2:ℚ)^(B^55011)
  intro v
  let i := G.vertexType v
  let next := capacity slots θ h η D (t+1) i
  have nlo := (typeNext i).1
  have fee := sharper_freedman_budgets B slots.length C (liveDegree G state v) inp.base rankRat
    inp.codeScale (Rat.le_trans (cap v) (typeB i).2) (p*(maxD:Rat)+u) η next ⟨load.2.1,load.1⟩ ηlo nlo
  obtain ⟨sl,xpos,xmax,jump,tgt,var⟩ := fee
  have capRec := capacity_recurrence slots θ h η D t i nz.1 (fun i _ => nz.2 i) (nz.2 i) (nz'.2 i)
  have qm : Nibble.marginal H p (r.head state) v=qq i := by
    change r.head state v*(1-p)^(H.degree v)=_
    rw [show H.degree v=liveDegree G state v from residual_degree G state v]
    exact exact_compensation p _ _ hp (Rat.le_of_lt (qr i)) (cap v)
  have dv : (H.degree v:Rat)≤capacity slots θ h η D t i := by rw [show H.degree v=liveDegree G state v from residual_degree G state v]; exact cap v
  have gap := capacity_separates_conditional_mean H v p hp (r.head state) (r.headValid state) slots.length C
    (fun e => length_of_fixed G k inp.fixed (state.live.get e)) (residual_codegrees G state nd C inp.codegree)
    Q (qq i) _ next η (scale B 92341) common qm (qr i) (Qnonnegative' _ qB.1) dv
    (Rat.le_trans (nn B inp.base _) nlo) ηrange.1 ηrange.2 (ηeq ▸ marginFee) xpos xmax (by
      rw [show next*qq i=capacity slots θ h η D t i*(1+η)*Q from capRec, Rat.mul_assoc, Rat.mul_comm (1+η) Q, ←Rat.mul_assoc])
  let tails := fun w => 1-r.head state w
  let ht := fun w => tail_valid (r.headValid state w)
  let es := Nibble.through H v
  let ks := NibbleTail.conditionalCoordinates H v p r.proposalValid tails ht
  let cs := ks.map (NibbleTail.killerCoordinate es)
  let F := fun bits => (NibbleTail.survivingCount es (fun _ => true) ks bits : ℚ)
  have center := NibbleTail.graph_mean_eq_conditionalDegree H v p r.proposalValid (r.head state) ht (load.2.2.2 v)
  change NibbleTail.average cs F=Nibble.conditionalDegree H p (r.head state) v at center
  have dom : conditionalFailure state r v ≤
      NibbleTail.average cs (fun bs => if scale B 92341≤F bs-NibbleTail.average cs F then 1 else 0) := by
    apply average_le
    intro bs
    change indicator (decide (r.nextCap v<F bs))≤_
    by_cases yes : r.nextCap v < F bs
    · have hit : scale B 92341≤F bs-NibbleTail.average cs F := by
        rw [center]
        change Nibble.conditionalDegree H p (r.head state) v + scale B 92341 ≤ r.nextCap v at gap
        linarith only [yes,gap]
      simp [indicator,yes,hit]
    · simp [indicator,yes]
      split <;> norm_num
  have raw := NibbleTail.post_degree_tail H v slots.length C maxD inp.rankPos
    (fun e => Nat.le_of_eq (length_of_fixed G k inp.fixed (state.live.get e)))
    (residual_codegrees G state nd C inp.codegree)
    (fun w => (residual_degree G state w) ▸ le_max_degree G state w)
    p u r.proposalValid uB.1 tails ht load.2.2.1
    (scale B 92341) (scale B (-35000)) (B^57341) (B^55011) xpos sl jump tgt
    (by rw [show H.degree v=liveDegree G state v from residual_degree G state v]; exact var)
  exact (mul_le_mul_of_nonneg_left dom (by positivity)).trans raw


/-- The same strengthened bound for failure of the actual all-vertex check. -/
theorem sharper_stop_quantified {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {B R C : ℕ} (inp : Input G k θ D B R C) (t : ℕ) (ht : t<numberOfRounds B)
    (state : State G) (nd : state.live.Nodup)
    (cap : ∀ v, (liveDegree G state v:ℚ)≤capacity (canonicalSlots G k) θ ((1/(B:ℚ))^4) ((1/(B:ℚ))^5000) D t (G.vertexType v)) :
    let r := windowRound inp t ht
    (2:ℚ)^(B^57341)*(drawChoices state r).expect (fun b => indicator (!(degreeCheck (step state b) r.nextCap))) ≤
      (G.vertexCount:ℚ)*(2:ℚ)^(B^55011) := by
  apply actual_stop_bound
  intro v
  have cmp:=draw_degree_to_product G state nd (windowRound inp t ht) v ((windowRound inp t ht).nextCap v)
  exact (mul_le_mul_of_nonneg_left cmp (by positivity)).trans
    (sharper_vertex_quantified inp t ht state nd cap v)

private theorem nmono (B : Nat) (hB : 2≤B) (a b : Nat) (h : a≤b) : B^a≤B^b :=
  Nat.pow_le_pow_right (by omega) h

private theorem nat_const (B : Nat) (hB : 2≤B) (c a : Nat) (h : c≤2^a) : c≤B^a :=
  Nat.le_trans h (Nat.pow_le_pow_left hB _)

private theorem exponential_integer_budget (B s : Nat) (hB : 2≤B) (hs : s≤B^10001) :
    B*300003 + (1+B*100006)*s + B*51010 + B^55011 ≤ B^55013 := by
  have c1 : 300003≤B^19 := nat_const B hB _ _ (by decide)
  have c2 : 100006≤B^17 := nat_const B hB _ _ (by decide)
  have c3 : 51010≤B^16 := nat_const B hB _ _ (by decide)
  have lin (a k : Nat) (c : a≤B^k) : B*a≤B^(k+1) := by
    rw [Nat.pow_succ,Nat.mul_comm (B^k)]
    exact Nat.mul_le_mul_left _ c
  have z1 := Nat.le_trans (lin _ _ c1) (nmono B hB 20 55011 (by decide))
  have z3 := Nat.le_trans (lin _ _ c3) (nmono B hB 17 55011 (by decide))
  have add : 1+B*100006≤B^19 := by
    have l : B*100006≤B^18 := lin _ _ c2
    have low : 1≤B^18 := Nat.one_le_pow _ _ (by omega)
    have two := Nat.mul_le_mul_left (B^18) hB
    rw [Nat.pow_succ]
    omega
  have slot := Nat.mul_le_mul add hs
  rw [←Nat.pow_add] at slot
  have z2 := Nat.le_trans slot (nmono B hB 10020 55011 (by decide))
  have four : 4≤B^2 := nat_const B hB _ _ (by decide)
  have total := Nat.mul_le_mul_left (B^55011) four
  rw [←Nat.pow_add] at total
  have major := Nat.le_trans total (nmono B hB 55013 55013 (by decide))
  omega

private theorem integral_power_le_two (B d : Nat) : B^d≤2^(B*d) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _

/-- Even after multiplying the unconditional stop bound by the full
reciprocal of an assignment baseline and by B^51010, the resulting
dyadic exponent still fits within the actual deviation exponent. -/
theorem exponential_mass_budget (B V s : Nat) (hB : 2≤B) (vertices : V≤B^300003) (targets : s≤B^10001) :
    V*(2*B^100006)^s*B^51010*2^(B^55011) ≤ 2^(B^55013) := by
  have one : 2*B^100006 ≤ 2^(1+B*100006) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (integral_power_le_two _ _)
  have many := Nat.pow_le_pow_left one s
  rw [←Nat.pow_mul] at many
  have a := Nat.mul_le_mul (Nat.le_trans vertices (integral_power_le_two _ _)) many
  have b := Nat.mul_le_mul a (integral_power_le_two B 51010)
  have c := Nat.mul_le_mul_right (2^(B^55011)) b
  rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at c
  exact Nat.le_trans c (Nat.pow_le_pow_right (by decide) (exponential_integer_budget B s hB targets))


/-- The stronger dyadic tail remains exponentially small after paying for
all vertices and the reciprocal of a whole target-schedule baseline. -/
theorem relative_dyadic_bound (B V s : ℕ) (hB : 2≤B)
    (vertices : V≤B^300003) (targets : s≤B^10001) (bad assigned : ℚ)
    (tail : (2:ℚ)^(B^57341)*bad≤V*(2:ℚ)^(B^55011))
    (baseline : 1≤(((2*B^100006)^s:ℕ):ℚ)*assigned) :
    (2:ℚ)^(B^56000)*bad≤assigned := by
  let Z : ℚ := ((2*B^100006)^s:ℕ)
  have zp : 0<Z := by dsimp [Z]; positivity
  have budget := exponential_mass_budget B V s hB vertices targets
  have remove : V*(2*B^100006)^s*2^(B^55011)≤2^(B^55013) := by
    have one : 1≤B^51010:=Nat.one_le_pow _ _ (by omega)
    exact (Nat.mul_le_mul_right (2^(B^55011))
      (by simpa using Nat.mul_le_mul_left (V*(2*B^100006)^s) one)).trans budget
  have budgetQ : (V:ℚ)*Z*(2:ℚ)^(B^55011)≤(2:ℚ)^(B^55013) := by dsimp only [Z]; exact_mod_cast remove
  have exponents : B^56000+B^55013≤B^57341 := by
    have low : B^55013≤B^56000:=Nat.pow_le_pow_right (by omega) (by decide)
    have twice : 2*B^56000≤B^56001 := by
      calc
        _≤B*B^56000:=Nat.mul_le_mul_right _ hB
        _=B^56001:=by rw [pow_succ B 56000]; exact Nat.mul_comm _ _
    have up : B^56001≤B^57341:=Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have powers : (2:ℚ)^(B^56000)*(2:ℚ)^(B^55013)≤(2:ℚ)^(B^57341) := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (by norm_num) exponents
  have casttail := mul_le_mul_of_nonneg_left tail (show 0≤(2:ℚ)^(B^56000)*Z by positivity)
  have pay := mul_le_mul_of_nonneg_left budgetQ (show 0≤(2:ℚ)^(B^56000) by positivity)
  have whole : (2:ℚ)^(B^57341)*((2:ℚ)^(B^56000)*Z*bad)≤(2:ℚ)^(B^57341) := by
    nlinarith only [casttail,pay,powers]
  have small : (2:ℚ)^(B^56000)*Z*bad≤1 :=
    (mul_le_mul_iff_right₀ (by positivity : 0<(2:ℚ)^(B^57341))).mp (by simpa using whole)
  apply (mul_le_mul_iff_right₀ zp).mp
  change Z*((2:ℚ)^(B^56000)*bad)≤Z*assigned
  nlinarith only [small,baseline]

/-- Conversion to the manuscript's real exponential scale. This scalar
bridge uses the exact original n and the proved floor-root window. -/
theorem exp_fifty_five_of_dyadic {n : ℕ} (w : PaperScale.Window n) {p : ℝ}
    (bound : (2:ℝ)^((PaperScale.B n)^56000)*p≤1) :
    p≤Real.exp (-(n:ℝ)^(55/100:ℝ)) := by
  let B:=PaperScale.B n
  have bp : (1:ℝ)≤B := by exact_mod_cast (show 1≤B by have:=w.base; omega)
  have np : 0≤(n:ℝ):=Nat.cast_nonneg n
  have nr : (n:ℝ)^(55/100:ℝ)≤(B:ℝ)^55001 := by
    have cmp : (n:ℝ)≤(B:ℝ)^100001 := by exact_mod_cast w.comparable
    have step:=Real.rpow_le_rpow np cmp (by norm_num : (0:ℝ)≤55/100)
    rw [←Real.rpow_natCast_mul (by positivity)] at step
    have up : (B:ℝ)^((100001:ℕ)*(55/100:ℝ))≤(B:ℝ)^((55001:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le bp (by norm_num)
    rw [Real.rpow_natCast] at up
    exact step.trans up
  have power : 2*(B:ℝ)^55001≤(B:ℝ)^56000 := by
    have br : (2:ℝ)≤B:=by exact_mod_cast w.base
    have times:=mul_le_mul_of_nonneg_right br (show 0≤(B:ℝ)^55001 by positivity)
    have up:=pow_le_pow_right₀ bp (show 55002≤56000 by omega)
    calc
      _≤(B:ℝ)^55002:=by rw [pow_succ]; nlinarith only [times]
      _≤_:=up
  have logtwo : (1/2:ℝ)≤Real.log 2 := by
    have h:=Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith only [h]
  have exponent : (n:ℝ)^(55/100:ℝ)≤((B^56000:ℕ):ℝ)*Real.log 2 := by
    push_cast
    nlinarith only [nr,power,mul_le_mul_of_nonneg_left logtwo (show 0≤(B:ℝ)^56000 by positivity)]
  have ident : Real.exp (((B^56000:ℕ):ℝ)*Real.log 2)=(2:ℝ)^(B^56000) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have small : p≤Real.exp (-(((B^56000:ℕ):ℝ)*Real.log 2)) := by
    rw [Real.exp_neg,ident]
    rw [←one_div]
    exact (le_div_iff₀ (by positivity : 0<(2:ℝ)^(B^56000))).mpr (by simpa only [B,mul_comm] using bound)
  exact small.trans (Real.exp_le_exp.mpr (neg_le_neg exponent))

private theorem window_one {n : ℕ} (w : PaperScale.Window n) : (1:ℝ)≤n := by
  have np : 0<n := by
    by_contra! h
    have eq : n=0:=by omega
    have low:=w.base
    rw [eq] at low
    norm_num [PaperScale.B,PaperScale.x] at low
  exact_mod_cast np

/-- Public scalar form of the exponentially small loss, after paying the
reciprocal of any admissible timetable baseline. -/
theorem relative_exp_bound {n V s : ℕ} (w : PaperScale.Window n)
    (vertices : V≤(PaperScale.B n)^300003) (targets : s≤(PaperScale.B n)^10001)
    (bad assigned : ℚ)
    (tail : (2:ℚ)^((PaperScale.B n)^57341)*bad≤V*(2:ℚ)^((PaperScale.B n)^55011))
    (baseline : 1≤(((2*(PaperScale.B n)^100006)^s:ℕ):ℚ)*assigned) :
    (bad:ℝ)≤Real.exp (-(n:ℝ)^(55/100:ℝ))*(assigned:ℝ) := by
  have bpos : (0:ℚ)<PaperScale.B n:=by exact_mod_cast (show 0<PaperScale.B n by have:=w.base; omega)
  have zpos : (0:ℚ)<(((2*(PaperScale.B n)^100006)^s:ℕ):ℚ) := by
    have z : 0<(2*(PaperScale.B n)^100006)^s :=
      pow_pos (mul_pos (by decide) (pow_pos (show 0<PaperScale.B n by have:=w.base; omega) _)) _
    exact_mod_cast z
  have apos : 0<assigned := (mul_pos_iff_of_pos_left zpos).mp (lt_of_lt_of_le zero_lt_one baseline)
  have ar : (0:ℝ)<assigned:=by exact_mod_cast apos
  have raw:=relative_dyadic_bound (PaperScale.B n) V s w.base vertices targets bad assigned tail baseline
  have rr : (2:ℝ)^((PaperScale.B n)^56000)*(bad:ℝ)≤(assigned:ℝ) := by exact_mod_cast raw
  have normalized : (2:ℝ)^((PaperScale.B n)^56000)*((bad:ℝ)/(assigned:ℝ))≤1 := by
    rw [←mul_div_assoc]
    exact (div_le_one ar).mpr rr
  have ex:=exp_fifty_five_of_dyadic w normalized
  exact (div_le_iff₀ ar).mp ex

/-- The manuscript's exponent 0.55 for the implemented law's root-survival
conditional coordinate experiment, uniformly over all incoming states. -/
theorem conditional_vertex_exp {n : ℕ} (w : PaperScale.Window n)
    {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {R C : ℕ} (inp : Input G k θ D (PaperScale.B n) R C)
    (t : ℕ) (ht : t<numberOfRounds (PaperScale.B n)) (state : State G)
    (nd : state.live.Nodup) (cap : CheckedRound.Cap k θ D (PaperScale.B n) t state) (v : G.Vertex) :
    (conditionalFailure state (windowRound inp t ht) v:ℝ)≤Real.exp (-(n:ℝ)^(55/100:ℝ)) := by
  have raw:=sharper_vertex_quantified inp t ht state nd cap v
  have ex:=relative_exp_bound (V:=1) (s:=0) w (Nat.one_le_pow _ _ (by have:=w.base; omega)) (by omega)
    (conditionalFailure state (windowRound inp t ht) v) 1 (by simpa only [Nat.cast_one,one_mul] using raw) (by norm_num)
  simpa only [Rat.cast_one,mul_one] using ex

/-- Conditional on any legal incoming history, the actual all-vertex
abort event has the manuscript's exp(-n^0.3) bound. -/
theorem round_abort_exp {n : ℕ} (w : PaperScale.Window n)
    {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {R C : ℕ} (inp : Input G k θ D (PaperScale.B n) R C) (vertices : G.vertexCount≤n^3)
    (t : ℕ) (ht : t<numberOfRounds (PaperScale.B n)) (state : State G)
    (nd : state.live.Nodup) (cap : CheckedRound.Cap k θ D (PaperScale.B n) t state) :
    let r:=windowRound inp t ht
    (((drawChoices state r).expect (fun b=>indicator (!(degreeCheck (step state b) r.nextCap)))):ℝ)
      ≤Real.exp (-(n:ℝ)^(3/10:ℝ)) := by
  let r:=windowRound inp t ht
  let bad:=(drawChoices state r).expect (fun b=>indicator (!(degreeCheck (step state b) r.nextCap)))
  have raw:=sharper_stop_quantified inp t ht state nd cap
  have ex:=relative_exp_bound (s:=0) w (w.vertex_bound vertices) (by omega) bad 1 raw (by norm_num)
  have powers:=Real.rpow_le_rpow_of_exponent_le (window_one w) (show (3/10:ℝ)≤55/100 by norm_num)
  have res : (bad:ℝ)≤Real.exp (-(n:ℝ)^(55/100:ℝ)) := by
    simpa only [Rat.cast_one,mul_one] using ex
  exact res.trans (Real.exp_le_exp.mpr (neg_le_neg powers))

/-- Even after dividing by an entire prescribed target-round baseline,
including all s surviving targets, the degree-check loss is exp(-n^0.2).
The count of due targets may be any u<=s. -/
theorem target_check_loss_exp {n : ℕ} (w : PaperScale.Window n)
    {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {R C : ℕ} (inp : Input G k θ D (PaperScale.B n) R C) (vertices : G.vertexCount≤n^3)
    (t : ℕ) (ht : t<numberOfRounds (PaperScale.B n)) (state : State G)
    (nd : state.live.Nodup) (cap : CheckedRound.Cap k θ D (PaperScale.B n) t state)
    (s u : ℕ) (su : u≤s) (size : (s:ℝ)≤(n:ℝ)^(1/10:ℝ)) :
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
  have ex:=relative_exp_bound w (w.vertex_bound vertices) (w.target_bound size) bad W raw floor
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
theorem target_checked_exponential {n : ℕ} (w : PaperScale.Window n)
    {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ} {θ : G.VertexType→ℚ} {D : ℚ}
    {R C : ℕ} (inp : Input G k θ D (PaperScale.B n) R C) (vertices : G.vertexCount≤n^3)
    (t : ℕ) (ht : t<numberOfRounds (PaperScale.B n)) (state : State G) (sound : Sound state)
    (cap : CheckedRound.Cap k θ D (PaperScale.B n) t state) (due later : List G.Edge)
    (matching : G.IsMatching (due++later)) (live : ∀e∈due++later,e∈state.live)
    (size : ((due++later).length:ℝ)≤(n:ℝ)^(1/10:ℝ)) :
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
  have loss:=target_check_loss_exp w inp vertices t ht state sound.2.1 cap
    (due++later).length due.length (by simp) size
  change (bad:ℝ)≤Real.exp (-(n:ℝ)^(1/5:ℝ))*(W:ℝ) at loss
  change 0<(Z:ℝ) ∧ (1-Real.exp (-(n:ℝ)^(1/5:ℝ)))*(W:ℝ)≤(chk:ℝ)*(Z:ℝ) ∧
    (chk:ℝ)*(Z:ℝ)≤(W:ℝ)
  refine ⟨?_,?_,UR⟩
  · have z : 0<(1-r.proposal)^(due.length+liveExcess G state (targetVertices G (due++later))) :=
      pow_pos (by change 0<1-pp; linarith only [hp.2]) _
    exact_mod_cast z
  · nlinarith only [LR,loss]

end
end NoFourCircle.NibbleExponentialBounds
