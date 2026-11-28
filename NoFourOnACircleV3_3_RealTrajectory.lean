import NoFourOnACircleV3_2_PaperScale
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace NoFourCircle.NibbleSchedule
open scoped BigOperators
noncomputable section

/-- The sharp real exponential estimate used for a weak type. -/
theorem weak_real_exponential {x : ℝ} (hx : 0 ≤ x) (hweak : 2*x ≤ 1) :
    Real.exp (-2*x) ≤ 1-x := by
  have hp : 0 < 1-x := by linarith
  have invbound : (1-x)⁻¹ ≤ 1+2*x := by
    rw [inv_eq_one_div,div_le_iff₀ hp]
    nlinarith
  have logbound := Real.one_sub_inv_le_log_of_pos hp
  have h : -2*x ≤ Real.log (1-x) := by linarith
  simpa only [Real.exp_log hp] using Real.exp_le_exp.mpr h

/-- The literal logarithmic inequality for the actual weak-type trajectory. -/
theorem weak_trajectory_log (θ h η b : ℚ) (t : ℕ) (hθ : 0 ≤ θ)
    (weak : 2*θ ≤ 1) (hb : 0 ≤ b) (elapsed : h*geometricTime η t ≤ 1-b) :
    -Real.log (z θ h η t:ℝ) ≤ 2*(θ:ℝ) := by
  have lower := cumulative_lower θ h η b t hθ elapsed
  have w : (1-θ:ℚ) ≤ z θ h η t := by nlinarith only [lower,mul_nonneg hθ hb]
  have bound : Real.exp (-2*(θ:ℝ)) ≤ (z θ h η t:ℝ) :=
    (weak_real_exponential (by exact_mod_cast hθ) (by exact_mod_cast weak)).trans (by exact_mod_cast w)
  have pos : (0:ℝ) < (z θ h η t:ℝ) := (Real.exp_pos _).trans_le bound
  have logbound := (Real.le_log_iff_exp_le pos).2 bound
  linarith only [logbound]

private theorem real_product_induction {I : Type} (slots : List I) (θ : I → ℚ)
    (h η b : ℚ) (t : ℕ) (elapsed : h*geometricTime η t ≤ 1-b)
    (theta : ∀ i ∈ slots, 0 ≤ θ i ∧ θ i ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    Real.exp (-2 * (((slots.filter (fun i => decide (2*θ i ≤ 1))).map θ).sum : ℝ)) *
      (b:ℝ)^((slots.filter (fun i => !decide (2*θ i ≤ 1))).length) ≤
      (P slots θ h η t : ℝ) := by
  induction slots with
  | nil => simp [P,slotProduct,Nibble.product]
  | cons i slots ih =>
    have th := theta i (by simp)
    have ih := ih (fun j hj => theta j (List.mem_cons_of_mem _ hj))
    have lower := cumulative_lower (θ i) h η b t th.1 elapsed
    have zl : b ≤ z (θ i) h η t := by nlinarith [mul_nonneg (sub_nonneg.mpr th.2) (sub_nonneg.mpr hb.2)]
    have zp : (0:ℝ) ≤ (z (θ i) h η t : ℝ) := by exact_mod_cast hb.1.trans zl
    have bp : (0:ℝ) ≤ b := by exact_mod_cast hb.1
    by_cases weak : 2*θ i ≤ 1
    · have w : (1-θ i:ℚ) ≤ z (θ i) h η t := by nlinarith [mul_nonneg th.1 hb.1]
      have factor : Real.exp (-2*(θ i:ℝ)) ≤ (z (θ i) h η t:ℝ) := by
        apply (weak_real_exponential (by exact_mod_cast th.1) (by exact_mod_cast weak)).trans
        exact_mod_cast w
      simp only [List.filter_cons,weak,decide_true,Bool.not_true,Bool.false_eq_true,
        if_true,if_false,List.map_cons,List.sum_cons,Rat.cast_add] at *
      change Real.exp (-2*((θ i:ℝ)+_)) * (b:ℝ)^_ ≤
        ((z (θ i) h η t:ℚ) * P slots θ h η t:ℚ)
      rw [mul_add,Real.exp_add,Rat.cast_mul]
      have result := mul_le_mul factor ih
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg bp _)) zp
      simpa only [mul_assoc] using result
    · simp only [List.filter_cons,weak,decide_false,Bool.not_false,Bool.false_eq_true,
        if_true,if_false,List.length_cons] at *
      change Real.exp (-2*(_ : ℝ)) * (b:ℝ)^(_+1) ≤
        ((z (θ i) h η t:ℚ) * P slots θ h η t:ℚ)
      rw [pow_succ,Rat.cast_mul]
      have result := mul_le_mul (show (b:ℝ) ≤ (z (θ i) h η t:ℝ) by exact_mod_cast zl) ih
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg bp _)) zp
      convert result using 1
      ring

/-- A real strengthening of the dyadic certificate for the same rational trajectory. -/
theorem common_product_real_lower {I : Type} (slots : List I) (θ : I → ℚ)
    (h η b : ℚ) (t R : ℕ) (elapsed : h*geometricTime η t ≤ 1-b)
    (theta : ∀ i ∈ slots, 0 ≤ θ i ∧ θ i ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (weakSum : ((slots.filter (fun i => decide (2*θ i ≤ 1))).map θ).sum ≤ (80*R:ℕ))
    (strongCount : (slots.filter (fun i => !decide (2*θ i ≤ 1))).length ≤ 336) :
    Real.exp (-160*(R:ℝ)) * (b:ℝ)^336 ≤ (P slots θ h η t:ℝ) := by
  have e : Real.exp (-160*(R:ℝ)) ≤
      Real.exp (-2*(((slots.filter (fun i => decide (2*θ i ≤ 1))).map θ).sum:ℝ)) := by
    apply Real.exp_le_exp.mpr
    have w : (((slots.filter (fun i => decide (2*θ i ≤ 1))).map θ).sum:ℝ) ≤ 80*(R:ℝ) := by
      exact_mod_cast weakSum
    linarith
  have b : (b:ℝ)^336 ≤ (b:ℝ)^((slots.filter (fun i => !decide (2*θ i ≤ 1))).length) := by
    exact pow_le_pow_of_le_one (by exact_mod_cast hb.1) (by exact_mod_cast hb.2) strongCount
  exact (mul_le_mul e b (by positivity) (Real.exp_pos _).le).trans
    (real_product_induction slots θ h η _ t elapsed theta hb)

/-- The sharp real bound for every actual integer round, including the endpoint. -/
theorem scheduled_product_real_lower {I : Type} (slots : List I) (θ : I → ℚ)
    (B R t : ℕ) (hB : 2 ≤ B) (ht : t ≤ numberOfRounds B)
    (theta : ∀ i ∈ slots, 0 ≤ θ i ∧ θ i ≤ 1)
    (weakSum : ((slots.filter (fun i => decide (2*θ i ≤ 1))).map θ).sum ≤ (80*R:ℕ))
    (strongCount : (slots.filter (fun i => !decide (2*θ i ≤ 1))).length ≤ 336) :
    let b : ℚ := 1/(B:ℚ)
    Real.exp (-160*(R:ℝ)) * (b:ℝ)^336 ≤ (P slots θ (b^4) (b^5000) t:ℝ) := by
  let b : ℚ := 1/(B:ℚ)
  obtain ⟨bp,bhalf,time,slow⟩ := integer_round_parameters B hB
  have bounds : 0 ≤ b ∧ b ≤ 1 := ⟨bp.le,by dsimp [b]; linarith⟩
  have elapsed := elapsed_bound b (b^4) (b^5000) (numberOfRounds B) t ht bounds
    (by positivity) (by positivity) time.le slow
  exact common_product_real_lower slots θ (b^4) (b^5000) b t R elapsed.2 theta bounds weakSum strongCount

private theorem slot_product_range {I : Type} (slots : List I) (f : I → ℚ)
    (bounds : ∀ i ∈ slots, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ slotProduct slots f ∧ slotProduct slots f ≤ 1 := by
  induction slots with
  | nil => simp [slotProduct,Nibble.product]
  | cons i slots ih =>
    have a := bounds i (by simp)
    have b := ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj))
    change 0 ≤ f i*slotProduct slots f ∧ f i*slotProduct slots f ≤ 1
    exact ⟨mul_nonneg a.1 b.1, (mul_le_mul a.2 b.2 b.1 (by norm_num)).trans (by norm_num)⟩

/-- A used slot contributes a genuine factor of the common product. -/
theorem product_le_slot {I : Type} (slots : List I) (f : I → ℚ)
    (bounds : ∀ i ∈ slots, 0 ≤ f i ∧ f i ≤ 1) (i : I) (hi : i ∈ slots) :
    slotProduct slots f ≤ f i := by
  induction slots with
  | nil => simp at hi
  | cons j slots ih =>
    have a := bounds j (by simp)
    have tail := slot_product_range slots f (fun k hk => bounds k (List.mem_cons_of_mem _ hk))
    change f j * slotProduct slots f ≤ f i
    rcases List.mem_cons.mp hi with rfl|hi
    · exact (mul_le_mul_of_nonneg_left tail.2 a.1).trans (by simp)
    · have old := ih (fun k hk => bounds k (List.mem_cons_of_mem _ hk)) hi
      exact (mul_le_mul_of_nonneg_right a.2 tail.1).trans (by simpa using old)

end
end NoFourCircle.NibbleSchedule

namespace NoFourCircle.PaperScale
noncomputable section

/-- The exponent 0.00496 is the sum of the weak and strong contributions. -/
theorem trajectory_real_scale (n : ℕ) (hn : 1 ≤ n) (hb : 0 < B n) :
    (n:ℝ)^(-0.00496:ℝ) ≤ Real.exp (-160*(R n:ℝ)) * (1/(B n:ℝ))^336 := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have bp : (0:ℝ) < B n := by exact_mod_cast hb
  have logn : 0 ≤ Real.log n := Real.log_nonneg n1
  have r : (R n:ℝ) ≤ Real.log n / 100000 := Nat.floor_le (by positivity)
  have base : (B n:ℝ) ≤ x n := Nat.floor_le (Real.rpow_nonneg np.le _)
  have logb : Real.log (B n) ≤ Real.log n / 100000 := by
    have hh := Real.log_le_log bp base
    rw [x,Real.log_rpow np] at hh
    convert hh using 1
    ring
  have eq : Real.exp (-160*(R n:ℝ)) * (1/(B n:ℝ))^336 =
      Real.exp (-160*(R n:ℝ)-336*Real.log (B n)) := by
    have power : Real.exp (336*Real.log (B n)) = (B n:ℝ)^336 := by
      simpa only [Nat.cast_ofNat,Real.exp_log bp] using Real.exp_nat_mul (Real.log (B n)) 336
    simp only [Real.exp_sub,power,div_eq_mul_inv,one_mul,inv_pow]
  rw [eq,Real.rpow_def_of_pos np]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem trajectory_real_scale_weaker (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)^(-0.01:ℝ) ≤ (n:ℝ)^(-0.00496:ℝ) := by
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

/-- The complete sharp product chain, for the parameters produced from paper data. -/
theorem actual_product_real_lower {n : ℕ} (hn : 1 ≤ n) (w : Window n)
    {G : FiniteTypedHypergraph} {k : G.VertexType → ℕ} {d : ℝ} {u : G.VertexType → ℝ}
    (data : Data n G k d u) (rankPos : 0 < (NibbleSchedule.canonicalSlots G k).length)
    (t : ℕ) (ht : t ≤ NibbleSchedule.numberOfRounds (B n)) :
    let θ := fun i => roundType (B n) (u i)
    let b : ℚ := 1/(B n:ℚ)
    (n:ℝ)^(-0.00496:ℝ) ≤ (NibbleSchedule.P (NibbleSchedule.canonicalSlots G k)
      θ (b^4) (b^5000) t:ℝ) := by
  have input := (paper_input w data rankPos).1
  have theta i : 0 ≤ roundType (B n) (u i) ∧ roundType (B n) (u i) ≤ 1 :=
    ⟨(show 0 ≤ NibbleScale.scale (B n) (-1) by unfold NibbleScale.scale; positivity).trans
      (input.typeRange i).1,(input.typeRange i).2⟩
  have lower := NibbleSchedule.scheduled_product_real_lower (NibbleSchedule.canonicalSlots G k)
    (fun i => roundType (B n) (u i)) (B n) (R n) t w.base ht
    (fun i _ => theta i) input.weakMass input.strongCount
  have numeric := trajectory_real_scale n hn (by have := w.base; omega)
  push_cast at lower
  exact numeric.trans lower

set_option maxHeartbeats 1000000 in
/-- The paper's real degree envelope holds for every used type in every actual round. -/
theorem actual_capacity_real_bounds {n : ℕ} (hn : 1 ≤ n) (w : Window n)
    {G : FiniteTypedHypergraph} {k : G.VertexType → ℕ} {d : ℝ} {u : G.VertexType → ℝ}
    (data : Data n G k d u) (rankPos : 0 < (NibbleSchedule.canonicalSlots G k).length)
    (t : ℕ) (ht : t ≤ NibbleSchedule.numberOfRounds (B n))
    (i : G.VertexType) (hi : i ∈ NibbleSchedule.canonicalSlots G k) :
    let θ := fun i => roundType (B n) (u i)
    let b : ℚ := 1/(B n:ℚ)
    let D := roundDegree (B n) d
    (n:ℝ)^(0.95:ℝ) ≤ (NibbleSchedule.capacity (NibbleSchedule.canonicalSlots G k)
      θ (b^4) (b^5000) D t i:ℝ) ∧
    (NibbleSchedule.capacity (NibbleSchedule.canonicalSlots G k)
      θ (b^4) (b^5000) D t i:ℝ) ≤ 3*n := by
  let θ := fun i => roundType (B n) (u i)
  let b : ℚ := 1/(B n:ℚ)
  let D := roundDegree (B n) d
  let slots := NibbleSchedule.canonicalSlots G k
  let p := NibbleSchedule.P slots θ (b^4) (b^5000) t
  let zz := NibbleSchedule.z (θ i) (b^4) (b^5000) t
  let growth : ℚ := (1+b^5000)^t
  have input := (paper_input w data rankPos).1
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have B10 : 10 ≤ B n := (by decide : 10 ≤ 2^4).trans
    ((Nat.pow_le_pow_right (by decide) (by decide)).trans w.huge)
  have Bp : (0:ℝ) < B n := by exact_mod_cast (show 0 < B n by omega)
  have n10 : (10:ℝ) ≤ n := by
    have bx : (B n:ℝ) ≤ (n:ℝ)^(1/100000:ℝ) := w.lower
    have xx : (n:ℝ)^(1/100000:ℝ) ≤ n := by
      simpa using Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (1/100000:ℝ) ≤ 1)
    exact (by exact_mod_cast B10 : (10:ℝ) ≤ B n).trans (bx.trans xx)
  have bp : 0 < b := by dsimp [b]; positivity
  have b10 : (b:ℝ) ≤ 1/10 := by
    dsimp [b]; push_cast
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast B10)
  have bb : 0 ≤ b ∧ b ≤ 1 := ⟨bp.le,by exact_mod_cast (show (b:ℝ) ≤ 1 by linarith)⟩
  have theta j : b ≤ θ j ∧ θ j ≤ 1 := by
    simpa [NibbleScale.scale,b,θ,one_div] using input.typeRange j
  obtain ⟨_,_,time,slow⟩ := NibbleSchedule.integer_round_parameters (B n) w.base
  have elapsed := NibbleSchedule.elapsed_bound b (b^4) (b^5000)
    (NibbleSchedule.numberOfRounds (B n)) t ht bb (by positivity) (by positivity) time.le slow
  have ranges j : b ≤ NibbleSchedule.z (θ j) (b^4) (b^5000) t ∧
      NibbleSchedule.z (θ j) (b^4) (b^5000) t ≤ 1 :=
    NibbleSchedule.z_range (θ j) b (b^4) (b^5000) _ t ht bb
      ⟨bp.le.trans (theta j).1,(theta j).2⟩ (by positivity) (by positivity) time.le slow
  have zp : (0:ℝ) < zz := by exact_mod_cast bp.trans_le (ranges i).1
  have zu : (zz:ℝ) ≤ 1 := by exact_mod_cast (ranges i).2
  have pl : (n:ℝ)^(-0.01:ℝ) ≤ (p:ℝ) :=
    (trajectory_real_scale_weaker n hn).trans (actual_product_real_lower hn w data rankPos t ht)
  have p0 : (0:ℝ) ≤ p := (Real.rpow_nonneg np.le _).trans pl
  have pz : (p:ℝ) ≤ zz := by
    exact_mod_cast NibbleSchedule.product_le_slot slots
      (fun j => NibbleSchedule.z (θ j) (b^4) (b^5000) t)
      (fun j _ => ⟨bp.le.trans (ranges j).1,(ranges j).2⟩) i hi
  have gl : (1:ℝ) ≤ growth := by
    exact_mod_cast (one_le_pow₀ (show (1:ℚ) ≤ 1+b^5000 by
      have z : 0 ≤ b^5000 := by positivity
      linarith only [z]) (n:=t))
  have gu : (growth:ℝ) ≤ 11/10 := by
    have e : (growth:ℝ) ≤ 1+(b:ℝ) := by exact_mod_cast elapsed.1
    linarith
  have dp : 0 ≤ d := (Real.rpow_nonneg np.le _).trans data.lowerD
  have Dformula : (D:ℝ) = (⌈d⌉₊:ℝ)*(1+(b:ℝ)) := by simp [D,b,roundDegree]
  have dD : d ≤ (D:ℝ) := by
    rw [Dformula]
    nlinarith only [Nat.le_ceil d,mul_nonneg (dp.trans (Nat.le_ceil d)) (show (0:ℝ) ≤ b by exact_mod_cast bp.le)]
  have Dl : (n:ℝ)^(0.98:ℝ) ≤ (D:ℝ) := by
    rw [show (0.98:ℝ) = 98/100 by norm_num]
    exact data.lowerD.trans dD
  have Dp : (0:ℝ) ≤ D := dp.trans dD
  have Du : (D:ℝ) ≤ 5/2*(n:ℝ) := by
    have ceil : (⌈d⌉₊:ℝ) ≤ 2*n+1 := by linarith only [Nat.ceil_lt_add_one dp,data.upperD]
    rw [Dformula]
    have q := mul_le_mul ceil (show 1+(b:ℝ) ≤ 11/10 by linarith)
      (by positivity : (0:ℝ) ≤ 1+(b:ℝ)) (by positivity : (0:ℝ) ≤ 2*n+1)
    linarith only [q,n10]
  have tl : (n:ℝ)^(-(1/100000):ℝ) ≤ (θ i:ℝ) := by
    have inv := one_div_le_one_div_of_le Bp w.lower
    rw [Real.rpow_neg np.le]
    have lower : ((n:ℝ)^(1/100000:ℝ))⁻¹ ≤ (b:ℝ) := by simpa [x,b,one_div] using inv
    exact lower.trans (by exact_mod_cast (theta i).1)
  have tp : (0:ℝ) ≤ θ i := by exact_mod_cast bp.le.trans (theta i).1
  have tu : (θ i:ℝ) ≤ 1 := by exact_mod_cast (theta i).2
  have triple : (n:ℝ)^(-(1/100000):ℝ) * (n:ℝ)^(0.98:ℝ) * (n:ℝ)^(-0.01:ℝ) ≤
      (θ i:ℝ)*(D:ℝ)*(p:ℝ) :=
    mul_le_mul (mul_le_mul tl Dl (Real.rpow_nonneg np.le _) tp) pl
      (Real.rpow_nonneg np.le _) (mul_nonneg tp Dp)
  have power : (n:ℝ)^(0.95:ℝ) ≤
      (n:ℝ)^(-(1/100000):ℝ) * (n:ℝ)^(0.98:ℝ) * (n:ℝ)^(-0.01:ℝ) := by
    rw [←Real.rpow_add np,←Real.rpow_add np]
    exact Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)
  have numerator : (θ i:ℝ)*(D:ℝ)*(p:ℝ) ≤ (θ i:ℝ)*(D:ℝ)*(growth:ℝ)*(p:ℝ) := by
    nlinarith only [mul_nonneg (mul_nonneg tp Dp) p0,
      mul_nonneg (mul_nonneg (mul_nonneg tp Dp) p0) (sub_nonneg.mpr gl)]
  have num0 : 0 ≤ (θ i:ℝ)*(D:ℝ)*(growth:ℝ)*(p:ℝ) := by positivity
  change (n:ℝ)^(0.95:ℝ) ≤ (NibbleSchedule.capacity slots θ (b^4) (b^5000) D t i:ℝ) ∧
    (NibbleSchedule.capacity slots θ (b^4) (b^5000) D t i:ℝ) ≤ 3*n
  have formula : (NibbleSchedule.capacity slots θ (b^4) (b^5000) D t i:ℝ) =
      (θ i:ℝ)*(D:ℝ)*(growth:ℝ)*(p:ℝ)/(zz:ℝ) := by
    dsimp [NibbleSchedule.capacity,growth,p,zz]
    push_cast
    rfl
  rw [formula]
  constructor
  · apply (power.trans (triple.trans numerator)).trans
    apply (le_div_iff₀ zp).2
    exact (mul_le_mul_of_nonneg_left zu num0).trans (by simp)
  · have raw : (θ i:ℝ)*(D:ℝ)*(growth:ℝ)*(p:ℝ)/(zz:ℝ) ≤ (D:ℝ)*(growth:ℝ) := by
      apply (div_le_iff₀ zp).2
      have q : (θ i:ℝ)*(p:ℝ) ≤ (zz:ℝ) :=
        (mul_le_mul_of_nonneg_right tu p0).trans (by simpa using pz)
      have h := mul_le_mul_of_nonneg_left q (mul_nonneg Dp (by linarith : (0:ℝ) ≤ growth))
      nlinarith only [h]
    have scale := mul_le_mul Du gu (by linarith : (0:ℝ) ≤ growth) (by positivity : (0:ℝ) ≤ 5/2*(n:ℝ))
    exact raw.trans (scale.trans (by nlinarith only [np.le]))

end
end NoFourCircle.PaperScale
