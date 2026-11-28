import NoFourOnACircleV3_3_TotientAbel
import NoFourOnACircleV3_3_TotientMoebius

namespace NoFourCircle.TotientQuantitative
open Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

def cubicTail (R : ℕ) : ℝ :=
  ∑' i : ℕ, (Nat.totient (R+i+1):ℝ)/((R+i+1:ℕ):ℝ)^3

theorem cubic_summable : Summable (fun h : ℕ => (Nat.totient h:ℝ)/(h:ℝ)^3) := by
  apply Summable.of_norm_bounded (g:=fun h : ℕ=>1/(h:ℝ)^2)
    (Real.summable_one_div_nat_pow.mpr (by decide))
  intro h
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos h with rfl|hp
  · simp
  have p : (0:ℝ)<h := by exact_mod_cast hp
  calc
    _ ≤ (h:ℝ)/(h:ℝ)^3 := div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le h) (by positivity)
    _ = _ := by field_simp

theorem cubic_tail_summable (R : ℕ) :
    Summable (fun i : ℕ => (Nat.totient (R+i+1):ℝ)/((R+i+1:ℕ):ℝ)^3) := by
  exact cubic_summable.comp_injective (i:=fun i=>R+i+1) (fun _ _ h=>by dsimp at h; omega)

/-- The truncation beyond the board side costs at most a reciprocal. -/
theorem cubic_tail_le_reciprocal {R : ℕ} (rp : 1≤R) : cubicTail R≤1/(R:ℝ) := by
  apply le_of_tendsto (cubic_tail_summable R).hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro j
  have each (i : ℕ) : (Nat.totient (R+i+1):ℝ)/((R+i+1:ℕ):ℝ)^3 ≤
      1/((R+i+1:ℕ):ℝ)^2 := by
    have positive : (0:ℝ)<((R+i+1:ℕ):ℝ) := by positivity
    calc
      _ ≤ ((R+i+1:ℕ):ℝ)/((R+i+1:ℕ):ℝ)^3 :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le (R+i+1)) (by positivity)
      _ = _ := by field_simp
  have bound := (Finset.sum_le_sum (fun i (_ : i∈range j)=>each i)).trans (inverse_square_interval rp j)
  exact bound.trans (sub_le_self _ (by positivity))

theorem extended_shell_tail_cost {n : ℕ} (np : 1≤n) :
    (7/60:ℝ)*(n:ℝ)^5*cubicTail n≤(n:ℝ)^4 := by
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have bound := mul_le_mul_of_nonneg_left (cubic_tail_le_reciprocal np)
    (show 0≤(7/60:ℝ)*(n:ℝ)^5 by positivity)
  have eq : (7/60:ℝ)*(n:ℝ)^5*(1/(n:ℝ))=(7/60:ℝ)*(n:ℝ)^4 := by field_simp
  rw [eq] at bound
  exact bound.trans (by nlinarith only [pow_nonneg p.le 4])

theorem logarithmic_ratio_antitone {r h : ℝ} (rp : 1≤r) (rh : r≤h) :
    (2+Real.log h)/h ≤ (2+Real.log r)/r := by
  have rpos : 0<r := by linarith
  have hpos : 0<h := rpos.trans_le rh
  have lr : 0≤Real.log r := Real.log_nonneg rp
  have logbound := Real.log_le_sub_one_of_pos (div_pos hpos rpos)
  rw [Real.log_div hpos.ne' rpos.ne'] at logbound
  have multiplied := mul_le_mul_of_nonneg_right logbound rpos.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ rpos.ne',one_mul] at multiplied
  apply (div_le_div_iff₀ hpos rpos).mpr
  nlinarith only [multiplied,rh,mul_nonneg (sub_nonneg.mpr rh) lr]

theorem logarithmic_square_envelope
    (estimate : ∀n,1≤n→|summatory n-3/Real.pi^2*(n:ℝ)^2|≤(n:ℝ)*(2+Real.log n))
    {R : ℕ} (rp : 1≤R) :
    ∀h, R≤h → |summatory h-3/Real.pi^2*(h:ℝ)^2| ≤
      ((2+Real.log R)/(R:ℝ))*(h:ℝ)^2 := by
  intro h rh
  have p : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have ratio := logarithmic_ratio_antitone (by exact_mod_cast rp : (1:ℝ)≤R)
    (by exact_mod_cast rh : (R:ℝ)≤h)
  have scaled := mul_le_mul_of_nonneg_right ratio (sq_nonneg (h:ℝ))
  have eq : ((2+Real.log h)/(h:ℝ))*(h:ℝ)^2=(h:ℝ)*(2+Real.log h) := by field_simp
  rw [eq] at scaled
  exact (estimate h (rp.trans rh)).trans scaled

private theorem quadratic_step (x : ℝ) (xp : 1≤x) :
    0 ≤ 2/x-2/(x+1)-((x+1)^2-x^2)/(x+1)^3 ∧
    2/x-2/(x+1)-((x+1)^2-x^2)/(x+1)^3 ≤
      5*(1/x^2-1/(x+1)^2) := by
  have p : 0<x := by linarith
  have q : 0<x+1 := by positivity
  constructor <;> field_simp <;> nlinarith [sq_nonneg x]

private theorem quadratic_partial {R : ℕ} (rp : 1≤R) (j : ℕ) :
    let Q := ∑ i∈range j, (((R+i+1:ℕ):ℝ)^2-((R+i:ℕ):ℝ)^2)/((R+i+1:ℕ):ℝ)^3
    0 ≤ (2/(R:ℝ)-2/((R+j:ℕ):ℝ))-Q ∧
    (2/(R:ℝ)-2/((R+j:ℕ):ℝ))-Q ≤ 5*(1/(R:ℝ)^2-1/((R+j:ℕ):ℝ)^2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := quadratic_step ((R+j:ℕ):ℝ) (by exact_mod_cast (show 1≤R+j by omega))
    dsimp only at ih ⊢
    rw [sum_range_succ]
    simp only [Nat.cast_add,Nat.cast_one,add_assoc] at ih step ⊢
    exact ⟨by linarith only [ih.1,step.1],by linarith only [ih.2,step.2]⟩

theorem cubic_partial_error
    (estimate : ∀n,1≤n→|summatory n-3/Real.pi^2*(n:ℝ)^2|≤(n:ℝ)*(2+Real.log n))
    {R : ℕ} (rp : 1≤R) (j : ℕ) :
    |(∑i∈range j,(Nat.totient (R+i+1):ℝ)/((R+i+1:ℕ):ℝ)^3)-
      (3/Real.pi^2)*(2/(R:ℝ)-2/((R+j:ℕ):ℝ))| ≤
      5*((2+Real.log R)/(R:ℝ))/(R:ℝ)+5*(3/Real.pi^2)/(R:ℝ)^2 := by
  let B := fun n => summatory n-(3/Real.pi^2)*(n:ℝ)^2
  let δ := (2+Real.log R)/(R:ℝ)
  let c := 3/Real.pi^2
  let Q := ∑i∈range j,(((R+i+1:ℕ):ℝ)^2-((R+i:ℕ):ℝ)^2)/((R+i+1:ℕ):ℝ)^3
  have rpos : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have lr : 0≤Real.log R := Real.log_nonneg (by exact_mod_cast rp)
  have dn : 0≤δ := by dsimp [δ]; positivity
  have cn : 0≤c := by dsimp [c]; positivity
  have abel := abel_cube_error B rp dn (logarithmic_square_envelope estimate rp) j
  have qbounds := quadratic_partial rp j
  change 0≤(2/(R:ℝ)-2/((R+j:ℕ):ℝ))-Q ∧
    (2/(R:ℝ)-2/((R+j:ℕ):ℝ))-Q ≤5*(1/(R:ℝ)^2-1/((R+j:ℕ):ℝ)^2) at qbounds
  have qbound : |Q-(2/(R:ℝ)-2/((R+j:ℕ):ℝ))|≤5/(R:ℝ)^2 := by
    rw [abs_sub_comm,abs_of_nonneg qbounds.1]
    have nn : 0≤1/((R+j:ℕ):ℝ)^2 := by positivity
    simp only [div_eq_mul_inv] at nn qbounds ⊢
    linarith only [qbounds.2,nn]
  have identity : (∑i∈range j,(Nat.totient (R+i+1):ℝ)/((R+i+1:ℕ):ℝ)^3) =
      (∑i∈range j,(B (R+i+1)-B (R+i))/((R+i+1:ℕ):ℝ)^3)+c*Q := by
    dsimp only [Q]
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have step : summatory (R+i+1)=summatory (R+i)+(Nat.totient (R+i+1):ℝ) := by
      simp only [summatory,Finset.sum_Icc_succ_top (by omega : 1≤R+i+1)]
    dsimp [B,c]
    rw [step]
    ring
  rw [identity]
  have tri := abs_add_le (∑i∈range j,(B (R+i+1)-B (R+i))/((R+i+1:ℕ):ℝ)^3)
    (c*(Q-(2/(R:ℝ)-2/((R+j:ℕ):ℝ))))
  rw [abs_mul,abs_of_nonneg cn] at tri
  have scaled := mul_le_mul_of_nonneg_left qbound cn
  change |_+c*Q-c*(2/(R:ℝ)-2/((R+j:ℕ):ℝ))| ≤ 5*δ/(R:ℝ)+5*c/(R:ℝ)^2
  rw [show (∑i∈range j,(B (R+i+1)-B (R+i))/((R+i+1:ℕ):ℝ)^3)+c*Q-
      c*(2/(R:ℝ)-2/((R+j:ℕ):ℝ)) =
      (∑i∈range j,(B (R+i+1)-B (R+i))/((R+i+1:ℕ):ℝ)^3)+
      c*(Q-(2/(R:ℝ)-2/((R+j:ℕ):ℝ))) by ring]
  simp only [div_eq_mul_inv] at tri scaled abel ⊢
  nlinarith only [tri,scaled,abel]

/-- Infinite, literal totient tail; the quantitative summatory assumption is
instantiated by the closed Möbius theorem in the final exported endpoint. -/
theorem cubic_tail_error_of_summatory
    (estimate : ∀n,1≤n→|summatory n-3/Real.pi^2*(n:ℝ)^2|≤(n:ℝ)*(2+Real.log n))
    {R : ℕ} (rp : 1≤R) :
    |cubicTail R-6/(Real.pi^2*(R:ℝ))|≤50*Real.log (2*(R:ℝ))/(R:ℝ)^2 := by
  have sumlimit := (cubic_tail_summable R).hasSum.tendsto_sum_nat
  have grows : Tendsto (fun j : ℕ=>((R+j:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun j : ℕ=>(j:ℝ)) _ tendsto_natCast_atTop_atTop
    intro j
    change (j:ℝ)≤((R+j:ℕ):ℝ)
    exact_mod_cast (show j≤R+j by omega)
  have reciprocal : Tendsto (fun j : ℕ=>2/((R+j:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp grows).const_mul 2
  have reference := (reciprocal.const_sub (2/(R:ℝ))).const_mul (3/Real.pi^2)
  have limit := (sumlimit.sub reference).abs
  have finite := le_of_tendsto limit (Filter.Eventually.of_forall (cubic_partial_error estimate rp))
  have rpos : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have lr : 0≤Real.log R := Real.log_nonneg (by exact_mod_cast rp)
  have pi1 : 1≤Real.pi^2 := by nlinarith only [Real.two_le_pi]
  have c : 3/Real.pi^2≤3 := (div_le_iff₀ (pow_pos Real.pi_pos 2)).mpr (by linarith only [pi1])
  have log2 : (1/2:ℝ)≤Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    exact h
  have numerator : 5*(2+Real.log R)+5*(3/Real.pi^2)≤50*Real.log (2*(R:ℝ)) := by
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) rpos.ne']
    linarith only [c,log2,lr]
  have algebra : 5*((2+Real.log R)/(R:ℝ))/(R:ℝ)+5*(3/Real.pi^2)/(R:ℝ)^2 =
      (5*(2+Real.log R)+5*(3/Real.pi^2))/(R:ℝ)^2 := by field_simp
  have lhs : |cubicTail R-6/(Real.pi^2*(R:ℝ))| =
      |(∑'i : ℕ,(Nat.totient (R+i+1):ℝ)/((R+i+1:ℕ):ℝ)^3)-
        3/Real.pi^2*(2/(R:ℝ)-0)| := by unfold cubicTail; congr 1; ring
  rw [lhs]
  exact finite.trans (algebra ▸ div_le_div_of_nonneg_right numerator (sq_nonneg (R:ℝ)))

/-- The printed quantitative tail, with an explicit absolute constant. -/
theorem cubic_tail_error {R : ℕ} (rp : 1≤R) :
    |cubicTail R-6/(Real.pi^2*(R:ℝ))|≤50*Real.log (2*(R:ℝ))/(R:ℝ)^2 :=
  cubic_tail_error_of_summatory summatory_error rp

theorem cubic_tail_isBigO :
    (fun R : ℕ=>cubicTail R-6/(Real.pi^2*(R:ℝ))) =O[atTop]
      (fun R : ℕ=>Real.log (2*(R:ℝ))/(R:ℝ)^2) := by
  apply Asymptotics.IsBigO.of_bound 50
  filter_upwards [eventually_ge_atTop (1:ℕ)] with R rp
  have lognon : 0≤Real.log (2*(R:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1≤2*R by omega))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (div_nonneg lognon (sq_nonneg _))]
  simpa only [mul_div_assoc] using cubic_tail_error rp

end
end NoFourCircle.TotientQuantitative
