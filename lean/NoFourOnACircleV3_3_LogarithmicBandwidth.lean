import NoFourOnACircleV3_1_Bandwidth

/-! # The literal logarithmic-bandwidth branch of Corollary 5.2 -/
namespace NoFourCircle.LogarithmicBandwidth
open Filter Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

private theorem factorial_log_lower (s : ℝ) (s1 : 1≤s) (ls : 4≤log s) :
    s*log s/2≤log ((⌈s⌉₊).factorial:ℝ) := by
  let k:=⌈s⌉₊
  have sp : 0<s:=by linarith
  have lo : s≤(k:ℝ):=Nat.le_ceil s
  have hi : (k:ℝ)≤s+1:=(Nat.ceil_lt_add_one sp.le).le
  have kp : k≠0:=by intro z;rw [z] at lo;norm_num at lo;linarith
  have stir:=Stirling.le_log_factorial_stirling kp
  have logk:=Real.log_le_log sp lo
  have lgp : 0≤log (2*Real.pi):=Real.log_nonneg (by linarith [Real.two_le_pi])
  have main:=mul_le_mul lo logk (by linarith : 0≤log s) (Nat.cast_nonneg k)
  have gain:=mul_le_mul_of_nonneg_left ls sp.le
  nlinarith only [stir,lgp,main,gain,hi,s1,logk,ls]

private theorem log_kernel (s : ℝ) (s4 : 4≤s) :
    log ((exp s+2)*((⌈s⌉₊:ℝ)+2))≤3*s := by
  have sp : 0<s:=by linarith
  have e:=Real.add_one_le_exp s
  have e2:=Real.add_one_le_exp (s/2)
  have expSquare : (exp (s/2))^2=exp s:=by rw [sq,←Real.exp_add];congr 1;ring
  have ex : s+3≤exp s:=by nlinarith only [e2,expSquare,sq_nonneg (exp (s/2)-(1+s/2)),s4]
  have h:=Real.log_le_log (by positivity : 0<exp s+2)
    (show exp s+2≤2*exp s by linarith only [e,s4])
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at h
  have k:=(Nat.ceil_lt_add_one sp.le).le
  have p:=Real.log_le_log (by positivity : 0<(⌈s⌉₊:ℝ)+2) (show (⌈s⌉₊:ℝ)+2≤exp s by linarith only [k,ex])
  rw [Real.log_exp] at p
  have l2:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith only [h,p,l2,s4]

def error (C C₀ C₁ : ℝ) (n : ℕ) : ℝ :=
  let H:=log (n:ℝ)
  let k:=⌈log H⌉₊
  (n:ℝ)^(-(2/5):ℝ)*exp (C*((k:ℝ)+1)*log ((H+2)*((k:ℝ)+2)))+
    C*H^C₀*C₁^k/(k.factorial:ℝ)

theorem eventual_log_budget (C C₀ C₁ A : ℝ) (hC : 1≤C) (_h₀ : 0≤C₀)
    (h₁ : 1≤C₁) (hA : 0<A) (fixed : ℕ) : ∀ᶠ n : ℕ in atTop,
    let L:=log (n:ℝ)
    let s:=log L
    let k:=⌈s⌉₊
    1≤k ∧ fixed+3*k≤⌊L/100000⌋₊ ∧ 2≤L ∧
    -2*L/5+C*((k:ℝ)+1)*log ((L+2)*((k:ℝ)+2))≤-(A+1)*s ∧
    log C+C₀*s+(k:ℝ)*log C₁-log (k.factorial:ℝ)≤-(A+1)*s := by
  let S (n : ℕ):=log (log (n:ℝ))
  have ns : Tendsto S atTop atTop:=Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let M:=30*C+5*(A+1)+100000*((fixed:ℝ)+6)
  have growth:=((Real.tendsto_exp_div_pow_atTop 2).comp ns).eventually_ge_atTop M
  have logs:=(Real.tendsto_log_atTop.comp ns).eventually_ge_atTop
    (max 4 (2*(log C+C₀+2*log C₁+A+1)))
  filter_upwards [ns.eventually_ge_atTop 4,growth,logs,eventually_ge_atTop 2] with n large big lg hn
  let L:=log (n:ℝ);let s:=log L;let k:=⌈s⌉₊
  have s4 : 4≤s:=large
  have sp : 0<s:=by linarith
  have lp : 0<L:=Real.log_pos (by exact_mod_cast hn : (1:ℝ)<n)
  have es : exp s=L:=Real.exp_log lp
  have b : M*s^2≤L := by
    change M≤exp s/s^2 at big
    have t:=(le_div_iff₀ (sq_pos_of_pos sp)).mp big
    simpa only [es] using t
  have lc : 4≤log s:=le_trans (le_max_left ..) lg
  have lm : 2*(log C+C₀+2*log C₁+A+1)≤log s:=le_trans (le_max_right ..) lg
  have lo : s≤(k:ℝ):=Nat.le_ceil s
  have hi : (k:ℝ)≤s+1:=(Nat.ceil_lt_add_one sp.le).le
  have c0 : 0≤C:=by linarith
  have lC : 0≤log C:=Real.log_nonneg hC
  have l₁ : 0≤log C₁:=Real.log_nonneg h₁
  have kp : 1≤k:=by exact_mod_cast (show (1:ℝ)≤(k:ℝ) by linarith)
  have sq : s≤s^2:=by nlinarith only [s4,sq_nonneg (s-1)]
  have cap : fixed+3*k≤⌊L/100000⌋₊ := by
    apply Nat.le_floor
    have t:=mul_le_mul_of_nonneg_left sq (show 0≤100000*((fixed:ℝ)+6) by positivity)
    have reserve:=mul_le_mul_of_nonneg_right
      (show 100000*((fixed:ℝ)+6)≤M by dsimp only [M];linarith) (sq_nonneg s)
    push_cast
    nlinarith only [b,reserve,t,hi,s4]
  have first : -2*L/5+C*((k:ℝ)+1)*log ((L+2)*((k:ℝ)+2))≤-(A+1)*s := by
    have kernel:=log_kernel s s4
    rw [es] at kernel
    change log ((L+2)*((k:ℝ)+2))≤3*s at kernel
    have p:=mul_le_mul_of_nonneg_left kernel (show 0≤C*((k:ℝ)+1) by positivity)
    have q:=mul_le_mul_of_nonneg_left (show (k:ℝ)+1≤2*s by linarith) (show 0≤3*C*s by positivity)
    have r:=mul_le_mul_of_nonneg_right (show 30*C+5*(A+1)≤M by dsimp only [M];linarith only [(Nat.cast_nonneg fixed : (0:ℝ)≤fixed)]) (sq_nonneg s)
    have loss:=mul_le_mul_of_nonneg_left sq (show 0≤A+1 by positivity)
    nlinarith only [p,q,r,b,loss,lp]
  have second : log C+C₀*s+(k:ℝ)*log C₁-log (k.factorial:ℝ)≤-(A+1)*s := by
    have fac:=factorial_log_lower s (by linarith) lc
    have a:=mul_le_mul_of_nonneg_left (show 1≤s by linarith) lC
    have z:=mul_le_mul_of_nonneg_right (show (k:ℝ)≤2*s by linarith) l₁
    have t:=mul_le_mul_of_nonneg_right lm sp.le
    change s*log s/2≤log (k.factorial:ℝ) at fac
    nlinarith only [fac,a,z,t]
  exact ⟨kp,cap,by linarith only [Real.add_one_le_exp s,s4,es],first,second⟩


/-- Every prescribed inverse logarithmic power bounds the literal error, while
retaining the exact ceiling cutoff and the required fixed-order inequality. -/
theorem paper_logarithmic_bound (C C₀ C₁ : ℝ) (hC : 1≤C) (h₀ : 0≤C₀) (h₁ : 1≤C₁)
    (A : ℝ) (hA : 0<A) (fixed : ℕ) : ∀ᶠ n : ℕ in atTop,
    let H:=log (n:ℝ)
    let k:=⌈log H⌉₊
    1≤k ∧ fixed+3*k≤⌊H/100000⌋₊ ∧ error C C₀ C₁ n≤H^(-A) := by
  filter_upwards [eventual_log_budget C C₀ C₁ A hC h₀ h₁ hA fixed,eventually_ge_atTop 2] with n Q hn
  let H:=log (n:ℝ);let s:=log H;let k:=⌈s⌉₊
  let X:=C*((k:ℝ)+1)*log ((H+2)*((k:ℝ)+2))
  change 1≤k ∧ fixed+3*k≤⌊H/100000⌋₊ ∧ 2≤H ∧
    -2*H/5+X≤-(A+1)*s ∧ log C+C₀*s+(k:ℝ)*log C₁-log (k.factorial:ℝ)≤-(A+1)*s at Q
  refine ⟨Q.1,Q.2.1,?_⟩
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have hp : 0<H:=by linarith only [Q.2.2.1]
  have factpos : (0:ℝ)<k.factorial:=by exact_mod_cast Nat.factorial_pos k
  have first : (n:ℝ)^(-(2/5):ℝ)*exp X≤exp (-(A+1)*s) := by
    rw [Real.rpow_def_of_pos np,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change H*(-(2/5))+X≤_
    linarith only [Q.2.2.2.1]
  have second : C*H^C₀*C₁^k/(k.factorial:ℝ)≤exp (-(A+1)*s) := by
    have eq : exp (log C+C₀*s+(k:ℝ)*log C₁-log (k.factorial:ℝ))=
        C*H^C₀*C₁^k/(k.factorial:ℝ) := by
      rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log (by linarith : 0<C),
        Real.exp_log factpos,←Real.log_pow,Real.exp_log (by positivity : 0<C₁^k)]
      rw [Real.rpow_def_of_pos hp]
      dsimp only [s]
      rw [mul_comm C₀ (log H)]
    rw [←eq]
    exact Real.exp_le_exp.mpr Q.2.2.2.2
  have last:=mul_le_mul_of_nonneg_right Q.2.2.1 (Real.exp_pos (-(A+1)*s)).le
  have eq : H*exp (-(A+1)*s)=H^(-A) := by
    rw [Real.rpow_def_of_pos hp,←Real.exp_log hp,←Real.exp_add]
    apply congrArg exp
    rw [Real.log_exp]
    change s+ -(A+1)*s=s*(-A)
    ring
  rw [eq] at last
  change (n:ℝ)^(-(2/5):ℝ)*exp X+C*H^C₀*C₁^k/(k.factorial:ℝ)≤_
  linarith only [first,second,last]

/-- Corollary 5.2's first branch, as a literal little-o statement. -/
theorem paper_logarithmic_littleO (C C₀ C₁ : ℝ) (hC : 1≤C) (h₀ : 0≤C₀) (h₁ : 1≤C₁)
    (A : ℝ) (hA : 0<A) :
    Asymptotics.IsLittleO atTop (error C C₀ C₁) (fun n : ℕ=>(log (n:ℝ))^(-A)) := by
  have positive : ∀ᶠ n : ℕ in atTop,0<log (n:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact Real.log_pos (by exact_mod_cast (show 1<n by omega))
  apply (Asymptotics.isLittleO_iff_tendsto' (positive.mono (fun n hp z=>
    False.elim ((Real.rpow_pos_of_pos hp (-A)).ne' z)))).mpr
  have decay : Tendsto (fun n : ℕ=>(log (n:ℝ))^(-(1:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
  · filter_upwards [positive] with n hp
    apply div_nonneg _ (Real.rpow_nonneg hp.le _)
    unfold error
    positivity
  · filter_upwards [positive,paper_logarithmic_bound C C₀ C₁ hC h₀ h₁ (A+1) (by linarith) 0] with n hp estimate
    have bound:=div_le_div_of_nonneg_right estimate.2.2 (Real.rpow_nonneg hp.le (-A))
    rw [←Real.rpow_sub hp,show -(A+1)- -A=-(1:ℝ) by ring] at bound
    exact bound


private theorem error_majorant (C C₀ C₁ : ℝ) (cp : 0≤C) (c1p : 0≤C₁)
    (n : ℕ) (large : 1≤log (n:ℝ)) :
    error C C₀ C₁ n≤error (max 1 C) C₀ (max 1 C₁) n := by
  let H:=log (n:ℝ);let k:=⌈log H⌉₊
  have hp : 0<H:=by dsimp only [H];linarith only [large]
  have lk : 0≤log ((H+2)*((k:ℝ)+2)) := by
    apply Real.log_nonneg
    have kp : (0:ℝ)≤k:=Nat.cast_nonneg k
    nlinarith only [large,kp]
  change (n:ℝ)^(-(2/5):ℝ)*exp (C*((k:ℝ)+1)*log ((H+2)*((k:ℝ)+2)))+
    C*H^C₀*C₁^k/(k.factorial:ℝ)≤_
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity)) lk
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hp.le _))
      (pow_le_pow_left₀ c1p (le_max_right 1 C₁) k) (pow_nonneg c1p k)
      (mul_nonneg (cp.trans (le_max_right 1 C)) (Real.rpow_nonneg hp.le _))

theorem paper_logarithmic_bound_positive (C C₀ C₁ : ℝ) (hC : 0<C) (h₀ : 0≤C₀) (h₁ : 0<C₁)
    (A : ℝ) (hA : 0<A) (fixed : ℕ) : ∀ᶠ n : ℕ in atTop,
    let H:=log (n:ℝ)
    let k:=⌈log H⌉₊
    1≤k ∧ fixed+3*k≤⌊H/100000⌋₊ ∧ error C C₀ C₁ n≤H^(-A) := by
  have grow:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [grow,paper_logarithmic_bound (max 1 C) C₀ (max 1 C₁)
    (le_max_left ..) h₀ (le_max_left ..) A hA fixed] with n hp estimate
  exact ⟨estimate.1,estimate.2.1,(error_majorant C C₀ C₁ hC.le h₁.le n hp).trans estimate.2.2⟩

/-- The first choice in Corollary 5.2, for arbitrary positive constants in the
paper's displayed error (5.1), without a lower-bound convention on C or C₁. -/
theorem corollary_momentparameters (C C₀ C₁ : ℝ) (hC : 0<C) (h₀ : 0<C₀) (h₁ : 0<C₁)
    (A : ℝ) (hA : 0<A) :
    Asymptotics.IsLittleO atTop (error C C₀ C₁) (fun n : ℕ=>(log (n:ℝ))^(-A)) := by
  have positive : ∀ᶠ n : ℕ in atTop,0<log (n:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact Real.log_pos (by exact_mod_cast (show 1<n by omega))
  apply (Asymptotics.isLittleO_iff_tendsto' (positive.mono (fun n hp z=>
    False.elim ((Real.rpow_pos_of_pos hp (-A)).ne' z)))).mpr
  have decay : Tendsto (fun n : ℕ=>(log (n:ℝ))^(-(1:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds decay
  · filter_upwards [positive] with n hp
    apply div_nonneg _ (Real.rpow_nonneg hp.le _)
    unfold error
    positivity
  · filter_upwards [positive,paper_logarithmic_bound_positive C C₀ C₁ hC h₀.le h₁
      (A+1) (by linarith) 0] with n hp estimate
    have bound:=div_le_div_of_nonneg_right estimate.2.2 (Real.rpow_nonneg hp.le (-A))
    rw [←Real.rpow_sub hp,show -(A+1)- -A=-(1:ℝ) by ring] at bound
    exact bound

end
end NoFourCircle.LogarithmicBandwidth
