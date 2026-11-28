import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace NoFourCircle.ExponentialBandwidth
open Filter Real
open scoped Topology

/-- Work in the coordinates L = exp s, a = sqrt(L/s), u = a s. -/
private theorem scale_facts (s : ℝ) (sp : 0<s) :
    let a := √(exp s/s)
    let u := √(exp s*s)
    a*s=u ∧ a*u=exp s ∧ 0<a ∧ 0<u := by
  dsimp only
  have q := Real.sq_sqrt (show 0≤ exp s/s by positivity)
  have r := Real.sq_sqrt (show 0≤ exp s*s by positivity)
  have aP : 0<√(exp s/s) := by positivity
  have uP : 0<√(exp s*s) := by positivity
  have eq : (√(exp s/s))^2*s=exp s := by rw [q];field_simp
  have e : √(exp s/s)*s=√(exp s*s) := by
    have t := congrArg (fun x : ℝ => x*s) eq
    nlinarith [mul_pos aP sp,sq_nonneg (√(exp s/s)*s-√(exp s*s))]
  exact ⟨e,by rw [←e];nlinarith [eq],aP,uP⟩

private theorem log_floor (s : ℝ) (hs : 16≤s) (a : ℝ) (ha : a=√(exp s/s))
    (a2 : 2≤a) :
    s/8≤log (⌊a⌋₊ : ℝ) ∧ a/2≤(⌊a⌋₊ : ℝ) ∧ (⌊a⌋₊ : ℝ)≤a := by
  have sp : 0<s := by linarith
  have fu := Nat.floor_le (show 0≤a by linarith)
  have fl := Nat.lt_floor_add_one a
  have half : a/2≤(⌊a⌋₊ : ℝ) := by linarith
  have h := Real.log_le_log (by linarith : 0<a/2) half
  have ltwo := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  have ls := Real.log_le_sub_one_of_pos (by linarith : 0<s/2)
  rw [Real.log_div sp.ne' (by norm_num)] at ls
  rw [Real.log_div (by linarith : a≠0) (by norm_num)] at h
  rw [ha,Real.log_sqrt (by positivity),Real.log_div (Real.exp_ne_zero _) sp.ne',Real.log_exp] at h
  rw [←ha] at h
  exact ⟨by linarith only [h,ls,ltwo,hs],half,fu⟩

private theorem factorial_bound (s a u : ℝ) (hs : 16≤s) (ha : a=√(exp s/s))
    (a2 : 2≤a) (hu : a*s=u) : u/32 ≤ log (Nat.factorial ⌊a⌋₊ : ℝ) := by
  obtain ⟨lk,lk',_⟩ := log_floor s hs a ha a2
  have k1 : 1≤(⌊a⌋₊ : ℝ) := by linarith
  have kp : ⌊a⌋₊ ≠ 0 := by intro h;rw [h] at k1;norm_num at k1
  have stir := Stirling.le_log_factorial_stirling kp
  have logp : 0≤log (2*Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have main := mul_le_mul_of_nonneg_left lk (show 0≤(⌊a⌋₊ : ℝ) by positivity)
  have M := mul_le_mul_of_nonneg_right lk' (show 0≤s/16 by linarith)
  have D := mul_nonneg (show 0≤(⌊a⌋₊ : ℝ) by positivity) (show 0≤s/16-1 by linarith)
  nlinarith only [lk,hs,hu,stir,logp,main,M,D]

private theorem log_kernel (s a u c : ℝ) (hs : 16≤s) (a2 : 2≤a) (hu : a*s=u)
    (hL : a*u=exp s) (bound : 1≤c*a) :
    log ((exp (c*u)+2)*((⌊a⌋₊ : ℝ)+2)) ≤ 3*c*u := by
  have ap : 0<a := by linarith
  have cp : 0<c := pos_of_mul_pos_left (by linarith : 0<c*a) ap.le
  have f := Nat.floor_le ap.le
  have sI : s≤c*u := by nlinarith [mul_le_mul_of_nonneg_right bound (show 0≤s by linarith)]
  have hK : (⌊a⌋₊ : ℝ)+2≤exp s := by
    have big : 2≤u := by nlinarith [mul_le_mul_of_nonneg_right a2 (show 0≤s by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left big ap.le]
  have K := Real.log_le_log (by positivity) hK
  rw [Real.log_exp] at K
  have log2 := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
  have eh : 2≤exp (c*u) := by linarith [Real.add_one_le_exp (c*u)]
  have H := Real.log_le_log (by positivity : 0<exp (c*u)+2)
    (show exp (c*u)+2≤2*exp (c*u) by linarith)
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at H
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith

/-- The normalized logarithms of the two error terms in Lemma 5.1, using
paper's exact floor, are both eventually at most -21 log H. -/
theorem eventual_log_budget (C C₀ C₁ c : ℝ) (cp : 0<c) (Cpos : 1≤C) (C₁pos : 1≤C₁)
    (hfirst : 60*C*c≤1) (hsecond : 128*(C₀+21)*c≤1) (fixed : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let L := log (n : ℝ)
      let s := log L
      let k := ⌊√(L/s)⌋₊
      let u := √(L*s)
      let H := exp (c*u)
      1≤k ∧ fixed+3*k ≤ ⌊L/100000⌋₊ ∧ 2≤H ∧
      -2*L/5+C*((k : ℝ)+1)*log ((H+2)*((k : ℝ)+2)) ≤ -21*c*u ∧
      log C+C₀*c*u+(k : ℝ)*log C₁-log (k.factorial : ℝ) ≤ -21*c*u := by
  let S (n : ℕ) := log (log (n : ℝ))
  have ns : Tendsto S atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let A := 300010+(fixed : ℝ)+1/c+210*c
  have apos : 0<A := by dsimp [A];positivity
  have cs : 0<C := by linarith
  have c1p : 0<C₁ := by linarith
  have npos : ∀ᶠ n : ℕ in atTop, 1<n := eventually_ge_atTop 2
  have ls := ns.eventually_ge_atTop (max 16 (128*(log C+log C₁+1)))
  have ss := ((Real.tendsto_exp_div_pow_atTop 1).comp ns).eventually_ge_atTop (A^2)
  filter_upwards [npos,ls,ss] with n hn hS hA
  let L := log (n : ℝ)
  let s := log L
  have lp : 0<L := Real.log_pos (by exact_mod_cast hn)
  have es : exp s=L := Real.exp_log lp
  change max 16 (128*(log C+log C₁+1)) ≤ s at hS
  change A^2≤exp s/s^1 at hA
  rw [pow_one] at hA
  have s16 : 16≤s := le_trans (le_max_left ..) hS
  have slog : 128*(log C+log C₁+1)≤s := le_trans (le_max_right ..) hS
  have sp : 0<s := by linarith
  let a := √(exp s/s)
  let u := √(exp s*s)
  have sa := scale_facts s sp
  change a*s=u ∧ a*u=exp s ∧ 0<a ∧ 0<u at sa
  obtain ⟨au,al,ap,up⟩ := sa
  have aA : A≤a := by
    apply (Real.le_sqrt (by linarith : 0≤A) (by positivity)).mpr hA
  have inv : 1/c*c=1 := by field_simp
  have invp : 0<1/c := by positivity
  have fn : 0≤(fixed : ℝ) := by positivity
  have a2 : 2≤a := by dsimp [A] at aA;linarith
  have af : (fixed : ℝ)≤a := by dsimp [A] at aA;linarith
  have aC : 210*c≤a := by dsimp [A] at aA;linarith
  have large : 300010≤a := by dsimp [A] at aA;linarith
  have cb : 1≤c*a := by
    have m := mul_le_mul_of_nonneg_right (show 1/c≤a by dsimp [A] at aA;linarith) cp.le
    linarith
  obtain ⟨_,half,fl⟩ := log_floor s s16 a rfl a2
  have fac := factorial_bound s a u s16 rfl a2 au
  have K := log_kernel s a u c s16 a2 au al cb
  let k := ⌊a⌋₊
  have kp : 1≤k := by exact_mod_cast (show (1:ℝ)≤(k : ℝ) by dsimp [k];linarith)
  have HH := Real.add_one_le_exp (c*u)
  have S' := mul_le_mul_of_nonneg_right cb sp.le
  have ker := mul_le_mul_of_nonneg_left K (show 0≤C*((k : ℝ)+1) by positivity)
  have kmax : (k : ℝ)+1≤2*a := by dsimp [k];linarith
  have m₁ := mul_le_mul_of_nonneg_right kmax (show 0≤C*(3*c*u) by positivity)
  have m₂ := mul_le_mul_of_nonneg_right hfirst (show 0≤a*u by positivity)
  have m₃ := mul_le_mul_of_nonneg_right aC up.le
  have scl : (k : ℝ)*log C₁ ≤ u/128 := by
    have Lg := Real.log_nonneg C₁pos
    have GC := Real.log_nonneg Cpos
    have m := mul_le_mul_of_nonneg_right fl Lg
    have q := mul_le_mul_of_nonneg_left (show 128*log C₁≤s by linarith) ap.le
    dsimp only [k];linarith only [m,q,au]
  have lC : log C≤u/128 := by
    have big := mul_le_mul_of_nonneg_right a2 sp.le
    have qq := Real.log_nonneg C₁pos;linarith only [qq,slog,big,au,sp]
  have m₄ := mul_le_mul_of_nonneg_right hsecond up.le
  have cap : fixed+3*k≤⌊L/100000⌋₊ := by
    apply Nat.le_floor
    push_cast
    have maj := mul_le_mul_of_nonneg_right large sp.le
    have um : 400000≤u := by linarith only [au,maj,s16]
    have TT := mul_le_mul_of_nonneg_left um ap.le
    dsimp only [k];rw [←es];linarith only [fl,TT,af,al]
  have ka : ⌊√(L/s)⌋₊=k := by dsimp only [k,a];rw [es]
  have ua : √(L*s)=u := by dsimp only [u];rw [es]
  change 1≤⌊√(L/s)⌋₊ ∧ fixed+3*⌊√(L/s)⌋₊≤⌊L/100000⌋₊ ∧ 2≤exp (c*√(L*s)) ∧
    -2*L/5+C*((⌊√(L/s)⌋₊ : ℝ)+1)*log ((exp (c*√(L*s))+2)*((⌊√(L/s)⌋₊ : ℝ)+2))
      ≤ -21*c*√(L*s) ∧ log C+C₀*c*√(L*s)+(⌊√(L/s)⌋₊ : ℝ)*log C₁-
        log ((⌊√(L/s)⌋₊).factorial : ℝ)≤-21*c*√(L*s)
  rw [ka,ua]
  refine ⟨kp,cap,?_,?_,?_⟩
  · have sI : s≤c*u := by rw [←au];linarith only [S']
    linarith only [HH,sI,s16]
  · rw [←es]
    change C*((k : ℝ)+1)*log ((exp (c*u)+2)*((k : ℝ)+2))≤C*((k : ℝ)+1)*(3*c*u) at ker
    linarith only [ker,m₁,m₂,m₃,al,Real.exp_pos s]
  · linarith only [scl,lC,fac,m₄,up]

/-- Corollary 5.2's numerical estimate. For arbitrary majorants of the
three constants and every fixed record size, the literal error in (5.1)
is at most H⁻²⁰ for the stated square-root cutoff and exponential bandwidth. -/
theorem paper_bandwidth (C C₀ C₁ : ℝ) (hC : 1≤C) (h₀ : 0≤C₀) (h₁ : 1≤C₁) :
    ∃ c : ℝ, 0<c ∧ ∀ fixed : ℕ, ∀ᶠ n : ℕ in atTop,
      let L := log (n : ℝ)
      let s := log L
      let k := ⌊√(L/s)⌋₊
      let H := exp (c*√(L*s))
      1≤k ∧ fixed+3*k≤⌊L/100000⌋₊ ∧
      (n : ℝ)^(-(2/5):ℝ)*exp (C*((k : ℝ)+1)*log ((H+2)*((k : ℝ)+2))) +
        C*H^C₀*C₁^k/(k.factorial : ℝ) ≤ H^(-20 : ℝ) := by
  let d := 128*(C+C₀+22)
  have dp : 0<d := by dsimp [d];linarith
  let c := 1/d
  have cp : 0<c := by dsimp [c];positivity
  have b₁ : 60*C*c≤1 := by
    dsimp [c];rw [mul_one_div,div_le_one dp];dsimp [d];linarith
  have b₂ : 128*(C₀+21)*c≤1 := by
    dsimp [c];rw [mul_one_div,div_le_one dp];dsimp [d];linarith
  refine ⟨c,cp,?_⟩
  intro fixed
  filter_upwards [eventual_log_budget C C₀ C₁ c cp hC h₁ b₁ b₂ fixed,
    eventually_ge_atTop 1] with n Q hn
  let L := log (n : ℝ)
  let s := log L
  let k := ⌊√(L/s)⌋₊
  let u := √(L*s)
  let H := exp (c*u)
  let X := C*((k : ℝ)+1)*log ((H+2)*((k : ℝ)+2))
  change 1≤k ∧ fixed+3*k≤⌊L/100000⌋₊ ∧ 2≤H ∧ -2*L/5+X≤-21*c*u ∧
    log C+C₀*c*u+(k : ℝ)*log C₁-log (k.factorial : ℝ)≤-21*c*u at Q
  refine ⟨Q.1,Q.2.1,?_⟩
  change (n : ℝ)^(-(2/5):ℝ)*exp X+C*H^C₀*C₁^k/(k.factorial : ℝ)≤H^(-20 : ℝ)
  have Npos : 0<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have Hp : 0<H := Real.exp_pos _
  have castpos : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos _
  have F : (n : ℝ)^(-(2/5):ℝ)*exp X ≤ exp (-21*c*u) := by
    rw [Real.rpow_def_of_pos Npos,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    change L*(-(2/5))+X≤_
    linarith only [Q.2.2.2.1]
  have sec : C*H^C₀*C₁^k/(k.factorial : ℝ) ≤ exp (-21*c*u) := by
    have eq : exp (log C+C₀*c*u+(k : ℝ)*log C₁-log (k.factorial : ℝ))=
        C*H^C₀*C₁^k/(k.factorial : ℝ) := by
      rw [Real.exp_sub, Real.exp_add,Real.exp_add,Real.exp_log (by linarith : 0<C),
        Real.exp_log castpos,←Real.log_pow,Real.exp_log (by positivity : 0<C₁^k)]
      rw [Real.rpow_def_of_pos Hp]
      dsimp [H];rw [Real.log_exp]
      rw [show C₀*c*u=c*u*C₀ by ring]
    rw [←eq];exact Real.exp_le_exp.mpr Q.2.2.2.2
  have endcap := mul_le_mul_of_nonneg_right Q.2.2.1 (Real.exp_pos (-21*c*u)).le
  have eq : H*exp (-21*c*u)=H^(-20 : ℝ) := by
    rw [Real.rpow_def_of_pos Hp]
    dsimp [H];rw [←Real.exp_add,Real.log_exp];congr 1;ring
  rw [eq] at endcap
  linarith only [F,sec,endcap]

end NoFourCircle.ExponentialBandwidth
