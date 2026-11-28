import NoFourOnACircleV3_2_RationalBandwidth
import NoFourOnACircleV3_2_SecondLaw
open Filter Real
namespace NoFourCircle.BandwidthImplementation
open PaperScale SecondGraph

noncomputable def realWidth (c : ℝ) (n : ℕ) := Real.exp (c*√(Real.log n * Real.log (Real.log n)))

theorem width_range {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    (R n:ℝ)+2 ≤ realWidth c n ∧ realWidth c n≤(n:ℝ)^(1/1000:ℝ) := by
  let seq := fun n : ℕ=>Real.log (Real.log (n:ℝ))
  have un : Tendsto seq atTop atTop := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let A := max (2/c) (1000*c)
  have ap : 0<A := lt_of_lt_of_le (by positivity : 0<2/c) (le_max_left ..)
  have lim:=((Real.tendsto_exp_div_pow_atTop 1).comp un).eventually_ge_atTop (A^2)
  filter_upwards [lim,un.eventually_ge_atTop 4,eventually_ge_atTop (2:ℕ)] with n cap four large
  let L:=Real.log (n:ℝ)
  let s:=Real.log L
  let u:=√(L*s)
  have np : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have lp : 0<L := Real.log_pos np
  have es : Real.exp s=L := Real.exp_log lp
  change 4≤s at four
  have sp : 0<s := by linarith
  change A^2≤Real.exp s/s^1 at cap
  rw [es,pow_one,le_div_iff₀ sp] at cap
  have a2 : (2/c)^2*s≤L := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_left ..) 2) sp.le).trans cap
  have b2 : (1000*c)^2*s≤L := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_max_right ..) 2) sp.le).trans cap
  have ur : u^2=L*s := Real.sq_sqrt (mul_nonneg lp.le sp.le)
  have up : 0≤u := Real.sqrt_nonneg _
  have cu : s≤c*u := by
    have k:=mul_le_mul_of_nonneg_right a2 (mul_nonneg (sq_nonneg c) sp.le)
    field_simp [ne_of_gt cp] at k
    nlinarith only [k,ur,mul_nonneg cp.le up,sq_nonneg s,sp,cp]
  have ux : c*u≤L/1000 := by
    have k:=mul_le_mul_of_nonneg_right b2 lp.le
    have sc : (1000*c*u)^2≤L^2 := by nlinarith only [k,congrArg (fun z : ℝ=>1000000*c^2*z) ur]
    have pos := mul_nonneg (show 0≤1000*c by positivity) up
    have t:=(sq_le_sq₀ pos lp.le).mp sc
    linarith
  have wl : L≤realWidth c n := es.symm.le.trans (Real.exp_le_exp.mpr cu)
  have rr : (R n:ℝ)≤L/100000 := Nat.floor_le (by positivity)
  have l4 : 4≤L := by have h:=Real.add_one_le_exp s;rw [es] at h;linarith
  refine ⟨by linarith only [rr,wl,l4],?_⟩
  unfold realWidth
  rw [Real.rpow_def_of_pos (zero_lt_one.trans np)]
  exact Real.exp_le_exp.mpr (by change c*u≤L*(1/1000);linarith only [ux])

/-- These rational choices realize the manuscript's exact bandwidth indices,
and put the degree and slack parameters in the true second sampler's window. -/
theorem choices {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∃ H σ : ℚ, 2<H ∧ (R n:ℝ)≤(H:ℝ) ∧ (H:ℝ)≤realWidth c n ∧
      (∀k≤n,CyclicProjection.halfBand k H=⌊(k:ℝ)/realWidth c n⌋₊) ∧
      (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ) ∧ (σ:ℝ)≤2*(n:ℝ)^(-(1/20):ℝ) ∧ σ≤1 ∧
      (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ) ∧ (D₂ n H σ:ℝ)≤2*n := by
  have grow {a : ℝ} (ha : 0<a) (x : ℝ) : ∀ᶠ n : ℕ in atTop,x≤(n:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop x
  filter_upwards [width_range cp,eventually_window,eventually_ge_atTop (1:ℕ),
    grow (a:=1/20) (by norm_num) 4,grow (a:=2/125) (by norm_num) 16] with n width w hn four sixteen
  let N:ℝ:=n
  have np : 0<N := by dsimp [N];exact_mod_cast (show 0<n by omega)
  have r1 : (1:ℝ)≤R n := by exact_mod_cast w.positiveR
  have hp : 2<realWidth c n := by linarith only [r1,width.1]
  obtain ⟨H,hh,hu,near,bands⟩:=rational_bandwidth n (H:=realWidth c n) (tol:=1) hp (by norm_num)
  let b:=N^(-(1/20):ℝ)
  have bp : 0<b := Real.rpow_pos_of_pos np _
  obtain ⟨σ,sp,sl,su⟩:=rational_slack bp bp
  have bsmall : b≤1/4 := by
    dsimp [b];rw [Real.rpow_neg np.le]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<4) four
  have s1 : (σ:ℝ)≤1 := by linarith
  have h2 : 2<(H:ℝ) := by exact_mod_cast hh
  have h0 : (0:ℝ)≤H := by linarith
  have wpos : 0<(1+(H:ℝ))^4 := by positivity
  have p : (H:ℝ)≤N^(1/1000:ℝ) := hu.trans width.2
  have q : (1+(H:ℝ))^4≤16*(N^(1/1000:ℝ))^4 := by
    have a:=pow_le_pow_left₀ (by linarith : 0≤1+(H:ℝ)) (show 1+(H:ℝ)≤2*N^(1/1000:ℝ) by linarith) 4
    norm_num [mul_pow] at a ⊢; exact a
  have wlim : (1+(H:ℝ))^4≤N^(1/50:ℝ) := by
    have k:=mul_le_mul_of_nonneg_right sixteen (pow_nonneg (Real.rpow_nonneg np.le (1/1000:ℝ)) 4)
    refine q.trans (k.trans_eq ?_)
    change N^(2/125:ℝ)*(N^(1/1000:ℝ))^4=_
    rw [←Real.rpow_mul_natCast np.le,←Real.rpow_add np]
    norm_num
  have sig : (0:ℝ)<σ := by exact_mod_cast sp
  have low : N^(98/100:ℝ)≤(1+2*(σ:ℝ))*N/(1+(H:ℝ))^4 := by
    apply (le_div_iff₀ wpos).mpr
    have m:=mul_le_mul_of_nonneg_left wlim (Real.rpow_nonneg np.le (98/100:ℝ))
    rw [←Real.rpow_add np,show (98/100:ℝ)+1/50=1 by norm_num,Real.rpow_one] at m
    linarith only [m,mul_pos sig np]
  have high : (1+2*(σ:ℝ))*N/(1+(H:ℝ))^4≤2*N := by
    apply (div_le_iff₀ wpos).mpr
    have y:=one_le_pow₀ (by linarith : 1≤1+(H:ℝ)) (n:=4)
    have sy : (σ:ℝ)≤1/2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right sy np.le,mul_le_mul_of_nonneg_left y (show 0≤2*N by positivity)]
  refine ⟨H,σ,hh,by linarith only [near,width.1],hu,bands,sl,by linarith only [su],by exact_mod_cast s1,?_,?_⟩
  · simpa only [D₂,W,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_pow] using low
  · simpa only [D₂,W,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_pow] using high

end NoFourCircle.BandwidthImplementation
