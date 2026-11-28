import NoFourOnACircleV3_2_PaperBandwidthWindow

/-! Scalar implementation of an arbitrary prescribed real bandwidth. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter Real PaperScale SecondGraph BandwidthImplementation
noncomputable section
set_option maxHeartbeats 800000

/-- This auxiliary label changes with n; the prescribed bandwidth remains X. -/
def encode (n : ℕ) (X : ℝ) : ℝ := log X / √(log (n:ℝ)*log (log (n:ℝ)))

theorem encode_width {n : ℕ} {X : ℝ} (ln : 1<log (n:ℝ)) (xp : 0<X) :
    realWidth (encode n X) n=X := by
  have den : √(log (n:ℝ)*log (log (n:ℝ)))≠0:=ne_of_gt (Real.sqrt_pos.2 (mul_pos (by linarith) (Real.log_pos ln)))
  unfold realWidth encode
  rw [div_mul_cancel₀ _ den,Real.exp_log xp]

theorem encode_positive {n : ℕ} {X : ℝ} (ln : 1<log (n:ℝ)) (xp : 1<X) :
    0<encode n X := div_pos (Real.log_pos xp) (Real.sqrt_pos.2 (mul_pos (by linarith) (Real.log_pos ln)))

private theorem floor_cast (N : ℕ) (q : ℚ) :
    CyclicProjection.halfBand N q=⌊(N:ℝ)/(q:ℝ)⌋₊ := by
  unfold CyclicProjection.halfBand
  have cast : (((N:ℚ)/q:ℚ):ℝ)=(N:ℝ)/(q:ℝ):=by push_cast;rfl
  rw [←cast]
  change ((N:ℚ)/q).floor.toNat=(⌊(((N:ℚ)/q:ℚ):ℝ)⌋:ℤ).toNat
  rw [Rat.floor_cast]
  rfl

/-- The endpoint X=R is realized exactly; approximating from below would
otherwise lose the paper's lower bandwidth bound. -/
theorem rational_above_rank (n : ℕ) (X : ℝ) (large : 3≤R n) (lower : (R n:ℝ)≤X) :
    ∃q : ℚ,2<q ∧ (R n:ℝ)≤q ∧ (q:ℝ)≤X ∧
      ∀N≤n,CyclicProjection.halfBand N q=⌊(N:ℝ)/X⌋₊ := by
  rcases eq_or_lt_of_le lower with eq|lt
  · refine ⟨(R n:ℚ),by exact_mod_cast (show 2<R n by omega),by simp,by simpa using lower,?_⟩
    intro N _
    simpa only [Rat.cast_natCast,eq] using floor_cast N (R n:ℚ)
  · have r : (3:ℝ)≤R n:=by exact_mod_cast large
    obtain ⟨q,qp,qu,near,floors⟩:=rational_bandwidth n (H:=X) (tol:=X-(R n:ℝ)) (by linarith) (sub_pos.mpr lt)
    exact ⟨q,qp,by linarith only [near],qu,floors⟩

structure Parameters (n : ℕ) (X : ℝ) where
  c : ℝ
  positive_c : 0<c
  real_width : realWidth c n=X
  H : ℚ
  σ : ℚ
  width : 2<H
  lower : (R n:ℝ)≤H
  upper : (H:ℝ)≤X
  floors : ∀N≤n,CyclicProjection.halfBand N H=⌊(N:ℝ)/X⌋₊
  slack_lower : (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ)
  slack_upper : (σ:ℝ)≤2*(n:ℝ)^(-(1/20):ℝ)
  slack_one : σ≤1
  minDegree : (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ)
  maxDegree : (D₂ n H σ:ℝ)≤2*n

/-- Uniform scalar choices in the full finite subpolynomial window. -/
theorem parameters : ∀ᶠ n : ℕ in atTop,∀X : ℝ,(R n:ℝ)≤X→X≤(n:ℝ)^(1/1000:ℝ)→
    Nonempty (Parameters n X) := by
  have grow {a : ℝ} (ha : 0<a) (x : ℝ) : ∀ᶠ n : ℕ in atTop,x≤(n:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop x
  have logs:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 10000000
  filter_upwards [eventually_ge_atTop (1:ℕ),logs,
    grow (a:=1/20) (by norm_num) 4,grow (a:=2/125) (by norm_num) 16] with n hn logbig four sixteen
  intro X lower upper
  change 10000000≤log (n:ℝ) at logbig
  have r100 : (100:ℝ)≤R n := by
    have r : 100≤R n:=by apply Nat.le_floor;change (100:ℝ)≤log (n:ℝ)/100000;linarith only [logbig]
    exact_mod_cast r
  have logn : 1<log (n:ℝ):=by linarith only [logbig]
  let N:ℝ:=n
  have np : 0<N := by dsimp [N];exact_mod_cast (show 0<n by omega)
  obtain ⟨H,hh,rh,hu,bands⟩:=rational_above_rank n X (by exact_mod_cast (show (3:ℝ)≤R n by linarith only [r100])) lower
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
  have p : (H:ℝ)≤N^(1/1000:ℝ) := hu.trans upper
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
  refine ⟨⟨encode n X,encode_positive logn (by linarith only [r100,lower]),encode_width logn (by linarith only [r100,lower]),H,σ,hh,rh,hu,bands,sl,by linarith only [su],by exact_mod_cast s1,?_,?_⟩⟩
  · simpa only [D₂,W,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_pow] using low
  · simpa only [D₂,W,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_pow] using high

end
end NoFourCircle.PrescribedBandwidth
