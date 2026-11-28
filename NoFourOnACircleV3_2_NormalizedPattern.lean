import NoFourOnACircleV3_2_PatternRate
/-! # The normalized finite two-layer pattern formula -/
namespace NoFourCircle.PaperPattern
open JointPattern.Grid RootTestGeometry RowConditional RootTestVariance

theorem normalized_pattern (n cap : ℕ) (ds : List GridPoint) (nz : ∀d∈ds,d.x≠0∨d.y≠0)
    (sp : ∀e,dir e∈ds) (L : Law) (μ H S ε₁ ε₂ η δ : ℚ) (mp : 0≤μ) (hp : 2<H)
    (sp' : 0≤S) (ep : 0≤ε₁ ∧ ε₁≤1) (e2 : 0≤ε₂ ∧ ε₂≤1) (et : 0≤η) (dp : 0≤δ)
    (small : (n:ℚ)*μ≤1) (tiny : μ*H≤1) (lim : (n:ℚ)*S/((1+H)^4)≤1)
    (src : SourceLaw L (gridOK n ds) μ ε₁ cap) (valid : ∀o∈L.outcomes,gridOK n ds o=true)
    (I Q : List GridPoint) (nI : I.Nodup) (nQ : Q.Nodup) (okI : gridOK n ds I=true) (okQ : gridOK n ds Q=true)
    (apart : ∀q∈Q,q∉I) (cut : I.length+(Q.flatMap rootLines).length≤cap)
    (prior : 0 < inclusion L I) (good : List GridPoint→Bool) (v : List GridPoint→ℚ)
    (sampler : SamplerBounds L I Q n H ((1+H)^4) S ε₂ η δ prior good v) :
    let W:=(1+H)^4
    let α:=(n:ℚ)*μ
    let β:=(n:ℚ)*S/W
    let a:=ε₁+(4*Q.length:ℕ)*((3*(cap*(ds.toFinset.card+1+1):ℕ):ℚ)+1)*H*μ
    |(n:ℚ)^(I.length+Q.length)*mean L (fun o=>occurs I o*v o)-α^I.length*β^Q.length*kernels n H I Q|≤
      W^Q.length*(2*a+ε₂+2*(η+δ)) := by
  let W:=(1+H)^4
  have wp : 0<W := pow_pos (by linarith) _
  have capW : H^4≤W := pow_le_pow_left₀ (by linarith) (by linarith) _
  have p := src I nI (show I.length≤cap by omega)
  rw [okI,if_pos rfl] at p
  have old : inclusion L I≤2*μ^I.length :=
    p.2.trans (mul_le_mul_of_nonneg_right (by linarith [ep.2]) (pow_nonneg mp _))
  have j:=full_pattern n cap ds nz sp L μ H W S ε₁ ε₂ η δ mp hp capW sp' ep e2 et dp small tiny
    src valid I Q nI nQ okI okQ apart cut prior good v sampler
  let a:=ε₁+(4*Q.length:ℕ)*((3*(cap*(ds.toFinset.card+1+1):ℕ):ℚ)+1)*H*μ
  have h0 : 0≤H := by linarith
  have a0 : 0≤a := by dsimp [a];positivity [ep.1]
  exact normalize (Nat.cast_nonneg n) mp sp' wp a0 e2 (add_nonneg et dp) small lim old
    (kernel_budget n I Q hp).2 (error_budget n cap ds I Q μ H ε₁ hp mp ep.1) rfl j

/-- Any polynomial loss in H and the order, together with all the
second-layer weight factors, fits the exponential envelope in Lemma 3.1. -/
theorem paper_error_shape (n H : ℝ) (t q A : ℕ) (hn : 0≤n) (hp : 2<H) (qt : q≤t) :
    ((1+H)^4)^q * (n^(-(2/5):ℝ)*((H+2)*((t:ℝ)+2))^A) ≤
      n^(-(2/5):ℝ)*Real.exp (((4:ℝ)+A)*((t:ℝ)+1)*Real.log ((H+2)*((t:ℝ)+2))) := by
  let V:=(H+2)*((t:ℝ)+2)
  have t0 : 0≤(t:ℝ):=Nat.cast_nonneg _
  have Vbig : 1+H≤V := by dsimp [V];nlinarith [mul_nonneg (show 0≤H+2 by linarith) t0]
  have V1 : 1≤V := by linarith
  have Vp : 0<V := zero_lt_one.trans_le V1
  have summ : 4*q+A≤(4+A)*(t+1) := by nlinarith only [qt,Nat.zero_le (A*t)]
  have pow1 := pow_le_pow_left₀ (show 0≤1+H by linarith) Vbig (4*q)
  have ss : ((1+H)^4)^q*V^A ≤ V^((4+A)*(t+1)) := by
    rw [←pow_mul]
    exact (mul_le_mul_of_nonneg_right pow1 (pow_nonneg Vp.le _)).trans
      ((pow_add V _ _).symm.le.trans (pow_le_pow_right₀ V1 summ))
  have eq : V^((4+A)*(t+1))=Real.exp (((4:ℝ)+A)*((t:ℝ)+1)*Real.log V) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Real.exp_log Vp] using
      (Real.exp_nat_mul (Real.log V) ((4+A)*(t+1))).symm
  calc
    _ = n^(-(2/5):ℝ)*(((1+H)^4)^q*V^A) := by ring
    _ ≤ n^(-(2/5):ℝ)*V^((4+A)*(t+1)) := mul_le_mul_of_nonneg_left ss (Real.rpow_nonneg hn _)
    _ = _ := by rw [eq]
end NoFourCircle.PaperPattern
