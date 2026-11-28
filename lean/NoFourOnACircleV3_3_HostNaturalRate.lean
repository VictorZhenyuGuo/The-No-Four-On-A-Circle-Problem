import NoFourOnACircleV3_2_NaturalRate

/-! # Uniform arbitrary-host estimates in the integer-log statement -/
namespace NoFourCircle.HostTheorem
open Filter PaperScale SquareDeletion
noncomputable section

/-- The two logarithmic scales are comparable with constants independent of the host. -/
theorem log_rank_bound : ∀ᶠ n : ℕ in atTop,
    (logScale n:ℝ)≤(200000/Real.log 2)*(R n:ℝ) := by
  filter_upwards [rank_twenty,eventually_ge_atTop 2] with n hr hn
  have r1 : (1:ℝ)≤R n:=by exact_mod_cast (show 1≤R n by omega)
  have floor : Real.log n/100000<(R n:ℝ)+1:=Nat.lt_floor_add_one _
  have le : Real.log n≤200000*(R n:ℝ):=by linarith only [floor,r1]
  have lp : 0<Real.log 2:=Real.log_pos (by norm_num)
  have scale:=(div_le_div_of_nonneg_right le lp.le)
  exact (Real.log2_le_logb n).trans (by simpa only [Real.logb,div_mul_eq_mul_div] using scale)

/-- A uniform rational-cutoff estimate implies the original natural-valued
`DenseHostInput`, with no hypothesis about the host's positive density. -/
theorem dense_input_of_rank_rate {K : ℝ} (kp : 0≤K)
    (rate : ∀ᶠ n : ℕ in atTop,∀B : List GridPoint,B.Sublist (squarePoints n)→
      (denseNumerator n B.length:ℝ)/(2*n)-K*n/(R n:ℝ)≤(hostMaximum B:ℝ)) : DenseHostInput := by
  let L : ℝ:=200000/Real.log 2
  let C : ℕ:=⌈2*K*L⌉₊
  have cl : 2*K*L≤(C:ℝ):=Nat.le_ceil _
  have all : ∀ᶠ n : ℕ in atTop,∀B : List GridPoint,B.Sublist (squarePoints n)→
      denseNumerator n B.length*logScale n≤2*n*hostMaximum B*logScale n+C*(n*n) := by
    filter_upwards [rate,log_rank_bound,rank_twenty,eventually_ge_atTop 1] with n h logbound rank hn
    intro B sub
    have np : (0:ℝ)<n:=by exact_mod_cast hn
    have rp : (0:ℝ)<R n:=by exact_mod_cast (show 0<R n by omega)
    have rne:=rp.ne'
    have raw : (denseNumerator n B.length:ℝ)≤((hostMaximum B:ℝ)+K*n/(R n:ℝ))*(2*n):=
      (div_le_iff₀ (by positivity)).mp (by linarith only [h B sub])
    have scaled:=mul_le_mul_of_nonneg_right raw (Nat.cast_nonneg (logScale n):0≤(logScale n:ℝ))
    have cost : K*n/(R n:ℝ)*(2*n)*(logScale n:ℝ)≤(C:ℝ)*(n:ℝ)^2:=by
      calc
        _ ≤ K*n/(R n:ℝ)*(2*n)*(L*(R n:ℝ)):=mul_le_mul_of_nonneg_left logbound (by positivity)
        _ = (2*K*L)*(n:ℝ)^2:=by field_simp
        _ ≤ _:=mul_le_mul_of_nonneg_right cl (sq_nonneg _)
    have result : (denseNumerator n B.length:ℝ)*(logScale n:ℝ)≤2*(n:ℝ)*hostMaximum B*logScale n+(C:ℝ)*((n:ℝ)*n):=by
      nlinarith only [scaled,cost]
    exact_mod_cast result
  obtain ⟨N,allN⟩:=eventually_atTop.mp all
  exact ⟨C,N,allN⟩

/-- The same uniform rank estimate has the manuscript's natural-log error. -/
theorem real_rate_of_rank_rate {K : ℝ} (kp : 0≤K)
    (rate : ∀ᶠ n : ℕ in atTop,∀B : List GridPoint,B.Sublist (squarePoints n)→
      (denseNumerator n B.length:ℝ)/(2*n)-K*n/(R n:ℝ)≤(hostMaximum B:ℝ)) :
    ∃C : ℝ,0<C ∧ ∃N : ℕ,∀n≥N,∀B : List GridPoint,B.Sublist (squarePoints n)→
      (denseNumerator n B.length:ℝ)/(2*n)-C*n/Real.log n≤(hostMaximum B:ℝ) := by
  let C : ℝ:=200000*K+1
  have all : ∀ᶠ n : ℕ in atTop,∀B : List GridPoint,B.Sublist (squarePoints n)→
      (denseNumerator n B.length:ℝ)/(2*n)-C*n/Real.log n≤(hostMaximum B:ℝ) := by
    filter_upwards [rate,rank_twenty,eventually_ge_atTop 2] with n bound rank large
    intro B sub
    have rp : (0:ℝ)<R n:=by exact_mod_cast (show 0<R n by omega)
    have r1 : (1:ℝ)≤R n:=by exact_mod_cast (show 1≤R n by omega)
    have floor : Real.log n/100000<(R n:ℝ)+1:=Nat.lt_floor_add_one _
    have le : Real.log n≤200000*(R n:ℝ):=by linarith only [floor,r1]
    have lp : 0<Real.log n:=Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have pay : K*n/(R n:ℝ)≤C*n/Real.log n := by
      apply (div_le_div_iff₀ rp lp).mpr
      have mul:=mul_le_mul_of_nonneg_left le (mul_nonneg kp (Nat.cast_nonneg n))
      dsimp only [C]
      nlinarith only [mul,mul_nonneg (Nat.cast_nonneg n) rp.le]
    exact (sub_le_sub_left pay _).trans (bound B sub)
  obtain ⟨N,allN⟩:=eventually_atTop.mp all
  exact ⟨C,by dsimp [C];positivity,N,allN⟩

end
end NoFourCircle.HostTheorem
