import NoFourOnACircleV3_2_ResourceCenters
import NoFourOnACircleV3_2_SecondTail

namespace NoFourCircle.OldHistoryClipping
open FirstDirections FirstSource FirstLineGraph PaperScale SecondGraph Filter

/-- The deterministic error of every centre is smaller than half the
smallest clipping slack. The estimate only uses the original D₂ window,
the original lower scale of σ, and the heavy-direction inventory. -/
theorem center_gap : ∀ᶠ n : ℕ in atTop, ∀ H σ : ℚ, 2<H → σ≤1 →
    (n:ℝ)^(-(1/20):ℝ)≤(σ:ℝ) → (n:ℝ)^(98/100:ℝ)≤(D₂ n H σ:ℝ) →
    centerError (dirs (R n)) H ≤ (n:ℚ)*σ/(8*(R n:ℚ)^2) := by
  have grow : ∀ᶠ n : ℕ in atTop, 50000≤(n:ℝ)^(1/2:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 50000
  filter_upwards [eventually_window,eventually_ge_atTop (1:ℕ),grow] with n w hn big
  intro H σ hp hs fl dl
  let N:ℝ:=n
  let h:ℝ:=H
  let s:ℝ:=σ
  let r:ℝ:=R n
  let m:ℝ:=(dirs (R n)).length
  have b : 1≤N := by dsimp only [N];exact_mod_cast hn
  have np : 0<N := zero_lt_one.trans_le b
  have rp : 0<r := by dsimp only [r];exact_mod_cast w.positiveR
  have hh : 2<h := by dsimp only [h];exact_mod_cast hp
  have su : s≤1 := by dsimp only [s];exact_mod_cast hs
  have wp : 0<(1+h)^4 := pow_pos (by linarith) _
  have prod (a b : ℝ) : N^a*N^b=N^(a+b) := (Real.rpow_add np a b).symm
  have lo : N^(98/100:ℝ)≤(1+2*s)*N/(1+h)^4 := by simpa [D₂,W,N,h,s] using dl
  have wa : (1+h)^4≤3*N^(1/50:ℝ) := by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos np (98/100:ℝ))).mp
    rw [show N^(98/100:ℝ)*(3*N^(1/50:ℝ))=3*N by
      rw [mul_left_comm,prod];norm_num]
    have z:=(le_div_iff₀ wp).mp lo
    linarith only [z,mul_le_mul_of_nonneg_right su np.le]
  have hpow : h^5≤9*N^(1/25:ℝ) := by
    have sz:=pow_le_pow_left₀ wp.le wa 2
    have sq : (N^(1/50:ℝ))^2=N^(1/25:ℝ) := by rw [pow_two,prod];norm_num
    rw [mul_pow,sq,←pow_mul] at sz
    refine (pow_le_pow_left₀ (by linarith : 0≤h) (by linarith : h≤1+h) 5).trans
      ((pow_le_pow_right₀ (by linarith : 1≤1+h) (by decide : 5≤4*2)).trans ?_)
    linarith only [sz]
  have oldr : 100*r^2 ≤ N^(1/100000:ℝ) := (show (100:ℝ)*r^2≤(B n:ℝ) by dsimp only [r];exact_mod_cast w.rank).trans w.lower
  have rr : r^2≤N^(1/100:ℝ) := (show r^2≤N^(1/100000:ℝ) by linarith [sq_nonneg r]).trans (Real.rpow_le_rpow_of_exponent_le b (by norm_num))
  have nd : (dirs (R n)).length=(FirstDirections.heavy (R n)).card := by simp [dirs,inventory]
  have md : m≤N^(1/100:ℝ) := by
    have c:=heavy_rank (R n) w.positiveR
    rw [←nd] at c
    exact ((show m≤100*r^2 by dsimp only [m,r];exact_mod_cast c).trans oldr).trans (Real.rpow_le_rpow_of_exponent_le b (by norm_num))
  have one : 1≤N^(1/100:ℝ) := Real.one_le_rpow b (by norm_num)
  have a:=mul_le_mul (show 1+m≤2*N^(1/100:ℝ) by linarith) hpow
    (pow_nonneg (by linarith) _) (by positivity)
  have c:=mul_le_mul a rr (sq_nonneg _) (by positivity)
  have c' : (1+m)*h^5*r^2 ≤18*N^(3/50:ℝ) := by
    refine c.trans_eq ?_
    rw [show (2*N^(1/100:ℝ)*(9*N^(1/25:ℝ)))*N^(1/100:ℝ)=
      18*(N^(1/100:ℝ)*N^(1/25:ℝ)*N^(1/100:ℝ)) by ring,prod,prod];norm_num
  have g:=mul_le_mul_of_nonneg_right big (Real.rpow_nonneg np.le (3/50:ℝ))
  have g' : 50000*N^(3/50:ℝ) ≤ N^(19/20:ℝ) := by
    refine g.trans ?_
    change N^(1/2:ℝ)*N^(3/50:ℝ)≤_
    rw [prod]
    exact Real.rpow_le_rpow_of_exponent_le b (by norm_num)
  have ns : N^(19/20:ℝ)≤N*s := by
    calc N^(19/20:ℝ) = N^((1:ℝ)+(-(1/20):ℝ)) := by norm_num
         _ = N*N^(-(1/20):ℝ) := by rw [←prod,Real.rpow_one]
         _ ≤ _ := mul_le_mul_of_nonneg_left fl np.le
  have cash : 330*(1+m)*h^5 ≤ N*s/(8*r^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [c',g',ns,Real.rpow_nonneg np.le (3/50)]
  dsimp only [centerError]
  dsimp only [N,h,s,m,r] at cash
  exact_mod_cast cash

end NoFourCircle.OldHistoryClipping
