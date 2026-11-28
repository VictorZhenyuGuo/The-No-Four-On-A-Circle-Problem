import NoFourOnACircleV3_2_FixedMomentRate
import NoFourOnACircleV3_2_FrozenLaw

/-! # Complete heavy-line records at the manuscript bandwidth -/
namespace NoFourCircle.FrozenLine
open FirstSource TwoColourPopulation PaperScale ThirdLayer.PopulationTransfer
open Filter
noncomputable section

theorem frozen_scalar_choice (n : ℕ) (H : ℚ) (hn : 1≤(n:ℝ)) (hp : 100≤(H:ℝ))
    (pw : (H:ℝ)^416≤(n:ℝ)^(1/1000:ℝ)) (large : 4≤(n:ℝ)^(399/1000:ℝ)) :
    let δ : ℚ :=1/(4*H^20)
    envelope n H 2≤(δ:ℝ) ∧ H/n≤δ := by
  have h0 : 0<(H:ℝ) := by linarith only [hp]
  have h1 : 1≤(H:ℝ) := by linarith only [hp]
  have np : (0:ℝ)<n := zero_lt_one.trans_le hn
  have shift : ((H:ℝ)+2)*4≤(H:ℝ)^2 := by nlinarith only [hp,sq_nonneg ((H:ℝ)-99)]
  have ex : Real.exp (198*Real.log (((H:ℝ)+2)*4))≤(H:ℝ)^396 := by
    have g:=pow_le_pow_left₀ (by positivity : 0≤((H:ℝ)+2)*4) shift 198
    rw [←pow_mul] at g
    have eq : Real.exp (198*Real.log (((H:ℝ)+2)*4))=(((H:ℝ)+2)*4)^198 := by
      simpa only [Nat.cast_ofNat,Real.exp_log (by positivity : 0<((H:ℝ)+2)*4)] using Real.exp_nat_mul (Real.log (((H:ℝ)+2)*4)) 198
    rw [eq];exact g
  have cb : (4:ℝ)*(n:ℝ)^(-(2/5):ℝ)*(H:ℝ)^416≤1 := by
    have eb:=mul_le_mul large pw (pow_nonneg h0.le _) (Real.rpow_nonneg np.le _)
    rw [←Real.rpow_add np] at eb
    have g:=mul_le_mul_of_nonneg_right eb (Real.rpow_nonneg np.le (-(2/5):ℝ))
    rw [←Real.rpow_add np] at g
    norm_num at g
    linarith only [g]
  have den : 0<4*(H:ℝ)^20 := by positivity
  have H21 : (H:ℝ)^21≤(H:ℝ)^416 := pow_le_pow_right₀ h1 (by decide)
  have x4 : (4:ℝ)*(H:ℝ)^21≤(n:ℝ) := by
    have z:=mul_le_mul large (H21.trans pw) (pow_nonneg h0.le _) (Real.rpow_nonneg np.le _)
    rw [←Real.rpow_add np] at z
    exact z.trans ((Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (399/1000:ℝ)+1/1000≤1)).trans_eq (Real.rpow_one _))
  dsimp only
  constructor
  · simp only [Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow]
    apply (le_div_iff₀ den).mpr
    have u:=mul_le_mul_of_nonneg_left ex (Real.rpow_nonneg np.le (-(2/5):ℝ))
    have z:=mul_le_mul_of_nonneg_right u den.le
    rw [show ((n:ℝ)^(-(2/5):ℝ)*(H:ℝ)^396)*(4*(H:ℝ)^20)=4*(n:ℝ)^(-(2/5):ℝ)*(H:ℝ)^416 by ring] at z
    apply le_trans _ (z.trans cb)
    unfold envelope
    norm_num
  · apply (Rat.cast_le (K:=ℝ)).mp
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow]
    apply (div_le_div_iff₀ np den).mpr
    simpa only [mul_one,one_mul,show (H:ℝ)*(4*(H:ℝ)^20)=4*(H:ℝ)^21 by ring] using x4

/-- The j=0 line-moment estimate for every feasible complete record, with
no intensity, pattern or moment assumptions. -/
theorem complete_line_records {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∃E : Construction c n, PatternLaw E ∧
      ∀ (d p : GridPoint), d∈dirs (R n) → ∀(x y : Option (line n d p)),
      (∀u,x=some u→y≠some u) →
      |recordTable E d p x y-density E.α E.β E.H x y/(n:ℚ)^size x y|≤
        (1/E.H^20)/(n:ℚ)^size x y := by
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have high {a : ℝ} (ha : 0<a) (x : ℝ) := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop x
  filter_upwards [two_layer_theorem cp,width_power cp 416 (by decide),lg.eventually_ge_atTop 10000000,
    high (by norm_num : 0<(399/1000:ℝ)) 4,high (by norm_num : 0<(1/100000:ℝ)) 24] with n data power huge grow twenty
  obtain ⟨E,aw,bw,_,_,law⟩:=data
  have h0 : (0:ℚ)<E.H := by linarith only [E.width]
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at huge
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [huge]
  have hn : (1:ℝ)≤n := by exact_mod_cast E.positive
  have np:=zero_lt_one.trans_le hn
  have hp : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  have sc:=frozen_scalar_choice n E.H hn hp (power E) grow
  have b : (n:ℝ)^(-(1/100000):ℝ)≤1/24 := by
    rw [Real.rpow_neg np.le]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<24) twenty
  have bp:=Real.rpow_nonneg np.le (-(1/100000):ℝ)
  have a0 : (0:ℝ)≤E.α := by linarith only [aw.1,b]
  have a1 : (E.α:ℝ)≤1 := by linarith only [aw.2,bp]
  have b0 : (0:ℝ)≤E.β := by linarith only [bw.1,b]
  have b1 : (E.β:ℝ)≤1 := by linarith only [bw.2,bp]
  refine ⟨E,law,?_⟩
  intro d p hd x y good
  let δ : ℚ :=1/(4*E.H^20)
  have result:=frozen_law E law δ (by dsimp [δ];positivity) sc.1 (by omega)
    (by exact_mod_cast a0) (by exact_mod_cast a1) (by exact_mod_cast b0) (by exact_mod_cast b1) d p hd x y good
  apply result.trans (div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _))
  have h : 4*δ=1/E.H^20 := by dsimp [δ];field_simp
  linarith only [sc.2,h]

end
end NoFourCircle.FrozenLine
