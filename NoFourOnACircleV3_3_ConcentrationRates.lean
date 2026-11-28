import NoFourOnACircleV3_3_ConcentrationStrata
import NoFourOnACircleV3_3_PaperConstants

/-! # Uniform quantitative rates for the actual fixed-order probabilities -/
namespace NoFourCircle.DeletionConcentration
open Filter TwoColourPopulation PaperScale ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open scoped BigOperators
noncomputable section

/-- Every fixed pattern needed for Section 7 has a uniform power-saving error.
This is derived from the actual bandwidth restriction, not assumed separately. -/
theorem eventually_envelope {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∀E : Construction c n, MomentPaperWindow E → ∀k≤8,
      envelope n E.H k ≤ (n:ℝ)^(-(399/1000):ℝ) := by
  filter_upwards [width_power cp 1188 (by decide)] with n hp
  intro E w k small
  have H0 : (0:ℝ)<E.H := by exact_mod_cast (show (0:ℚ)<E.H by linarith only [E.width])
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  have hsq : ((E.H:ℝ)+2)*10 ≤ (E.H:ℝ)^2 := by
    nlinarith only [w.width,sq_nonneg ((E.H:ℝ)-100)]
  have expBound : Real.exp (594*Real.log (((E.H:ℝ)+2)*10)) ≤ (E.H:ℝ)^1188 := by
    rw [show (594:ℝ)=(594:ℕ) by norm_num,Real.exp_nat_mul,
      Real.exp_log (by positivity)]
    exact (pow_le_pow_left₀ (by positivity) hsq 594).trans_eq (by rw [←pow_mul])
  apply (envelope_mono n (by exact_mod_cast E.width) small).trans
  calc
    envelope n E.H 8 ≤ (n:ℝ)^(-(2/5):ℝ)*(E.H:ℝ)^1188 := by
      unfold envelope
      norm_num only [Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num,
        show (8:ℝ)+2=10 by norm_num,show (66:ℝ)*9=594 by norm_num]
      exact mul_le_mul_of_nonneg_left expBound (Real.rpow_nonneg np.le _)
    _ ≤ (n:ℝ)^(-(2/5):ℝ)*(n:ℝ)^(1/1000:ℝ) :=
      mul_le_mul_of_nonneg_left (hp E) (Real.rpow_nonneg np.le _)
    _ = _ := by rw [←Real.rpow_add np];norm_num

/-- The coarse exceptional-pattern factor is subpolynomial uniformly over all
constructed populations. -/
theorem eventually_coarse_factor {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∀E : Construction c n, MomentPaperWindow E → ∀k≤8,
      (2*(SecondGraph.W E.H:ℝ))^k ≤ (n:ℝ)^(1/1000:ℝ) := by
  filter_upwards [width_power cp 72 (by decide)] with n bound
  intro E w k small
  have H0 : (0:ℝ)≤E.H := by linarith only [w.width]
  have H1 : (1:ℝ)≤E.H := by linarith only [w.width]
  have base : 2*(SecondGraph.W E.H:ℝ) ≤ (E.H:ℝ)^9 := by
    change 2*((1+E.H)^4:ℚ) ≤ (E.H:ℝ)^9
    push_cast
    have mid : (1+(E.H:ℝ)) ≤ (E.H:ℝ)^2 := by nlinarith only [w.width,sq_nonneg ((E.H:ℝ)-1)]
    calc
      _ ≤ (E.H:ℝ)*((E.H:ℝ)^2)^4 :=
        mul_le_mul (by linarith only [w.width]) (pow_le_pow_left₀ (by positivity) mid 4)
          (by positivity) H0
      _ = _ := by ring
  have b0 : (0:ℝ)≤2*(SecondGraph.W E.H:ℝ) := by unfold SecondGraph.W;positivity
  calc
    _ ≤ ((E.H:ℝ)^9)^k := pow_le_pow_left₀ b0 base k
    _ = (E.H:ℝ)^(9*k) := by rw [pow_mul]
    _ ≤ (E.H:ℝ)^72 := pow_le_pow_right₀ H1 (by omega)
    _ ≤ _ := bound E

/-- The fourth powers of the two intensities approach the coefficients 1 and
16, with one common explicit error. -/
theorem near_fourth_power {c n} (E : Construction c n) (near : NearUnit E)
    (w : MomentPaperWindow E) (both : Bool) :
    |((if both then E.α+E.β else E.α:ℚ):ℝ)^4 - (if both then 16 else 1)| ≤
      896*(n:ℝ)^(-(1/100000):ℝ) := by
  let x : ℝ := if both then (E.α:ℝ)+(E.β:ℝ) else E.α
  let y : ℝ := if both then 2 else 1
  let d : ℝ := (n:ℝ)^(-(1/100000):ℝ)
  have ap : (0:ℝ)≤E.α := by exact_mod_cast w.first.1
  have bp : (0:ℝ)≤E.β := by exact_mod_cast w.second.1
  have au : (E.α:ℝ)≤1 := by exact_mod_cast w.first.2
  have bu : (E.β:ℝ)≤1 := by exact_mod_cast w.second.2
  have d0 : 0≤d := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have al : 1-12*d≤(E.α:ℝ) := near.1.1
  have bl : 1-16*d≤(E.β:ℝ) := near.2.1
  have xy : 0≤x ∧ x≤y ∧ y≤2 ∧ 0≤y ∧ y-x≤28*d := by
    cases both <;> simp only [x,y,Bool.false_eq_true,if_false,if_true]
    · exact ⟨ap,au,by norm_num,by norm_num,by linarith only [al,d0]⟩
    · exact ⟨add_nonneg ap bp,by linarith only [au,bu],le_refl _,by norm_num,
        by linarith only [al,bl]⟩
  have x2 : x≤2 := xy.2.1.trans xy.2.2.1
  have bound : y^3+y^2*x+y*x^2+x^3 ≤ 32 := by
    have xpow2 := pow_le_pow_left₀ xy.1 x2 2
    have xpow3 := pow_le_pow_left₀ xy.1 x2 3
    have ypow2 := pow_le_pow_left₀ xy.2.2.2.1 xy.2.2.1 2
    have ypow3 := pow_le_pow_left₀ xy.2.2.2.1 xy.2.2.1 3
    have cross1 := mul_le_mul ypow2 x2 xy.1 (by norm_num : (0:ℝ)≤2^2)
    have cross2 := mul_le_mul xy.2.2.1 xpow2 (sq_nonneg x) (by norm_num : (0:ℝ)≤2)
    norm_num at xpow3 ypow3 cross1 cross2
    linarith only [xpow3,ypow3,cross1,cross2]
  have factor0 : 0≤y^3+y^2*x+y*x^2+x^3 := by positivity
  have estimate : |x^4-y^4|≤896*d := by
    rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ xy.1 xy.2.1 4))]
    calc
      _ = (y-x)*(y^3+y^2*x+y*x^2+x^3) := by ring
      _ ≤ (28*d)*32 := mul_le_mul xy.2.2.2.2 bound factor0 (by positivity)
      _ = _ := by ring
  cases both <;> simpa [x,y,d,show (2:ℝ)^4=16 by norm_num] using estimate

end
end NoFourCircle.DeletionConcentration
