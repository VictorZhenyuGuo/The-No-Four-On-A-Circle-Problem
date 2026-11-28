import NoFourOnACircleV3_2_ThirdPrivateBudget
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Converting original matching and deletion rates to the integer square formulation -/
namespace NoFourCircle.SquareDeletion
open Filter PaperScale Alteration TwoColourPopulation

/-- The coefficient (200000) covers both the natural logarithm and the integer floor in R. -/
theorem log_scale_to_rank : ∀ᶠ n : ℕ in atTop, 0<R n ∧ logScale n≤200000*R n:=by
  have a:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3/2)
  have b:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<4/3)
  have logtwo : (7/12:ℝ)≤Real.log 2:=by
    rw [show (2:ℝ)=(3/2)*(4/3) by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    norm_num at a b
    linarith only [a,b]
  have grow:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 600000
  filter_upwards [grow] with n large
  have six : 6≤R n:=by apply Nat.le_floor;change (6:ℝ)≤Real.log n/100000;change 600000≤Real.log n at large;linarith only [large]
  have fl : Real.log n/100000<(R n:ℝ)+1:=Nat.lt_floor_add_one _
  have l:=Real.log2_le_logb n
  change (logScale n:ℝ)≤Real.log n/Real.log 2 at l
  have lp : 0<Real.log 2:=by linarith only [logtwo]
  have lower:=mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg (logScale n) : (0:ℝ)≤logScale n)
  have ls:=(le_div_iff₀ lp).mp l
  have rn : (6:ℝ)≤R n:=by exact_mod_cast six
  refine ⟨by omega,?_⟩
  exact_mod_cast (show (logScale n:ℝ)≤200000*(R n:ℝ) by linarith only [lower,ls,fl,rn])

/-- An actual finite experiment with separate cardinality and deletion rates supplies the
integer moment formulation. The constants can be chosen as ceilings of 400000 C and 200000 D. -/
theorem eventual_experiment_of_real_rates (C D : ℝ) (c0 : 0≤C) (d0 : 0≤D)
    (input : ∀ᶠ n : ℕ in atTop,∃e : FiniteExperiment (squarePoints n),
      (n:ℝ)*(5/2-C/(R n:ℝ))≤(expectedSize e.trials:ℝ) ∧
      (expectedObstructions e.trials:ℝ)≤D*n/(R n:ℝ)) : SquareMomentInput:=by
  let A:=⌈400000*C⌉₊;let B:=⌈200000*D⌉₊
  have rates : ∀ᶠ n : ℕ in atTop,∃e : FiniteExperiment (squarePoints n),
      5*(n:ℚ)*(logScale n:ℚ)≤2*expectedSize e.trials*(logScale n:ℚ)+(A:ℚ)*n ∧
      expectedObstructions e.trials*(logScale n:ℚ)≤(B:ℚ)*n:=by
    filter_upwards [input,log_scale_to_rank] with n he hr
    obtain ⟨e,lo,hi⟩:=he
    have np:=(Nat.cast_nonneg n : (0:ℝ)≤n)
    have rp : 0<(R n:ℝ):=by exact_mod_cast hr.1
    have ls:=(Nat.cast_nonneg (logScale n) : (0:ℝ)≤logScale n)
    have ratio : (logScale n:ℝ)/(R n:ℝ)≤200000:=(div_le_iff₀ rp).mpr (by exact_mod_cast hr.2)
    have ac:=mul_le_mul_of_nonneg_right (Nat.le_ceil (400000*C)) np
    have bc:=mul_le_mul_of_nonneg_right (Nat.le_ceil (200000*D)) np
    have asave:=mul_le_mul_of_nonneg_left ratio (mul_nonneg c0 np)
    have bsave:=mul_le_mul_of_nonneg_left ratio (mul_nonneg d0 np)
    have low : 5*(n:ℝ)*(logScale n:ℝ)≤2*(expectedSize e.trials:ℝ)*(logScale n:ℝ)+(A:ℝ)*n:=by
      calc
        _=2*((n:ℝ)*(5/2-C/(R n:ℝ)))*(logScale n:ℝ)+2*(C*n)*((logScale n:ℝ)/(R n:ℝ)):=by ring
        _≤_:=add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ)≤2)) ls) (by dsimp [A];linarith only [asave,ac])
    have high : (expectedObstructions e.trials:ℝ)*(logScale n:ℝ)≤(B:ℝ)*n:=by
      apply (mul_le_mul_of_nonneg_right hi ls).trans
      rw [show D*n/(R n:ℝ)*(logScale n:ℝ)=D*n*((logScale n:ℝ)/(R n:ℝ)) by ring]
      exact bsave.trans (by dsimp [B];linarith only [bc])
    exact ⟨e,by exact_mod_cast low,by exact_mod_cast high⟩
  obtain ⟨N,hN⟩:=eventually_atTop.mp rates
  exact ⟨A,B,N,hN⟩

theorem eventual_experiment_of_rates (C D : ℚ) (c0 : 0≤C) (d0 : 0≤D)
    (input : ∀ᶠ n : ℕ in atTop,∃e : FiniteExperiment (squarePoints n),
      (n:ℚ)*(5/2-C/(R n:ℚ))≤expectedSize e.trials ∧
      expectedObstructions e.trials≤D*n/(R n:ℚ)) : SquareMomentInput:=by
  apply eventual_experiment_of_real_rates (C:ℝ) (D:ℝ) (by exact_mod_cast c0) (by exact_mod_cast d0)
  filter_upwards [input] with n he
  obtain ⟨e,lo,hi⟩:=he
  have a:=(Rat.cast_le (K:=ℝ)).mpr lo
  have b:=(Rat.cast_le (K:=ℝ)).mpr hi
  push_cast at a b
  exact ⟨e,a,b⟩

theorem exceptional_power_room {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,∀E : Construction c n,
    (100:ℝ)≤E.H → E.H^16/(n:ℚ)≤1:=by
  filter_upwards [ThirdGraph.paper_power_room cp] with n h
  intro E hh
  have h100 : (100:ℚ)≤E.H:=by exact_mod_cast hh
  have h1 : 1≤E.H:=by linarith only [h100]
  have hn : 0<(n:ℚ):=by exact_mod_cast E.positive
  exact (div_le_one hn).mpr ((pow_le_pow_right₀ h1 (by decide : 16≤2600)).trans (h E hh))

end NoFourCircle.SquareDeletion
