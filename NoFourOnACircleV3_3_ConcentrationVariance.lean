import NoFourOnACircleV3_3_CollinearStrata
import NoFourOnACircleV3_3_ConcentrationDecay
import NoFourOnACircleV3_3_ConcentrationProbability

/-! # Explicit second-moment and overlap bounds for the actual sampler -/
namespace NoFourCircle.DeletionConcentration
open TwoColourPopulation PaperScale ThirdLayer.SquareReference ThirdLayer.PopulationTransfer
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable

theorem budget_nonneg {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (both regular : Bool) (k : ℕ) : 0≤patternBudget E both k regular := by
  have a0 : (0:ℝ)≤E.α := by exact_mod_cast w.first.1
  have b0 : (0:ℝ)≤E.β := by exact_mod_cast w.second.1
  unfold patternBudget
  split
  · split
    · unfold envelope;positivity
    · unfold SecondGraph.W;positivity
  · unfold envelope;positivity

theorem regular_budget {c n} (E : Construction c n) (_w : MomentPaperWindow E)
    (both : Bool) (k : ℕ) :
    patternBudget E both k true ≤
      ((((if both then E.α+E.β else E.α):ℚ):ℝ)^k+2^k*envelope n E.H k)/(n:ℝ)^k := by
  have env0 : 0≤envelope n E.H k := by unfold envelope;positivity
  have one : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
  cases both
  · unfold patternBudget
    simp only [Bool.false_eq_true,if_false]
    exact div_le_div_of_nonneg_right (add_le_add (le_refl _) (le_mul_of_one_le_left env0 one))
      (pow_nonneg (Nat.cast_nonneg _) _)
  · simp [patternBudget]

theorem regular_budget_small {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (both : Bool) (k : ℕ) (env : envelope n E.H k≤1) :
    patternBudget E both k true ≤ 2^(k+1)/(n:ℝ)^k := by
  have a0 : (0:ℝ)≤E.α := by exact_mod_cast w.first.1
  have b0 : (0:ℝ)≤E.β := by exact_mod_cast w.second.1
  have a1 : (E.α:ℝ)≤1 := by exact_mod_cast w.first.2
  have b1 : (E.β:ℝ)≤1 := by exact_mod_cast w.second.2
  have base : (0:ℝ)≤(((if both then E.α+E.β else E.α):ℚ):ℝ) ∧
      (((if both then E.α+E.β else E.α):ℚ):ℝ)≤2 := by
    cases both <;> simp only [Bool.false_eq_true,if_false,if_true,Rat.cast_add]
    · exact ⟨a0,by linarith only [a1]⟩
    · exact ⟨add_nonneg a0 b0,by linarith only [a1,b1]⟩
  apply (regular_budget E w both k).trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
  have er := mul_le_mul_of_nonneg_left env (by positivity : (0:ℝ)≤2^k)
  have pw := pow_le_pow_left₀ base.1 base.2 k
  rw [pow_succ]
  linarith only [er,pw]

theorem exceptional_budget {c n} (E : Construction c n) (w : MomentPaperWindow E)
    (both : Bool) (k : ℕ) (env : envelope n E.H k≤1)
    (coarse : (2*(SecondGraph.W E.H:ℝ))^k≤(n:ℝ)^(1/1000:ℝ)) :
    patternBudget E both k false ≤ 4*(n:ℝ)^(1/1000:ℝ)/(n:ℝ)^k := by
  have np : (1:ℝ)≤n := by exact_mod_cast E.positive
  cases both
  · have a0 : (0:ℝ)≤E.α := by exact_mod_cast w.first.1
    have a1 : (E.α:ℝ)≤1 := by exact_mod_cast w.first.2
    have ap := pow_le_one₀ a0 a1 (n:=k)
    have unit : (1:ℝ)≤(n:ℝ)^(1/1000:ℝ) := Real.one_le_rpow np (by norm_num)
    unfold patternBudget
    simp only [Bool.false_eq_true,if_false]
    exact div_le_div_of_nonneg_right (by linarith only [ap,env,unit]) (pow_nonneg (Nat.cast_nonneg _) _)
  · simp only [patternBudget,if_true,Bool.false_eq_true,if_false,div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left coarse (by norm_num))
      (pow_nonneg (Nat.cast_nonneg _) _)

/-- The actual pair-stratum sum with the seven nonzero geometric classes. -/
private theorem strata_expand {c n} (E : Construction c n) (both : Bool) :
    strataBudget E both (CollinearPairs.allPairs n (R n)) 8 =
      (CollinearPairs.stratum n (R n) 4 true).card*patternBudget E both 4 true +
      (CollinearPairs.stratum n (R n) 5 true).card*patternBudget E both 5 true +
      (CollinearPairs.stratum n (R n) 6 true).card*patternBudget E both 6 true +
      (CollinearPairs.stratum n (R n) 7 true).card*patternBudget E both 7 true +
      (CollinearPairs.stratum n (R n) 7 false).card*patternBudget E both 7 false +
      (CollinearPairs.stratum n (R n) 8 true).card*patternBudget E both 8 true +
      (CollinearPairs.stratum n (R n) 8 false).card*patternBudget E both 8 false := by
  have small (k : ℕ) (hk : k≤6) := CollinearPairs.stratum_small_exceptional E.window.positiveR (cutoff_le_n E.positive) hk
  have below (k : ℕ) (hk : k<4) (b : Bool) := CollinearPairs.stratum_outside_range (n:=n) (r:=R n) (Or.inl hk) b
  unfold strataBudget
  norm_num [Finset.sum_range_succ,below,small,CollinearPairs.stratum]
  ring

/-- A raw bound keeping powers of n and R visible for exact normalization. -/
def rawSecondBudget {c n} (E : Construction c n) (both : Bool) : ℝ :=
  let N : ℝ := (lightFamily n (R n)).card
  let r : ℝ := R n
  let x : ℝ := n
  let g : ℝ := (((if both then E.α+E.β else E.α):ℚ):ℝ)
  N*32/x^4 + (20000*x^6/r^2)*(64/x^5) + (82944*x^7/r^3)*(128/x^6) +
    (256*x^8/r^2)*(256/x^7) +
    (262144*N*x^2*((n.log2:ℝ)+1))*(4*x^(1/1000:ℝ)/x^7) +
    N^2*((g^8+256*envelope n E.H 8)/x^8) +
    (256*N*x^4/r)*(4*x^(1/1000:ℝ)/x^8)

theorem actual_second_moment_raw {c n} (E : Construction c n) (law : PatternLaw E)
    (w : MomentPaperWindow E) (both : Bool) (rank : 8≤R n)
    (env : ∀k≤8,envelope n E.H k≤1)
    (coarse : ∀k≤8,(2*(SecondGraph.W E.H:ℝ))^k≤(n:ℝ)^(1/1000:ℝ)) :
    (E.population.average (fun o => (count both (lightFamily n (R n)) o)^2):ℝ) ≤ rawSecondBudget E both := by
  have bound := count_second_moment_budget E law w both (lightFamily n (R n)) rank lightFamily_four
  change _≤strataBudget E both (CollinearPairs.allPairs n (R n)) 8 at bound
  rw [strata_expand] at bound
  have rn := cutoff_le_n E.positive
  have rp : (0:ℝ)<R n := by exact_mod_cast E.window.positiveR
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  let N : ℝ := (lightFamily n (R n)).card
  have b4 : ((CollinearPairs.stratum n (R n) 4 true).card:ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast CollinearPairs.stratum4_bound n (R n) true
  have b5 : ((CollinearPairs.stratum n (R n) 5 true).card:ℝ) ≤ 20000*(n:ℝ)^6/(R n:ℝ)^2 := by
    apply (le_div_iff₀ (pow_pos rp _)).mpr
    have h := CollinearPairs.stratum5_bound E.window.positiveR rn true
    exact_mod_cast (by simpa only [mul_comm] using h)
  have b6 : ((CollinearPairs.stratum n (R n) 6 true).card:ℝ) ≤ 82944*(n:ℝ)^7/(R n:ℝ)^3 := by
    apply (le_div_iff₀ (pow_pos rp _)).mpr
    have h := CollinearPairs.stratum6_bound E.window.positiveR rn true
    exact_mod_cast (by simpa only [mul_comm] using h)
  have b7 : ((CollinearPairs.stratum n (R n) 7 true).card:ℝ) ≤ 256*(n:ℝ)^8/(R n:ℝ)^2 := by
    apply (le_div_iff₀ (pow_pos rp _)).mpr
    have h := CollinearPairs.stratum7_bound E.window.positiveR rn true
    exact_mod_cast (by simpa only [mul_comm] using h)
  have e7 : ((CollinearPairs.stratum n (R n) 7 false).card:ℝ) ≤
      262144*N*(n:ℝ)^2*((n.log2:ℝ)+1) := by
    dsimp only [N]
    exact_mod_cast CollinearPairs.stratum7_exceptional E.window.positiveR rn
  have b8 : ((CollinearPairs.stratum n (R n) 8 true).card:ℝ) ≤ N^2 := by
    dsimp only [N]
    exact_mod_cast CollinearPairs.stratum8_bound n (R n) true
  have e8 : ((CollinearPairs.stratum n (R n) 8 false).card:ℝ) ≤ 256*N*(n:ℝ)^4/(R n:ℝ) := by
    dsimp only [N]
    apply (le_div_iff₀ rp).mpr
    have h := CollinearPairs.stratum8_exceptional E.window.positiveR rn
    exact_mod_cast (by simpa only [mul_comm] using h)
  have term {k b U} (card : ((CollinearPairs.stratum n (R n) k b).card:ℝ)≤U)
      {V : ℝ} (budget : patternBudget E both k b≤V) :
      ((CollinearPairs.stratum n (R n) k b).card:ℝ)*patternBudget E both k b ≤ U*V :=
    mul_le_mul card budget (budget_nonneg E w both b k) (Nat.cast_nonneg _ |>.trans card)
  have t4 := term b4 (regular_budget_small E w both 4 (env 4 (by decide)))
  have t5 := term b5 (regular_budget_small E w both 5 (env 5 (by decide)))
  have t6 := term b6 (regular_budget_small E w both 6 (env 6 (by decide)))
  have t7 := term b7 (regular_budget_small E w both 7 (env 7 (by decide)))
  have u7 := term e7 (exceptional_budget E w both 7 (env 7 (by decide)) (coarse 7 (by decide)))
  have t8 := term b8 (regular_budget E w both 8)
  have u8 := term e8 (exceptional_budget E w both 8 (env 8 (by decide)) (coarse 8 (by decide)))
  apply bound.trans
  unfold rawSecondBudget
  norm_num only [show (2:ℝ)^(4+1)=32 by norm_num,show (2:ℝ)^(5+1)=64 by norm_num,
    show (2:ℝ)^(6+1)=128 by norm_num,show (2:ℝ)^(7+1)=256 by norm_num,
    show (2:ℝ)^8=256 by norm_num] at t4 t5 t6 t7 t8
  simpa only [N,mul_div_assoc] using
    add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t4 t5) t6) t7) u7) t8) u8


theorem geometricMass_eq {c n} (E : Construction c n) :
    geometricMass n = (R n:ℝ)*(lightFamily n (R n)).card/(n:ℝ)^5 := by
  rw [lightFamily_card E.window.positiveR (cutoff_le_n E.positive)]
  unfold geometricMass TotientTail.normalizedCount TotientTail.recip
  push_cast
  ring

theorem normalized_rawSecond {c n} (E : Construction c n) (both : Bool) :
    ((R n:ℝ)/(n:ℝ))^2 * rawSecondBudget E both =
      32*geometricMass n*((R n:ℝ)/(n:ℝ)) + 1280000/(n:ℝ) +
      10616832/((R n:ℝ)*(n:ℝ)) + 65536/(n:ℝ) +
      1048576*geometricMass n*(R n:ℝ)*((n.log2:ℝ)+1)*(n:ℝ)^(1/1000:ℝ)/(n:ℝ)^2 +
      (geometricMass n)^2*(((if both then E.α+E.β else E.α:ℚ):ℝ))^8 +
      256*(geometricMass n)^2*envelope n E.H 8 +
      1024*geometricMass n*(n:ℝ)^(1/1000:ℝ)/(n:ℝ) := by
  have np : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by have := E.positive;omega)
  have rp : (R n:ℝ)≠0 := by exact_mod_cast (show R n≠0 by have := E.window.positiveR;omega)
  rw [geometricMass_eq E]
  unfold rawSecondBudget
  dsimp only
  field_simp
  ring

theorem small_power_div {n : ℕ} (np : (0:ℝ)<n) :
    (n:ℝ)^(1/1000:ℝ)/(n:ℝ) = 1/(n:ℝ)^(999/1000:ℝ) := by
  calc
    _ = (n:ℝ)^(1/1000:ℝ)/(n:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
    _ = (n:ℝ)^(-(999/1000):ℝ) := by rw [←Real.rpow_sub np];norm_num
    _ = _ := by rw [Real.rpow_neg np.le,one_div]

/-- The explicit geometric second-moment upper bound after removing its sharp
leading square. -/
theorem raw_second_remainder {c n} (E : Construction c n) (both : Bool)
    (env : envelope n E.H 8≤(n:ℝ)^(-(399/1000):ℝ)) :
    ((R n:ℝ)/(n:ℝ))^2*rawSecondBudget E both -
        (geometricMass n)^2*(((if both then E.α+E.β else E.α:ℚ):ℝ))^8 ≤
      varianceLimitError n - 512*(geometricMass n)^2*(n:ℝ)^(-(399/1000):ℝ) := by
  have np : (0:ℝ)<n := by exact_mod_cast E.positive
  have rp : (1:ℝ)≤R n := by exact_mod_cast E.window.positiveR
  have D0 := geometricMass_nonneg n
  have denominator : (n:ℝ)≤(R n:ℝ)*(n:ℝ) := by nlinarith only [rp,np]
  have s6 : 10616832/((R n:ℝ)*(n:ℝ)) ≤ 10616832/(n:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) np denominator
  have log : (n.log2:ℝ)+1≤2*(n:ℝ) := by
    have old : (n.log2:ℝ)≤n := by exact_mod_cast Nat.log2_le_self n
    have n1 : (1:ℝ)≤n := by exact_mod_cast E.positive
    linarith only [old,n1]
  have ex : 1048576*geometricMass n*(R n:ℝ)*((n.log2:ℝ)+1)*(n:ℝ)^(1/1000:ℝ)/(n:ℝ)^2 ≤
      2097152*geometricMass n*((R n:ℝ)/(n:ℝ)^(999/1000:ℝ)) := by
    calc
      _ ≤ 1048576*geometricMass n*(R n:ℝ)*(2*(n:ℝ))*(n:ℝ)^(1/1000:ℝ)/(n:ℝ)^2 := by
        gcongr
      _ = 2097152*geometricMass n*(R n:ℝ)*((n:ℝ)^(1/1000:ℝ)/(n:ℝ)) := by field_simp;ring
      _ = _ := by rw [small_power_div np];ring
  have er := mul_le_mul_of_nonneg_left env (by positivity : (0:ℝ)≤256*(geometricMass n)^2)
  have last : 1024*geometricMass n*(n:ℝ)^(1/1000:ℝ)/(n:ℝ) =
      1024*geometricMass n/(n:ℝ)^(999/1000:ℝ) := by
    rw [mul_div_assoc,small_power_div np];ring
  rw [normalized_rawSecond,last]
  unfold varianceLimitError
  simp only [div_eq_mul_inv] at s6 ex ⊢
  linarith only [s6,ex,er]


/-- The centered second moment of the actual normalized light-collinear count
has the explicit vanishing upper bound. -/
theorem actual_normalized_variance {c n} (E : Construction c n) (law : PatternLaw E)
    (w : MomentPaperWindow E) (both : Bool) (rank : 8≤R n)
    (env : ∀k≤8,envelope n E.H k≤(n:ℝ)^(-(399/1000):ℝ))
    (coarse : ∀k≤8,(2*(SecondGraph.W E.H:ℝ))^k≤(n:ℝ)^(1/1000:ℝ)) :
    ((R n:ℝ)/(n:ℝ))^2 *
      (E.population.average (fun o => (count both (lightFamily n (R n)) o -
        meanCenter E both (lightFamily n (R n)) 4)^2):ℝ) ≤ varianceLimitError n := by
  let Q := lightFamily n (R n)
  let m := meanCenter E both Q 4
  let s : ℝ := (R n:ℝ)/(n:ℝ)
  let D := geometricMass n
  let g : ℝ := (((if both then E.α+E.β else E.α):ℚ):ℝ)
  let f : ℝ := if both then 16 else 1
  let e : ℝ := (n:ℝ)^(-(399/1000):ℝ)
  have np : (1:ℝ)≤n := by exact_mod_cast E.positive
  have e1 : e≤1 := Real.rpow_le_one_of_one_le_of_nonpos np (by norm_num)
  have D0 : 0≤D := geometricMass_nonneg n
  have m0 : (0:ℝ)≤(m:ℝ) := by dsimp [m,meanCenter];push_cast;positivity
  have error := light_count_mean_error E law both (by omega)
  change ((|E.population.average (count both Q)-m|:ℚ):ℝ)≤meanError E both Q 4 at error
  rw [Rat.cast_abs,Rat.cast_sub] at error
  have lower := (abs_le.mp error).1
  have second := actual_second_moment_raw E law w both rank (fun k hk => (env k hk).trans e1) coarse
  have identity := centered_second_moment E both Q m
  rw [←expected_count_square,←expected_count] at identity
  have identityReal := congrArg (fun x : ℚ => (x:ℝ)) identity
  push_cast at identityReal
  have pay : (E.population.average (fun o => (count both Q o-m)^2):ℝ) ≤
      rawSecondBudget E both-(m:ℝ)^2+2*(m:ℝ)*meanError E both Q 4 := by
    rw [identityReal]
    nlinarith only [second,lower,mul_nonneg m0 (by linarith only [lower] :
      0 ≤ (E.population.average (count both Q):ℝ)-(m:ℝ)+meanError E both Q 4)]
  have center : s*(m:ℝ)=D*g^4 := normalized_center E both
  have meanerr : s*meanError E both Q 4=D*f*envelope n E.H 4 := normalized_meanError E both
  have centerSquare : s^2*(m:ℝ)^2=D^2*g^8 := by
    calc _ = (s*(m:ℝ))^2 := by ring
         _ = (D*g^4)^2 := by rw [center]
         _ = _ := by ring
  have a0 : (0:ℝ)≤E.α := by exact_mod_cast w.first.1
  have b0 : (0:ℝ)≤E.β := by exact_mod_cast w.second.1
  have a1 : (E.α:ℝ)≤1 := by exact_mod_cast w.first.2
  have b1 : (E.β:ℝ)≤1 := by exact_mod_cast w.second.2
  have gRange : 0≤g ∧ g≤2 := by
    cases both <;> simp only [g,Bool.false_eq_true,if_false,if_true,Rat.cast_add]
    · exact ⟨a0,by linarith only [a1]⟩
    · exact ⟨add_nonneg a0 b0,by linarith only [a1,b1]⟩
  have g4 : g^4≤16 := by simpa only [show (2:ℝ)^4=16 by norm_num] using pow_le_pow_left₀ gRange.1 gRange.2 4
  have f0 : 0≤f := by cases both <;> norm_num [f]
  have f16 : f≤16 := by cases both <;> norm_num [f]
  have env0 : 0≤envelope n E.H 4 := by unfold envelope;positivity
  have scaledError : s^2*(2*(m:ℝ)*meanError E both Q 4)≤512*D^2*e := by
    calc
      _ = 2*(s*(m:ℝ))*(s*meanError E both Q 4) := by ring
      _ = 2*(D*g^4)*(D*f*envelope n E.H 4) := by rw [center,meanerr]
      _ ≤ 2*(D*16)*(D*16*e) := by gcongr;exact env 4 (by decide)
      _ = _ := by ring
  have scaled := mul_le_mul_of_nonneg_left pay (sq_nonneg s)
  have remainder := raw_second_remainder E both (env 8 (by decide))
  change s^2*rawSecondBudget E both-D^2*g^8≤varianceLimitError n-512*D^2*e at remainder
  change s^2*(E.population.average (fun o => (count both Q o-m)^2):ℝ)≤_
  nlinarith only [scaled,scaledError,centerSquare,remainder]

/-- The variance estimate is uniform over all actual constructions satisfying
the already-proved pattern and moment window. -/
theorem eventually_actual_variance {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀E : Construction c n,PatternLaw E → MomentPaperWindow E → ∀both : Bool,
    ((R n:ℝ)/(n:ℝ))^2 *
      (E.population.average (fun o => (count both (lightFamily n (R n)) o -
        meanCenter E both (lightFamily n (R n)) 4)^2):ℝ) ≤ varianceLimitError n := by
  filter_upwards [eventually_envelope cp,eventually_coarse_factor cp,
    PaperConstants.rank_tendsto.eventually_ge_atTop 8] with n env coarse rank
  intro E law w both
  exact actual_normalized_variance E law w both rank (env E w) (coarse E w)


end
end NoFourCircle.DeletionConcentration
