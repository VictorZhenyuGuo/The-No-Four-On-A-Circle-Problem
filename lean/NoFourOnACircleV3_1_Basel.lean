import NoFourOnACircleV3_1
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.NumberTheory.ZetaValues

namespace NoFourCircle.ClassicalConstants
open Filter Finset
open scoped Topology

private theorem pi_pairs (k : ℕ) :
    (PackingLaw.piPartial k : ℝ) =
      4 * ∑ i ∈ range (2*k), (-1 : ℝ)^i / (2*i+1) := by
  induction k with
  | zero => simp [PackingLaw.piPartial]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
    have e : (-1 : ℝ)^(2*k)=1 := by rw [pow_mul];norm_num
    have o : (-1 : ℝ)^(2*k+1)= -1 := by rw [pow_succ,e];norm_num
    rw [PackingLaw.piPartial,Rat.cast_add,ih,e,o]
    push_cast
    ring_nf


private theorem gregory : Tendsto (fun n => (PackingLaw.piPartial (n+1) : ℝ)) atTop (𝓝 Real.pi) := by
  have idx : Tendsto (fun n : ℕ => 2*(n+1)) atTop atTop := tendsto_atTop.mpr (by
    intro b;exact eventually_atTop.mpr ⟨b,by intro n hn;omega⟩)
  have h := (Real.tendsto_sum_pi_div_four.comp idx).const_mul 4
  simpa only [Function.comp_def,←pi_pairs,show 4*(Real.pi/4)=Real.pi by ring] using h

private theorem zeta_eq (k : ℕ) :
    (GcdDensity.zetaTwo k : ℝ) =
    ∑ i ∈ range (k+1), (1 : ℝ)/(i : ℝ)^2 := by
  induction k with
  | zero => simp [GcdDensity.zetaTwo,CollinearShell.overHeights]
  | succ k ih =>
    rw [Finset.sum_range_succ,←ih]
    change ((GcdDensity.zetaTwo k+TotientTail.recip (0+k+1)^2 : ℚ) : ℝ)=_
    simp [TotientTail.recip]

private theorem basel : Tendsto (fun k => (GcdDensity.zetaTwo k : ℝ)) atTop (𝓝 (Real.pi^2/6)) := by
  have idx : Tendsto (fun k : ℕ => k+1) atTop atTop := tendsto_atTop.mpr (by
    intro b;exact eventually_atTop.mpr ⟨b,by intro n hn;omega⟩)
  simpa only [Function.comp_def,←zeta_eq] using hasSum_zeta_two.tendsto_sum_nat.comp idx

private theorem coefficient_limit :
    Tendsto (fun n => (TotientTail.coefficient n : ℝ)) atTop (𝓝 (3/Real.pi^2)) := by
  simpa [TotientTail.coefficient] using
    (tendsto_const_nhds (x := (3 : ℝ))).div (gregory.pow 2) (pow_ne_zero _ Real.pi_ne_zero)

/-- The exact two-index identity required by the dependency-free count. -/
theorem classical_basel : GcdDensity.BaselInput := by
  intro δ hδ
  have hp : 0<(δ : ℝ) := by exact_mod_cast hδ
  have left := coefficient_limit.comp (tendsto_fst : Tendsto Prod.fst ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ))
    (atTop : Filter ℕ))
  have right := basel.comp (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)) (atTop : Filter ℕ))
  have both := left.mul right
  rw [show 3/Real.pi^2*(Real.pi^2/6)=(1/2 : ℝ) by field_simp;ring] at both
  have clos := (Metric.tendsto_nhds.mp both) (δ : ℝ) hp
  rw [prod_atTop_atTop_eq] at clos
  obtain ⟨⟨a,b⟩,h⟩ := eventually_atTop.mp clos
  refine ⟨max a b,?_⟩
  intro n hn k hk
  have t := h (n,k) ⟨by omega,by omega⟩
  change dist ((TotientTail.coefficient n : ℝ)*(GcdDensity.zetaTwo k : ℝ)) (1/2 : ℝ)<_ at t
  rw [Real.dist_eq,abs_lt] at t
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast;exact le_of_lt t.1
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast;exact le_of_lt t.2

/-- Uniform limit for actual grid four-subsets with no arithmetic assumption. -/
theorem geometric_limit_pi :
    TotientTail.UniformLimit TotientTail.normalizedCount PackingLaw.collinearConstant :=
  GcdDensity.geometric_limit_of_basel classical_basel

/-- Along every ordinary sublinear cutoff sequence, the normalized count of
actual unordered collinear four-sets converges to the stated real number. -/
theorem geometric_count_real_limit (R : ℕ→ℕ) (hr : Tendsto R atTop atTop)
    (hsmall : Tendsto (fun n : ℕ => (R n : ℝ)/(n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (TotientTail.normalizedCount (R n) n : ℝ)) atTop
      (𝓝 (7/(10*Real.pi^2))) := by
  have mult (M : ℕ) : ∀ᶠ n : ℕ in atTop, M*R n≤n := by
    have hi := (tendsto_order.mp hsmall).2 (1/((M : ℝ)+1)) (by positivity)
    filter_upwards [hi,eventually_ge_atTop 1] with n hn hpos
    have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have b := (div_lt_div_iff₀ np (show 0<(M : ℝ)+1 by positivity)).mp hn
    have nn : (0 : ℝ)≤R n := by positivity
    exact_mod_cast (show (M : ℝ)*(R n : ℝ)≤(n : ℝ) by nlinarith)
  have delta : Tendsto (fun n => (TotientTail.normalizedCount (R n) n : ℝ)-
      (PackingLaw.collinearConstant n : ℝ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt ep
    obtain ⟨N,M,_,_,h⟩ := geometric_limit_pi (j+1) (by omega)
    filter_upwards [hr.eventually_ge_atTop N,mult M] with n hn hmn
    obtain ⟨l,u⟩ := h (R n) hn n hmn
    have L := (Rat.cast_le (K := ℝ)).mpr l
    have U := (Rat.cast_le (K := ℝ)).mpr u
    push_cast at L U
    have jp : (0 : ℝ)<(j : ℝ)+1 := by positivity
    have J := (div_lt_iff₀ jp).mp hj
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor
    · apply (mul_lt_mul_iff_right₀ jp).mp;linarith
    · apply (mul_lt_mul_iff_right₀ jp).mp;linarith
  have constant : Tendsto (fun n => (PackingLaw.collinearConstant n : ℝ)) atTop
      (𝓝 (7/(10*Real.pi^2))) := by
    simpa [PackingLaw.collinearConstant] using
      (tendsto_const_nhds (x := (7 : ℝ))).div ((gregory.pow 2).const_mul 10)
        (show (10 : ℝ)*Real.pi^2 ≠ 0 by positivity)
  simpa only [sub_add_cancel,zero_add] using delta.add constant

end NoFourCircle.ClassicalConstants
