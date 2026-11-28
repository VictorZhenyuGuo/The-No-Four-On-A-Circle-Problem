import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real-valued finite martingale certificate stated in Appendix A.
The probability tree has arbitrary finite branching and real branch weights
and increments. Thus this statement does not impose rationality assumptions
on the martingale; the rational sampler remains covered by its original,
independent polynomial certificate. -/
namespace NoFourCircle.RealFiniteFreedman
noncomputable section
open Finset

inductive Tree where
  | leaf
  | node (n : ℕ) (p jump : Fin n → ℝ) (children : Fin n → Tree)

def variance {n : ℕ} (p jump : Fin n → ℝ) : ℝ := ∑ i, p i * (jump i)^2

/-- Mean-zero increments, normalized conditional probabilities and a common
absolute jump bound, at every node of the finite exposure. -/
def Valid (L : ℝ) : Tree → Prop
  | .leaf => True
  | .node _ p y ts => (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∑ i, p i * y i) = 0 ∧ (∀ i, |y i| ≤ L) ∧ ∀ i, Valid L (ts i)

/-- The sum of predictable conditional variances is bounded on every path. -/
def VarianceWithin : Tree → ℝ → Prop
  | .leaf, V => 0 ≤ V
  | .node _ p y ts, V => ∀ i, VarianceWithin (ts i) (V - variance p y)

def expectation (f : ℝ → ℝ) : Tree → ℝ → ℝ
  | .leaf, z => f z
  | .node _ p y ts, z => ∑ i, p i * expectation f (ts i) (z + y i)

def tailProbability (t : Tree) (x : ℝ) : ℝ :=
  expectation (fun z => if x ≤ z then 1 else 0) t 0

private theorem log_two_bounds : 0 < Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · exact Real.log_pos (by norm_num)
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    exact h

private theorem exp_quadratic {u : ℝ} (h : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u^2 := by
  have bound := Real.exp_bound h (by decide : 0 < (2:ℕ))
  norm_num [Finset.sum_range_succ, sq_abs] at bound
  have upper := (abs_le.mp bound).2
  nlinarith [sq_nonneg u]

/-- The conditional exponential estimate used in the paper's proof. -/
theorem centered_exp_bound {n : ℕ} (p y : Fin n → ℝ) (s L : ℝ)
    (hp : ∀ i, 0 ≤ p i) (mass : (∑ i, p i) = 1)
    (center : (∑ i, p i * y i) = 0) (bound : ∀ i, |y i| ≤ L)
    (slope : 0 < s) (small : 2*s*L ≤ 1) :
    (∑ i, p i * Real.exp (Real.log 2 * s * y i)) ≤
      Real.exp (4 * Real.log 2 * s^2 * variance p y) := by
  obtain ⟨logpos,logle⟩ := log_two_bounds
  have localBound (i) : |Real.log 2 * s * y i| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos logpos, abs_of_pos slope]
    have a := mul_le_mul_of_nonneg_left (bound i) slope.le
    have b := mul_le_mul_of_nonneg_right logle (mul_nonneg slope.le (abs_nonneg (y i)))
    nlinarith only [small,a,b]
  have sumBound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (exp_quadratic (localBound i)) (hp i))
  have identity : (∑ i, p i * (1 + Real.log 2 * s * y i +
      (Real.log 2 * s * y i)^2)) =
      1 + (Real.log 2)^2 * s^2 * variance p y := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have mean : (∑ i, p i * (Real.log 2 * s * y i)) = 0 := by
      calc
        _ = (Real.log 2 * s) * ∑ i, p i * y i := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        _ = 0 := by rw [center,mul_zero]
    have square : (∑ i, p i * (Real.log 2 * s * y i)^2) =
        (Real.log 2)^2 * s^2 * variance p y := by
      rw [variance,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [mul_one,mass,mean,square,add_zero]
  have vnon : 0 ≤ variance p y := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  have coeff : (Real.log 2)^2 ≤ 4*Real.log 2 := by nlinarith only [logpos,logle]
  have scaled := mul_le_mul_of_nonneg_right coeff (mul_nonneg (sq_nonneg s) vnon)
  rw [identity] at sumBound
  have finalBound : 1+4*Real.log 2*s^2*variance p y ≤
      Real.exp (4*Real.log 2*s^2*variance p y) := by
    simpa only [add_comm] using Real.add_one_le_exp (4*Real.log 2*s^2*variance p y)
  exact sumBound.trans ((by nlinarith only [scaled] :
    1+(Real.log 2)^2*s^2*variance p y ≤ 1+4*Real.log 2*s^2*variance p y).trans finalBound)

private theorem expectation_mono (t : Tree) (L : ℝ) (valid : Valid L t)
    (f g : ℝ → ℝ) (h : ∀ z, f z ≤ g z) (z : ℝ) :
    expectation f t z ≤ expectation g t z := by
  induction t generalizing z with
  | leaf => exact h z
  | node n p y ts ih =>
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (ih i (valid.2.2.2.2 i) (z+y i)) (valid.1 i))

private theorem expectation_const_mul (t : Tree) (f : ℝ → ℝ) (c z : ℝ) :
    expectation (fun u => c * f u) t z = c * expectation f t z := by
  induction t generalizing z with
  | leaf => rfl
  | node n p y ts ih =>
    simp only [expectation,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Normalization of the actual finite-tree expectation, including unequal depths. -/
theorem expectation_of_const (t : Tree) (L c z : ℝ) (valid : Valid L t) :
    expectation (fun _ => c) t z = c := by
  induction t generalizing z with
  | leaf => rfl
  | node n p y ts ih =>
    change (∑ i, p i * expectation (fun _ => c) (ts i) (z+y i)) = c
    have eq : (∑ i, p i * expectation (fun _ => c) (ts i) (z+y i)) = ∑ i, p i*c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [ih i (z+y i) (valid.2.2.2.2 i)]
    rw [eq,←Finset.sum_mul,valid.2.1,one_mul]

/-- Nonnegative observables have nonnegative expectation under every valid tree. -/
theorem expectation_nonnegative (t : Tree) (L z : ℝ) (valid : Valid L t)
    (f : ℝ → ℝ) (nonnegative : ∀ u, 0 ≤ f u) : 0 ≤ expectation f t z := by
  have mono := expectation_mono t L valid (fun _ => 0) f nonnegative z
  rw [expectation_of_const t L 0 z valid] at mono
  exact mono

/-- The finite-tree tail functional is an ordinary probability. -/
theorem tail_probability_bounds (t : Tree) (L x : ℝ) (valid : Valid L t) :
    0 ≤ tailProbability t x ∧ tailProbability t x ≤ 1 := by
  constructor
  · exact expectation_nonnegative t L 0 valid _ (by intro u; split <;> norm_num)
  · have mono := expectation_mono t L valid (fun u => if x≤u then 1 else 0)
      (fun _ => 1) (by intro u; dsimp only; split <;> norm_num) 0
    rw [expectation_of_const t L 1 0 valid] at mono
    exact mono

/-- Exponential supermartingale bound, valid for fully adaptive finite trees. -/
theorem exponential_moment (t : Tree) (s L V z : ℝ)
    (slope : 0 < s) (small : 2*s*L ≤ 1)
    (valid : Valid L t) (within : VarianceWithin t V) :
    expectation (fun u => Real.exp (Real.log 2 * s * u)) t z ≤
      Real.exp (Real.log 2 * s * z + 4 * Real.log 2 * s^2 * V) := by
  let a := Real.log 2 * s
  let c := 4 * Real.log 2 * s^2
  have cnon : 0 ≤ c := by dsimp [c]; positivity
  change expectation (fun u => Real.exp (a*u)) t z ≤ Real.exp (a*z+c*V)
  induction t generalizing V z with
  | leaf =>
    exact Real.exp_le_exp.mpr (by change 0≤V at within; nlinarith only [mul_nonneg cnon within])
  | node n p y ts ih =>
    obtain ⟨hp,mass,center,bound,valid⟩ := valid
    have oneStep := centered_exp_bound p y s L hp mass center bound slope small
    change (∑ i, p i * Real.exp (a*y i)) ≤ Real.exp (c*variance p y) at oneStep
    calc
      _ ≤ ∑ i, p i * Real.exp (a*(z+y i)+c*(V-variance p y)) := by
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (ih i (V-variance p y) (z+y i) (valid i) (within i)) (hp i))
      _ = Real.exp (a*z+c*(V-variance p y)) * ∑ i, p i*Real.exp (a*y i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show a*(z+y i)+c*(V-variance p y)=(a*z+c*(V-variance p y))+a*y i by ring,
          Real.exp_add]
        ring
      _ ≤ Real.exp (a*z+c*(V-variance p y))*Real.exp (c*variance p y) :=
        mul_le_mul_of_nonneg_left oneStep (Real.exp_pos _).le
      _ = Real.exp (a*z+c*V) := by rw [←Real.exp_add]; congr 1; ring

/-- Appendix A, equations (dyadic-budget)--(dyadic-tail), for real-valued
finite probability trees. The terminal martingale starts at zero. -/
theorem finite_freedman (t : Tree) (s L V x : ℝ) (J K : ℕ)
    (slope : 0 < s) (small : 2*s*L ≤ 1)
    (valid : Valid L t) (within : VarianceWithin t V)
    (threshold : (J:ℝ) ≤ s*x) (budget : 4*s^2*V ≤ K) :
    (2:ℝ)^J * tailProbability t x ≤ (2:ℝ)^K := by
  obtain ⟨logpos,_⟩ := log_two_bounds
  have exponential (m : ℕ) : (2:ℝ)^m=Real.exp (Real.log 2 * (m:ℝ)) := by
    rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
  have markov := expectation_mono t L valid
    (fun z => (2:ℝ)^J * (if x≤z then 1 else 0))
    (fun z => Real.exp (Real.log 2*s*z)) (by
      intro z
      by_cases event : x≤z
      · simp only [if_pos event,mul_one,exponential]
        exact Real.exp_le_exp.mpr (by
          have first := mul_le_mul_of_nonneg_left threshold logpos.le
          have second := mul_le_mul_of_nonneg_left event (mul_nonneg logpos.le slope.le)
          nlinarith only [first,second])
      · simp only [if_neg event,mul_zero]
        exact (Real.exp_pos _).le) 0
  rw [expectation_const_mul] at markov
  have mgf := exponential_moment t s L V 0 slope small valid within
  have last : Real.exp (Real.log 2*s*0+4*Real.log 2*s^2*V) ≤ (2:ℝ)^K := by
    rw [exponential]
    exact Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left budget logpos.le
      nlinarith only [h])
  exact markov.trans (mgf.trans last)

end
end NoFourCircle.RealFiniteFreedman
