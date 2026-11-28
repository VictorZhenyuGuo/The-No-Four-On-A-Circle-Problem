import NoFourOnACircleV3_1
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Real-valued form of the square theorem

The proof input for the lower bound is an explicit argument. The floor in
the unconditional upper bound is exact. -/

namespace NoFourCircle.SquareAsymptotics
open Filter
open scoped Topology

theorem exact_upper {n : ℕ} (h : 2 ≤ n) : F n ≤ (5*n-3)/2 := by
  have := thiele_upper h
  omega

/-- Unfold the integer epsilon statement as an ordinary limit in the reals. -/
theorem tendsto_of_leading (leading : SquareLeadingTerm) :
    Tendsto (fun n : ℕ => (F n : ℝ)/n) atTop (𝓝 (5/2 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt ep
  obtain ⟨N,NP,est⟩ := leading (k+1) (by omega)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨h1,h2⟩ := est n hn
  have np : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have a : 2*(F n : ℝ)≤5*(n : ℝ) := by exact_mod_cast h1
  have b : ((k : ℝ)+1)*(5*(n : ℝ)-2*(F n : ℝ))≤n := by
    have b' := Nat.cast_le (α := ℝ).mpr h2
    push_cast [Nat.cast_sub h1] at b'
    linarith
  have kp : 0<(k : ℝ)+1 := by positivity
  have epsk := (div_lt_iff₀ kp).mp hk
  rw [Real.dist_eq,abs_lt]
  constructor
  · have e := mul_lt_mul_of_pos_right epsk np
    have wanted : (5*(n : ℝ)-2*(F n : ℝ))*((k : ℝ)+1) <
        (2*ε*(n : ℝ))*((k : ℝ)+1) := by nlinarith [mul_pos ep np]
    have := (mul_lt_mul_iff_left₀ kp).mp wanted
    have q : 5/2-ε < (F n : ℝ)/n := (lt_div_iff₀ np).2 (by linarith)
    linarith
  · have quot := (div_le_iff₀ np).2 (show (F n : ℝ)≤5/2*n by linarith)
    linarith

/-- The lower bound in Theorem 1.1 with the natural logarithm, a real
constant, and its stated floor-valued upper bound. -/
theorem paper_rate_of_moments (input : SquareMomentInput) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop,
      5*(n : ℝ)/2 - C*n/Real.log n ≤ F n ∧ F n ≤ (5*n-3)/2 := by
  obtain ⟨A,N,bound⟩ := square_main_of_moments input
  refine ⟨(A : ℝ)*Real.log 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 N)] with n hn
  obtain ⟨_,low⟩ := bound n (by omega)
  have n2 : 2≤n := by omega
  refine ⟨?_,exact_upper n2⟩
  have raw := Nat.cast_le (α := ℝ).mpr low
  push_cast at raw
  have nonneg : 0≤5*(n : ℝ)-2*(F n : ℝ) := by
    have r := thiele_upper n2
    exact sub_nonneg.mpr (by exact_mod_cast (show 2*F n≤5*n by omega))
  have L : (1 : ℝ)≤logScale n := by
    exact_mod_cast ((Nat.le_log2 (show n≠0 by omega)).2 (by simpa using n2) : 1≤n.log2)
  have ln : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have floorEq : ⌊Real.logb 2 n⌋₊=logScale n := by
    simpa [logScale,Nat.log2_eq_log_two] using Real.natFloor_logb_natCast 2 n
  have inc := Nat.lt_floor_add_one (Real.logb 2 n)
  rw [floorEq,Real.logb,div_lt_iff₀ l2] at inc
  have dlog : Real.log n ≤ (2*(logScale n : ℝ))*Real.log 2 := by
    calc
      _ ≤ ((logScale n : ℝ)+1)*Real.log 2 := inc.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) l2.le
  have d := mul_le_mul_of_nonneg_left dlog nonneg
  have raw' : (5*(n : ℝ)-2*(F n : ℝ))*(logScale n : ℝ)≤(A : ℝ)*n := by linarith
  have g := mul_le_mul_of_nonneg_right raw' l2.le
  rw [sub_le_comm,le_div_iff₀ ln]
  nlinarith

theorem paper_limit_of_moments (input : SquareMomentInput) :
    Tendsto (fun n : ℕ => (F n : ℝ)/n) atTop (𝓝 (5/2 : ℝ)) :=
  tendsto_of_leading (square_leading_of_moments input)

/-- The two expected-value inequalities alone have the full logical
strength of the lower bound: a one-outcome experiment on a largest
admissible set proves the reverse implication. -/
theorem moments_iff_lower : SquareMomentInput ↔ SquareLowerRate := by
  constructor
  · intro h
    obtain ⟨C,N,hn⟩ := square_main_of_moments h
    exact ⟨C,N,fun n b => (hn n b).2⟩
  · rintro ⟨C,N,hn⟩
    refine ⟨C,0,N,?_⟩
    intro n b
    let X := hostWinner (squarePoints n)
    obtain ⟨sub,ok,sz⟩ := hostWinner_spec (squarePoints n)
    let trial : Alteration.Trial := ⟨X,[],1⟩
    have cover : Alteration.CoversForbidden X [] := by
      intro p hp q hq r hr s hs bad
      exact (ok.2 p hp q hq r hr s hs bad).elim
    let exp : Alteration.FiniteExperiment (squarePoints n) := {
      trials := [trial]
      nonnegative := by simp [trial]
      normalized := by simp [trial]
      inHost := by simpa [trial,X] using sub
      distinct := by simpa [trial,X] using ok.1
      cover := by simpa [trial] using cover }
    refine ⟨exp,?_,?_⟩
    · have size : X.length=F n := sz
      simpa [exp,Alteration.expectedSize,trial,size] using
        (show 5*(n : ℚ)*logScale n≤2*(F n : ℚ)*logScale n+(C : ℚ)*n by
          exact_mod_cast hn n b)
    · simp [exp,Alteration.expectedObstructions,trial]

end NoFourCircle.SquareAsymptotics
