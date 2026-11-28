import NoFourOnACircleV3_3_TotientIdentification
import Mathlib.Analysis.PSeries

namespace NoFourCircle.TotientQuantitative
open Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def reciprocalSum (n : ℕ) : ℝ := ∑d∈Icc 1 n,1/(d:ℝ)

theorem reciprocalSum_le_log {n : ℕ} (np : 1≤n) :
    reciprocalSum n≤1+Real.log n := by
  induction n, np using Nat.le_induction with
  | base => simp [reciprocalSum]
  | succ n hn ih =>
    have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have q : (0:ℝ)<(n:ℝ)+1 := by positivity
    have l := Real.log_le_sub_one_of_pos (div_pos p q)
    rw [Real.log_div p.ne' q.ne'] at l
    have eq : (n:ℝ)/((n:ℝ)+1)-1= -(1/((n:ℝ)+1)) := by field_simp;ring
    rw [eq] at l
    rw [reciprocalSum,Finset.sum_Icc_succ_top (by omega)]
    push_cast
    change reciprocalSum n+1/((n:ℝ)+1)≤1+Real.log ((n:ℝ)+1)
    linarith only [ih,l]

def squarePartial (μ : ℕ→ℝ) (n : ℕ) : ℝ := ∑d∈Icc 1 n,μ d/(d:ℝ)^2

theorem squarePartial_succ (μ : ℕ→ℝ) (n : ℕ) :
    squarePartial μ (n+1)=squarePartial μ n+μ (n+1)/((n:ℝ)+1)^2 := by
  simp [squarePartial,Finset.sum_Icc_succ_top]

theorem reciprocal_square_step {n : ℕ} (np : 1≤n) :
    1/((n:ℝ)+1)^2≤1/(n:ℝ)-1/((n:ℝ)+1) := by
  have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have q : (0:ℝ)<(n:ℝ)+1 := by positivity
  calc
    _≤1/((n:ℝ)*((n:ℝ)+1)) := one_div_le_one_div_of_le (mul_pos p q) (by nlinarith only [p])
    _=_ := by field_simp;ring

theorem squarePartial_cauchy (μ : ℕ→ℝ) (bounded : ∀d,|μ d|≤1)
    {n m : ℕ} (np : 1≤n) (le : n≤m) :
    |squarePartial μ m-squarePartial μ n|≤1/(n:ℝ)-1/(m:ℝ) := by
  induction m, le using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [squarePartial_succ]
    have term : |μ (m+1)/((m:ℝ)+1)^2|≤1/((m:ℝ)+1)^2 := by
      rw [abs_div,abs_of_nonneg (sq_nonneg ((m:ℝ)+1))]
      exact div_le_div_of_nonneg_right (bounded _) (sq_nonneg _)
    have tri := abs_add_le (squarePartial μ m-squarePartial μ n) (μ (m+1)/((m:ℝ)+1)^2)
    have step := reciprocal_square_step (np.trans hm)
    push_cast
    have eq : squarePartial μ m+μ (m+1)/((m:ℝ)+1)^2-squarePartial μ n=
      (squarePartial μ m-squarePartial μ n)+μ (m+1)/((m:ℝ)+1)^2 := by ring
    rw [eq]
    linarith only [tri,term,ih,step]

theorem square_series_summable (μ : ℕ→ℝ) (bounded : ∀d,|μ d|≤1) :
    Summable (fun d : ℕ=>μ d/(d:ℝ)^2) := by
  apply Summable.of_norm_bounded (g:=fun d : ℕ=>1/(d:ℝ)^2)
    (Real.summable_one_div_nat_pow.mpr (by decide))
  intro d
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ))]
  exact div_le_div_of_nonneg_right (bounded _) (sq_nonneg _)

theorem squarePartial_range (μ : ℕ→ℝ) (n : ℕ) :
    squarePartial μ n=∑d∈range (n+1),μ d/(d:ℝ)^2 := by
  have eq : Icc 1 n=(range (n+1)).erase 0 := by
    ext k;simp only [mem_Icc,mem_erase,mem_range];omega
  have sum := Finset.sum_erase_add (range (n+1)) (fun d : ℕ=>μ d/(d:ℝ)^2) (by simp : 0∈range (n+1))
  simpa only [squarePartial,eq,Nat.cast_zero,zero_pow (by decide : 2≠0),div_zero,add_zero] using sum

theorem squarePartial_tendsto (μ : ℕ→ℝ) (bounded : ∀d,|μ d|≤1) :
    Tendsto (squarePartial μ) atTop (𝓝 (∑'d : ℕ,μ d/(d:ℝ)^2)) := by
  have h := (square_series_summable μ bounded).hasSum.tendsto_sum_nat
  have idx : Tendsto (fun n : ℕ=>n+1) atTop atTop := tendsto_atTop.mpr (by
    intro b;exact eventually_atTop.mpr ⟨b,by intro n hn;omega⟩)
  simpa only [Function.comp_def,←squarePartial_range] using h.comp idx

theorem square_series_tail (μ : ℕ→ℝ) (bounded : ∀d,|μ d|≤1)
    {n : ℕ} (np : 1≤n) :
    |(∑'d : ℕ,μ d/(d:ℝ)^2)-squarePartial μ n|≤1/(n:ℝ) := by
  have lim := ((squarePartial_tendsto μ bounded).sub_const (squarePartial μ n)).abs
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (squarePartial_cauchy μ bounded np hm).trans (sub_le_self _ (one_div_nonneg.mpr (Nat.cast_nonneg m)))

end
end NoFourCircle.TotientQuantitative
