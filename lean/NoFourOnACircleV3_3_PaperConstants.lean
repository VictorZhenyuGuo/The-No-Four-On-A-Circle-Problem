import NoFourOnACircleV3_2_PaperScale
import NoFourOnACircleV3_1_Basel
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exact links between the dependency-free rational constants and the real
constants in the manuscript. No counting or probabilistic input is assumed. -/
namespace NoFourCircle.PaperConstants
open Filter Finset
open scoped Topology

/-- The internal recursive factorial agrees with the standard factorial. -/
theorem expPartial_succ (k j : ℕ) :
    PackingLaw.expPartial k (j+1) = PackingLaw.expPartial k j +
      (k : ℚ)^(j+1) / (Nat.factorial (j+1) : ℚ) := by
  rw [PackingLaw.expPartial]
  congr 2
  apply congrArg (fun m : ℕ => (m : ℚ))
  generalize j + 1 = m
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun t : ℕ => (m+1)*t) ih

theorem expPartial_real (k j : ℕ) :
    (PackingLaw.expPartial k j : ℝ) =
      ∑ i ∈ range (j+1), (k : ℝ)^i / (i.factorial : ℝ) := by
  induction j with
  | zero => simp [PackingLaw.expPartial]
  | succ j ih =>
    rw [expPartial_succ, Rat.cast_add, ih, sum_range_succ (n := j+1)]
    push_cast
    rfl

theorem expPartial_tendsto (k : ℕ) :
    Tendsto (fun j => (PackingLaw.expPartial k j : ℝ)) atTop (𝓝 (Real.exp k)) := by
  have hs : HasSum (fun i : ℕ => (k : ℝ)^i / (i.factorial : ℝ)) (Real.exp k) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ℝ (k : ℝ)
  have idx : Tendsto (fun j : ℕ => j+1) atTop atTop := tendsto_atTop.mpr (by
    intro b
    exact eventually_atTop.mpr ⟨b, by intro j hj; omega⟩)
  simpa only [Function.comp_def, ←expPartial_real] using hs.tendsto_sum_nat.comp idx

/-- The rational partial-sum condition means exactly the real exponential bound. -/
theorem all_expPartial_le_iff (k n : ℕ) :
    (∀ j, PackingLaw.expPartial k j ≤ (n : ℚ)) ↔ Real.exp k ≤ (n : ℝ) := by
  constructor
  · intro h
    apply le_of_tendsto' (expPartial_tendsto k)
    intro j
    exact_mod_cast h j
  · intro h j
    have hp := (Real.sum_le_exp_of_nonneg (show 0 ≤ (k : ℝ) by positivity) (j+1)).trans h
    rw [←expPartial_real] at hp
    exact_mod_cast hp

/-- The actual natural-logarithm floor satisfies the exact cutoff specification. -/
theorem actual_paper_cutoff : PackingLaw.PaperCutoff PaperScale.R := by
  intro n hn
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have lo : (PaperScale.R n : ℝ) ≤ Real.log (n : ℝ)/100000 :=
    Nat.floor_le (by positivity)
  have hi : Real.log (n : ℝ)/100000 < (PaperScale.R n : ℝ)+1 := Nat.lt_floor_add_one _
  rw [all_expPartial_le_iff, all_expPartial_le_iff]
  constructor
  · apply (Real.le_log_iff_exp_le np).mp
    push_cast
    linarith
  · intro h
    have h' := (Real.le_log_iff_exp_le np).mpr h
    push_cast at h'
    linarith

/-- The cutoff diverges, as required by the exact geometric shell asymptotics. -/
theorem rank_tendsto : Tendsto PaperScale.R atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have h := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (100000*(b : ℝ))
  filter_upwards [h] with n hn
  apply Nat.le_floor
  dsimp only [Function.comp_def] at hn
  linarith

/-- The cutoff is sublinear. -/
theorem rank_div_tendsto :
    Tendsto (fun n : ℕ => (PaperScale.R n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have upper : ∀ n : ℕ, (PaperScale.R n : ℝ)/(n : ℝ) ≤ Real.log (n : ℝ)/(n : ℝ)/100000 := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    have np : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have lp : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn))
    have lo : (PaperScale.R n : ℝ) ≤ Real.log (n : ℝ)/100000 := Nat.floor_le (by positivity)
    calc
      _ ≤ (Real.log (n : ℝ)/100000)/(n : ℝ) := div_le_div_of_nonneg_right lo np.le
      _ = _ := by ring
  exact squeeze_zero (by intro n; positivity) upper (by simpa using hlog.div_const 100000)

/-- Explicit identification of the paired Gregory sums used by the core. -/
theorem pi_pairs (k : ℕ) :
    (PackingLaw.piPartial k : ℝ) =
      4 * ∑ i ∈ range (2*k), (-1 : ℝ)^i / (2*i+1) := by
  induction k with
  | zero => simp [PackingLaw.piPartial]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega, sum_range_succ, sum_range_succ]
    have e : (-1 : ℝ)^(2*k)=1 := by rw [pow_mul]; norm_num
    have o : (-1 : ℝ)^(2*k+1)= -1 := by rw [pow_succ,e]; norm_num
    rw [PackingLaw.piPartial, Rat.cast_add, ih, e, o]
    push_cast
    ring_nf

theorem piPartial_tendsto :
    Tendsto (fun n => (PackingLaw.piPartial (n+1) : ℝ)) atTop (𝓝 Real.pi) := by
  have idx : Tendsto (fun n : ℕ => 2*(n+1)) atTop atTop := tendsto_atTop.mpr (by
    intro b
    exact eventually_atTop.mpr ⟨b, by intro n hn; omega⟩)
  have h := (Real.tendsto_sum_pi_div_four.comp idx).const_mul 4
  simpa only [Function.comp_def, ←pi_pairs, show 4*(Real.pi/4)=Real.pi by ring] using h

theorem collinearConstant_tendsto :
    Tendsto (fun n => (PackingLaw.collinearConstant n : ℝ)) atTop
      (𝓝 (7/(10*Real.pi^2))) := by
  simpa [PackingLaw.collinearConstant] using
    (tendsto_const_nhds (x := (7 : ℝ))).div ((piPartial_tendsto.pow 2).const_mul 10)
      (show (10 : ℝ)*Real.pi^2 ≠ 0 by positivity)

/-- The paper's actual cutoff gives the stated real geometric counting constant. -/
theorem actual_geometric_count_limit :
    Tendsto (fun n => (TotientTail.normalizedCount (PaperScale.R n) n : ℝ)) atTop
      (𝓝 (7/(10*Real.pi^2))) :=
  ClassicalConstants.geometric_count_real_limit PaperScale.R rank_tendsto rank_div_tendsto

end NoFourCircle.PaperConstants
