import NoFourOnACircleV3_3_HostRelativeLimits

/-! # The relative limits under the manuscript's standard little-o hypotheses -/
namespace NoFourCircle.PaperStatements
open Filter Asymptotics
open scoped Topology
noncomputable section

private theorem nat_small_of_little_o (a b : ℕ→ℕ)
    (h : (fun n : ℕ=>(a n:ℝ)) =o[atTop] (fun n=>(b n:ℝ))) :
    ∀k : ℕ,∃N : ℕ,∀n≥N,k*a n≤b n := by
  intro k
  have bound:=(isLittleO_iff_nat_mul_le.mp h) k
  have all : ∀ᶠ n : ℕ in atTop,k*a n≤b n := by
    filter_upwards [bound] with n hn
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (a n)),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (b n))] at hn
    exact_mod_cast hn
  exact eventually_atTop.mp all

private theorem nat_log_large_of_little_o (u t : ℕ→ℕ)
    (h : (fun n : ℕ=>(u n:ℝ)/Real.log n) =o[atTop] (fun n=>(t n:ℝ))) :
    ∀k : ℕ,∃N : ℕ,∀n≥N,k*u n≤t n*logScale n := by
  intro k
  have l2 : 0<Real.log 2:=Real.log_pos (by norm_num)
  let c : ℝ:=1/(2*((k:ℝ)+1)*Real.log 2)
  have cp : 0<c:=by dsimp [c];positivity
  have all : ∀ᶠ n : ℕ in atTop,k*u n≤t n*logScale n := by
    filter_upwards [h.bound cp,eventually_ge_atTop (2:ℕ)] with n bound large
    have logs:=log_scale_comparison large
    simp only [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) logs.1.le),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (t n))] at bound
    have base : (u n:ℝ)≤c*(t n:ℝ)*Real.log n:=(div_le_iff₀ logs.1).mp bound
    have cost : (u n:ℝ)≤(t n:ℝ)*(logScale n:ℝ)/((k:ℝ)+1) := by
      apply base.trans
      calc
        _ ≤ c*(t n:ℝ)*(2*(logScale n:ℝ)*Real.log 2):=mul_le_mul_of_nonneg_left logs.2 (mul_nonneg cp.le (Nat.cast_nonneg _))
        _ = _:=by dsimp [c];field_simp
    have prod : ((k:ℝ)+1)*(u n:ℝ)≤(t n:ℝ)*(logScale n:ℝ):=by
      have q:=(le_div_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+1)).mp cost
      nlinarith only [q]
    have final : (k:ℝ)*(u n:ℝ)≤(t n:ℝ)*(logScale n:ℝ):=by
      nlinarith only [prod,Nat.cast_nonneg (α:=ℝ) (u n)]
    exact_mod_cast final
  exact eventually_atTop.mp all

/-- Corollary 8.3 with exactly t=o(n) and n/log n=o(t). -/
theorem empty_rows_little_o_limit (t : ℕ→ℕ)
    (small : (fun n : ℕ=>(t n:ℝ)) =o[atTop] (fun n=>(n:ℝ)))
    (large : (fun n : ℕ=>(n:ℝ)/Real.log n) =o[atTop] (fun n=>(t n:ℝ))) :
    Tendsto (fun n : ℕ=>(5*(n:ℝ)/2-(E n (t n):ℝ))/(t n:ℝ)) atTop (𝓝 (3/2:ℝ)) :=
  empty_rows_relative_limit t (nat_small_of_little_o t id small) (nat_log_large_of_little_o id t large)

/-- Prescribed empty rows have the same relative limit for every sequence of row choices. -/
theorem prescribed_empty_rows_little_o_limit (t : ℕ→ℕ) (B : ℕ→List GridPoint)
    (small : (fun n : ℕ=>(t n:ℝ)) =o[atTop] (fun n=>(n:ℝ)))
    (large : (fun n : ℕ=>(n:ℝ)/Real.log n) =o[atTop] (fun n=>(t n:ℝ)))
    (hosts : ∀ᶠ n : ℕ in atTop,PrescribedRowHost n (t n) (B n)) :
    Tendsto (fun n : ℕ=>(5*(n:ℝ)/2-(hostMaximum (B n):ℝ))/(t n:ℝ)) atTop (𝓝 (3/2:ℝ)) :=
  prescribed_empty_rows_relative_limit t B (nat_small_of_little_o t id small) (nat_log_large_of_little_o id t large) hosts

/-- Theorem 8.4 with exactly s=o(n²) and n²/log n=o(s). -/
theorem forbidden_sites_little_o_limit (s : ℕ→ℕ)
    (small : (fun n : ℕ=>(s n:ℝ)) =o[atTop] (fun n=>(n:ℝ)^2))
    (large : (fun n : ℕ=>(n:ℝ)^2/Real.log n) =o[atTop] (fun n=>(s n:ℝ))) :
    Tendsto (fun n : ℕ=>(5*(n:ℝ)/2-(G n (s n):ℝ))/(3*(s n:ℝ)/(2*n))) atTop (𝓝 (1:ℝ)) := by
  apply forbidden_sites_relative_limit s
  · apply nat_small_of_little_o s (fun n=>n*n)
    simpa only [Nat.cast_mul,pow_two] using small
  · apply nat_log_large_of_little_o (fun n=>n*n) s
    simpa only [Nat.cast_mul,pow_two] using large

end
end NoFourCircle.PaperStatements
