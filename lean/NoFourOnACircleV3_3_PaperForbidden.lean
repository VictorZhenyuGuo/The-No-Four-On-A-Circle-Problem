import NoFourOnACircleV3_3_PaperTheorems

/-! # Natural-log versions of the arbitrary forbidden-site estimates -/
namespace NoFourCircle.PaperStatements
open Filter
noncomputable section

/-- The floor in the base-two logarithm changes the rate by a fixed factor. -/
theorem log_scale_comparison {n : ℕ} (hn : 2≤n) :
    0<Real.log n ∧ Real.log n≤2*(logScale n:ℝ)*Real.log 2 := by
  have lp : 0<Real.log 2:=Real.log_pos (by norm_num)
  have one : (1:ℝ)≤logScale n:=by
    exact_mod_cast ((Nat.le_log2 (show n≠0 by omega)).2 (by simpa using hn) : 1≤n.log2)
  have eq : ⌊Real.logb 2 n⌋₊=logScale n:=by
    simpa [logScale,Nat.log2_eq_log_two] using Real.natFloor_logb_natCast 2 n
  have inc:=Nat.lt_floor_add_one (Real.logb 2 n)
  rw [eq,Real.logb,div_lt_iff₀ lp] at inc
  refine ⟨Real.log_pos (by exact_mod_cast (show 1<n by omega)),?_⟩
  exact inc.le.trans (mul_le_mul_of_nonneg_right (by linarith only [one]) lp.le)

theorem real_log_error {n : ℕ} (hn : 2≤n) {x b : ℝ}
    (xp : 0≤x) (bound : x*(logScale n:ℝ)≤b) :
    x≤2*b*Real.log 2/Real.log n := by
  obtain ⟨lp,le⟩:=log_scale_comparison hn
  apply (le_div_iff₀ lp).mpr
  have scale:=mul_le_mul_of_nonneg_left le xp
  have pay:=mul_le_mul_of_nonneg_right bound (show 0≤2*Real.log 2 by positivity [Real.log_pos (by norm_num : (1:ℝ)<2)])
  nlinarith only [scale,pay]

/-- Theorem 8.4: one natural-log constant works for every forbidden cardinality. -/
theorem forbidden_sites_natural_rate : ∃C : ℝ,0<C ∧ ∃N : ℕ,∀n≥N,∀s≤n*n,
    0≤(maskUpper n s:ℝ)-(G n s:ℝ) ∧
      (maskUpper n s:ℝ)-(G n s:ℝ)≤C*n/Real.log n := by
  obtain ⟨C,N,rate⟩:=forbidden_sites_rate
  have lp : 0<Real.log 2:=Real.log_pos (by norm_num)
  refine ⟨2*((C:ℝ)+1)*Real.log 2,by positivity,max N 2,?_⟩
  intro n hn s hs
  obtain ⟨up,cost⟩:=rate n ((le_max_left N 2).trans hn) s hs
  have upper : (G n s:ℝ)≤maskUpper n s:=by exact_mod_cast up
  have raw : ((maskUpper n s:ℝ)-(G n s:ℝ))*(logScale n:ℝ)≤(C:ℝ)*n:=by
    exact_mod_cast cost
  have n2 : 2≤n:=(le_max_right N 2).trans hn
  refine ⟨sub_nonneg.mpr upper,(real_log_error n2 (sub_nonneg.mpr upper) raw).trans ?_⟩
  apply div_le_div_of_nonneg_right _ (log_scale_comparison n2).1.le
  nlinarith only [mul_nonneg (Nat.cast_nonneg n) lp.le]

/-- The high-density branch with its real, unrounded leading term. -/
theorem forbidden_sites_high_density_rate : ∃C : ℝ,0<C ∧ ∃N : ℕ,∀n≥N,∀s,3*s≤n*n→
    0≤5*(n:ℝ)/2-3*(s:ℝ)/(2*n)-(G n s:ℝ) ∧
      5*(n:ℝ)/2-3*(s:ℝ)/(2*n)-(G n s:ℝ)≤C*n/Real.log n := by
  obtain ⟨C,N,rate⟩:=high_density_forbidden_sites
  have lp : 0<Real.log 2:=Real.log_pos (by norm_num)
  refine ⟨((C:ℝ)+1)*Real.log 2,by positivity,max N 2,?_⟩
  intro n hn s hs
  have n2 : 2≤n:=(le_max_right N 2).trans hn
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  obtain ⟨up,cost⟩:=rate n ((le_max_left N 2).trans hn) s hs
  let d : ℝ:=5*(n:ℝ)^2-(2*(n:ℝ)*(G n s:ℝ)+3*s)
  have dp : 0≤d:=by
    have lifted : 2*(n:ℝ)*(G n s:ℝ)+3*s≤5*((n:ℝ)*n):=by exact_mod_cast up
    dsimp [d];nlinarith only [lifted]
  have raw : d*(logScale n:ℝ)≤(C:ℝ)*(n:ℝ)^2:=by
    have lifted:=(Nat.cast_le (α:=ℝ)).mpr cost
    rw [Nat.cast_mul,Nat.cast_sub up] at lifted
    push_cast at lifted
    convert lifted using 1 <;> ring
  have estimate:=real_log_error n2 dp raw
  have eq : 5*(n:ℝ)/2-3*(s:ℝ)/(2*n)-(G n s:ℝ)=d/(2*n):=by dsimp [d];field_simp;ring
  rw [eq]
  refine ⟨div_nonneg dp (by positivity),?_⟩
  apply (div_le_div_of_nonneg_right estimate (by positivity : (0:ℝ)≤2*n)).trans
  have ln:=(log_scale_comparison n2).1
  apply (div_le_iff₀ (by positivity : (0:ℝ)<2*n)).mpr
  apply (div_le_iff₀ ln).mpr
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (n:ℝ)) lp.le]

end
end NoFourCircle.PaperStatements
