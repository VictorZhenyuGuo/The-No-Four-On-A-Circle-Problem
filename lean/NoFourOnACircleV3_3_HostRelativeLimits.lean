import NoFourOnACircleV3_3_HostAspectLimit
import NoFourOnACircleV3_3_PaperForbidden

/-! # Literal real relative-deficit limits from the quantitative integer estimates -/
namespace NoFourCircle.PaperStatements
open Filter
open scoped Topology
noncomputable section

private theorem nat_relative_zero (d t : ℕ→ℕ)
    (positive : ∀ᶠ n : ℕ in atTop,0<t n)
    (small : ∀k : ℕ,∃N : ℕ,∀n≥N,k*d n≤t n) :
    Tendsto (fun n : ℕ=>(d n:ℝ)/(t n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε ep
  obtain ⟨k,hk⟩:=exists_nat_gt (1/ε)
  have kp : (0:ℝ)<k:=(by positivity : (0:ℝ)<1/ε).trans hk
  have inv : 1/(k:ℝ)<ε:=by
    apply (div_lt_iff₀ kp).mpr
    have z:=(div_lt_iff₀ ep).mp hk
    nlinarith only [z]
  obtain ⟨N,cap⟩:=small k
  obtain ⟨M,pos⟩:=eventually_atTop.mp positive
  refine ⟨max N M,?_⟩
  intro n hn
  have tp : (0:ℝ)<t n:=by exact_mod_cast pos n ((le_max_right N M).trans hn)
  have bound : (d n:ℝ)/(t n:ℝ)≤1/(k:ℝ):=by
    apply (div_le_div_iff₀ tp kp).mpr
    have q : (k:ℝ)*(d n:ℝ)≤t n:=by exact_mod_cast cap n ((le_max_left N M).trans hn)
    nlinarith only [q]
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) tp.le)] using bound.trans_lt inv

private theorem row_scale_positive (t : ℕ→ℕ)
    (large : ∀k : ℕ,∃N : ℕ,∀n≥N,k*n≤t n*logScale n) :
    ∀ᶠ n : ℕ in atTop,0<t n := by
  obtain ⟨N,all⟩:=large 1
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n hn pos
  have h:=all n hn
  by_contra zero
  have z:t n=0:=by omega
  rw [z,zero_mul,one_mul] at h
  omega

private theorem row_relative_limit (v t : ℕ→ℕ)
    (positive : ∀ᶠ n : ℕ in atTop,0<t n)
    (bound : ∀k : ℕ,∃N : ℕ,∀n≥N,
      2*v n+3*t n≤5*n ∧ k*(5*n-(2*v n+3*t n))≤t n) :
    Tendsto (fun n : ℕ=>(5*(n:ℝ)/2-(v n:ℝ))/(t n:ℝ)) atTop (𝓝 (3/2:ℝ)) := by
  let d (n : ℕ):=5*n-(2*v n+3*t n)
  have zero:=nat_relative_zero d t positive (fun k=>by obtain ⟨N,h⟩:=bound k;exact ⟨N,fun n hn=>(h n hn).2⟩)
  have result : Tendsto (fun n : ℕ=>(3/2:ℝ)+(d n:ℝ)/(t n:ℝ)/2) atTop (𝓝 ((3/2:ℝ)+0/2)):=tendsto_const_nhds.add (zero.div_const 2)
  simp only [zero_div,add_zero] at result
  apply result.congr'
  obtain ⟨N,cap⟩:=bound 1
  filter_upwards [positive,eventually_ge_atTop N] with n tp hn
  have tne : (t n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt tp)
  have dc : (d n:ℝ)=5*(n:ℝ)-(2*(v n:ℝ)+3*(t n:ℝ)) := by
    dsimp only [d]
    rw [Nat.cast_sub (cap n hn).1]
    push_cast
    rfl
  rw [dc]
  field_simp
  ring

/-- Corollary 8.3 as a real ratio limit, using the core quantified
little-o hypotheses for t=o(n) and n/log n=o(t). -/
theorem empty_rows_relative_limit (t : ℕ→ℕ)
    (small : ∀k : ℕ,∃N : ℕ,∀n≥N,k*t n≤n)
    (large : ∀k : ℕ,∃N : ℕ,∀n≥N,k*n≤t n*logScale n) :
    Tendsto (fun n : ℕ=>(5*(n:ℝ)/2-(E n (t n):ℝ))/(t n:ℝ)) atTop (𝓝 (3/2:ℝ)) := by
  apply row_relative_limit (fun n=>E n (t n)) t (row_scale_positive t large)
  intro k
  obtain ⟨N,h⟩:=empty_rows t small large k
  exact ⟨N,fun n hn=>(h n hn).1⟩

/-- The same real ratio limit holds for any sequence of prescribed row choices. -/
theorem prescribed_empty_rows_relative_limit (t : ℕ→ℕ) (B : ℕ→List GridPoint)
    (small : ∀k : ℕ,∃N : ℕ,∀n≥N,k*t n≤n)
    (large : ∀k : ℕ,∃N : ℕ,∀n≥N,k*n≤t n*logScale n)
    (hosts : ∀ᶠ n : ℕ in atTop,PrescribedRowHost n (t n) (B n)) :
    Tendsto (fun n : ℕ=>(5*(n:ℝ)/2-(hostMaximum (B n):ℝ))/(t n:ℝ)) atTop (𝓝 (3/2:ℝ)) := by
  apply row_relative_limit (fun n=>hostMaximum (B n)) t (row_scale_positive t large)
  intro k
  obtain ⟨N,h⟩:=empty_rows t small large k
  obtain ⟨M,g⟩:=eventually_atTop.mp hosts
  exact ⟨max N M,fun n hn=>(h n ((le_max_left N M).trans hn)).2 (B n) (g n ((le_max_right N M).trans hn))⟩

/-- The final equivalence in Theorem 8.4 is the literal ratio limit 1. -/
theorem forbidden_sites_relative_limit (s : ℕ→ℕ)
    (small : ∀j : ℕ,∃N : ℕ,∀n≥N,j*s n≤n*n)
    (large : ∀j : ℕ,∃N : ℕ,∀n≥N,j*(n*n)≤s n*logScale n) :
    Tendsto (fun n : ℕ=>(5*(n:ℝ)/2-(G n (s n):ℝ))/(3*(s n:ℝ)/(2*n))) atTop (𝓝 (1:ℝ)) := by
  let d (n : ℕ):=(5*(n*n)-2*n*G n (s n))-3*s n
  have law:=forbidden_sites_deficit s small large
  obtain ⟨N,cap⟩:=law 1
  have positive : ∀ᶠ n : ℕ in atTop,0<s n:=by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (cap n hn).1
  have zero:=nat_relative_zero d s positive (fun k=>by obtain ⟨M,h⟩:=law k;exact ⟨M,fun n hn=>(h n hn).2.2⟩)
  have result : Tendsto (fun n : ℕ=>(1:ℝ)+(d n:ℝ)/(s n:ℝ)/3) atTop (𝓝 ((1:ℝ)+0/3)):=tendsto_const_nhds.add (zero.div_const 3)
  simp only [zero_div,add_zero] at result
  apply result.congr'
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n hn np
  have h:=cap n hn
  have sn : (s n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt h.1)
  have nn : (n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have full : 2*n*G n (s n)≤5*(n*n):=by omega
  have dc : (d n:ℝ)=5*((n:ℝ)*n)-2*n*(G n (s n):ℝ)-3*(s n:ℝ) := by
    dsimp only [d]
    rw [Nat.cast_sub h.2.1,Nat.cast_sub full]
    push_cast
    rfl
  rw [dc]
  field_simp
  ring

end
end NoFourCircle.PaperStatements
