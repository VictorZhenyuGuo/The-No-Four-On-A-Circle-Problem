import NoFourOnACircleV3_3_TotientAnalyticBounds

namespace NoFourCircle.TotientQuantitative
open Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem division_square_error (n d : ℕ) :
    |((n/d:ℕ):ℝ)^2-((n:ℝ)/(d:ℝ))^2|≤2*(n:ℝ)/(d:ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl|dp
  · simp
  let a : ℝ := (n/d:ℕ)
  let z : ℝ := (n:ℝ)/(d:ℝ)
  have az : 0≤a := Nat.cast_nonneg _
  have zz : 0≤z := by dsimp [z];positivity
  have lo : a≤z := Nat.cast_div_le
  have hi : z<a+1 := by
    have h := (Nat.div_lt_iff_lt_mul dp).mp (show n/d<n/d+1 by omega)
    have h' : (n:ℝ)<((n/d:ℕ)+1:ℕ)*(d:ℝ) := by exact_mod_cast h
    apply (div_lt_iff₀ (by exact_mod_cast dp : (0:ℝ)<d)).mpr
    dsimp [a]
    push_cast at h'
    exact h'
  have prod := mul_le_mul (show z-a≤1 by linarith) (show z+a≤2*z by linarith)
    (by positivity : 0≤z+a) (by norm_num : (0:ℝ)≤1)
  have sq := pow_le_pow_left₀ az lo 2
  change |a^2-z^2|≤2*(n:ℝ)/(d:ℝ)
  rw [mul_div_assoc]
  change |a^2-z^2|≤2*z
  rw [abs_of_nonpos (sub_nonpos.mpr sq)]
  nlinarith only [prod]

theorem summatory_partial_error (μ : ℕ→ℝ) (bounded : ∀d,|μ d|≤1)
    (identity : ∀n,1≤n→2*summatory n=1+∑d∈Icc 1 n,μ d*((n/d:ℕ):ℝ)^2)
    {n : ℕ} (np : 1≤n) :
    |summatory n-(n:ℝ)^2/2*squarePartial μ n|≤1/2+(n:ℝ)*reciprocalSum n := by
  have each d : |μ d*((n/d:ℕ):ℝ)^2-(n:ℝ)^2*(μ d/(d:ℝ)^2)|≤2*(n:ℝ)/(d:ℝ) := by
    have eq : μ d*((n/d:ℕ):ℝ)^2-(n:ℝ)^2*(μ d/(d:ℝ)^2)=
        μ d*(((n/d:ℕ):ℝ)^2-((n:ℝ)/(d:ℝ))^2) := by rw [div_pow];ring
    rw [eq,abs_mul]
    exact (mul_le_mul_of_nonneg_right (bounded _) (abs_nonneg _)).trans
      (by simpa using division_square_error n d)
  have sum := (Finset.abs_sum_le_sum_abs (s:=Icc 1 n)
    (f:=fun d=>μ d*((n/d:ℕ):ℝ)^2-(n:ℝ)^2*(μ d/(d:ℝ)^2))).trans
    (Finset.sum_le_sum (fun d _=>each d))
  have eq : (∑d∈Icc 1 n,(μ d*((n/d:ℕ):ℝ)^2-(n:ℝ)^2*(μ d/(d:ℝ)^2)))=
      2*summatory n-1-(n:ℝ)^2*squarePartial μ n := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←sub_eq_iff_eq_add.mpr (identity n np)]
    unfold squarePartial
    ring
  have rhs : (∑d∈Icc 1 n,2*(n:ℝ)/(d:ℝ))=2*(n:ℝ)*reciprocalSum n := by
    unfold reciprocalSum
    simp_rw [div_eq_mul_inv]
    rw [←Finset.mul_sum]
    simp
  rw [eq,rhs] at sum
  have tri := abs_add_le (2*summatory n-1-(n:ℝ)^2*squarePartial μ n) 1
  have alg : (2*summatory n-1-(n:ℝ)^2*squarePartial μ n)+1=
    2*(summatory n-(n:ℝ)^2/2*squarePartial μ n) := by ring
  rw [alg,abs_mul] at tri
  norm_num at tri
  linarith only [tri,sum]

theorem summatory_series_error (μ : ℕ→ℝ) (bounded : ∀d,|μ d|≤1)
    (identity : ∀n,1≤n→2*summatory n=1+∑d∈Icc 1 n,μ d*((n/d:ℕ):ℝ)^2)
    {n : ℕ} (np : 1≤n) :
    |summatory n-(n:ℝ)^2/2*(∑'d : ℕ,μ d/(d:ℝ)^2)|≤(n:ℝ)*(2+Real.log n) := by
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have n1 : (1:ℝ)≤n := by exact_mod_cast np
  have first := summatory_partial_error μ bounded identity np
  have second := square_series_tail μ bounded np
  have harmonic := reciprocalSum_le_log np
  have scaled := mul_le_mul_of_nonneg_left second (show 0≤(n:ℝ)^2/2 by positivity)
  have eq : (n:ℝ)^2/2*(1/(n:ℝ))=(n:ℝ)/2 := by field_simp
  rw [eq] at scaled
  have sum := abs_sub_le (summatory n) ((n:ℝ)^2/2*squarePartial μ n)
    ((n:ℝ)^2/2*(∑'d : ℕ,μ d/(d:ℝ)^2))
  rw [←mul_sub,abs_mul,abs_of_nonneg (show 0≤(n:ℝ)^2/2 by positivity)] at sum
  rw [abs_sub_comm (squarePartial μ n) (∑'d : ℕ,μ d/(d:ℝ)^2)] at sum
  have h:=mul_le_mul_of_nonneg_left harmonic npos.le
  nlinarith only [first,scaled,sum,h,n1]

/-- A bounded square-floor Möbius identity identifies its Dirichlet-series
constant through the previously checked coprime density, then gives an
explicit logarithmic error for the actual summatory Euler totient. -/
theorem summatory_quantitative_of_identity (μ : ℕ→ℝ) (bounded : ∀d,|μ d|≤1)
    (identity : ∀n,1≤n→2*summatory n=1+∑d∈Icc 1 n,μ d*((n/d:ℕ):ℝ)^2) :
    ∀n,1≤n→|summatory n-3/Real.pi^2*(n:ℝ)^2|≤(n:ℝ)*(2+Real.log n) := by
  let L : ℝ := (∑'d : ℕ,μ d/(d:ℝ)^2)/2
  have logarithm : Tendsto (fun n : ℕ=>Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have reciprocal : Tendsto (fun n : ℕ=>1/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have budget : Tendsto (fun n : ℕ=>(2+Real.log (n:ℝ))/(n:ℝ)) atTop (𝓝 0) := by
    have h := (reciprocal.const_mul 2).add logarithm
    simpa [add_div,mul_one_div] using h
  have error : Tendsto (fun n : ℕ=>summatory n/(n:ℝ)^2-L) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ budget
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n np
    have p : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have bound := summatory_series_error μ bounded identity np
    have eq : summatory n/(n:ℝ)^2-L=
      (summatory n-(n:ℝ)^2/2*(∑'d : ℕ,μ d/(d:ℝ)^2))/(n:ℝ)^2 := by dsimp [L];field_simp
    rw [Real.norm_eq_abs,eq,abs_div,abs_of_pos (pow_pos p 2)]
    apply (div_le_div_of_nonneg_right bound (sq_nonneg _)).trans_eq
    field_simp
  have limit : Tendsto (fun n : ℕ=>summatory n/(n:ℝ)^2) atTop (𝓝 L) := by
    simpa only [sub_add_cancel,zero_add] using error.add_const L
  have identify : L=3/Real.pi^2 := tendsto_nhds_unique limit summatory_density
  intro n np
  have bound := summatory_series_error μ bounded identity np
  have eq : (n:ℝ)^2/2*(∑'d : ℕ,μ d/(d:ℝ)^2)=3/Real.pi^2*(n:ℝ)^2 := by
    calc _=L*(n:ℝ)^2 := by dsimp [L];ring
         _=_ := by rw [identify]
  simpa only [eq] using bound

end
end NoFourCircle.TotientQuantitative
