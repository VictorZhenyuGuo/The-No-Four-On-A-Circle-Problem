import NoFourOnACircleV3_3_ArithmeticSharpPowers

/-! # The actual primitive cyclic count at the published exponent -/
namespace NoFourCircle.Arithmetic
noncomputable section

theorem ceil_scaled_power_bounds (x c t : ℝ) (xp : 1≤x) (cp : 1≤c) (tn : 0≤t) :
    c*x^t≤⌈c*x^t⌉₊ ∧ (⌈c*x^t⌉₊:ℝ)≤(c+1)*x^t ∧ 1≤⌈c*x^t⌉₊ := by
  have power : 1≤x^t := Real.one_le_rpow xp tn
  have low:=Nat.le_ceil (c*x^t)
  have high:=Nat.ceil_lt_add_one (show 0≤c*x^t by positivity)
  refine ⟨low,by nlinarith only [high,power],?_⟩
  have product : c≤c*x^t := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left power (show 0≤c by linarith)
  have one : (1:ℝ)≤⌈c*x^t⌉₊ := cp.trans (product.trans low)
  exact_mod_cast one

theorem primitive_quadrilateral_sharp_count (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ R : ℕ,2≤R→∀ S : Finset GaussianTriple,
      (∀ t∈S,OrderedPrimitiveAsymmetric t)→
      (∀ t∈S,GaussianChordBounds R t)→
      (S.card:ℝ)≤C*(R:ℝ)^(76/29+ε) := by
  let ζ:=min (ε/4) (1/2:ℝ)
  have zp : 0<ζ := lt_min (by positivity) (by norm_num)
  have z1 : ζ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have loss : 4*ζ≤ε := by
    have h:=min_le_left (ε/4) (1/2:ℝ)
    change ζ≤ε/4 at h
    linarith only [h]
  obtain ⟨A,ap,ab⟩ := primitive_sharp_cutoff_count zp z1 zp
  obtain ⟨K,kp,kb⟩ := sharp_cutoff_expression_bound ε ζ zp z1 loss
  refine ⟨A*K,mul_pos ap kp,?_⟩
  intro R rr S geometry bounds
  have rx : 1≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have rp : 0<(R:ℝ) := by linarith
  let H:=⌈(R:ℝ)^(40/29:ℝ)⌉₊
  let B:=⌈(R:ℝ)^(60/29:ℝ)⌉₊
  let E:=⌈2*(R:ℝ)^(38/29:ℝ)⌉₊
  have hb:=ceil_scaled_power_bounds R 1 (40/29:ℝ) rx (by norm_num) (by norm_num)
  have bb:=ceil_scaled_power_bounds R 1 (60/29:ℝ) rx (by norm_num) (by norm_num)
  have eb:=ceil_scaled_power_bounds R 2 (38/29:ℝ) rx (by norm_num) (by norm_num)
  norm_num only [one_mul,show (1:ℝ)+1=2 by norm_num,show (2:ℝ)+1=3 by norm_num] at hb bb eb
  have hl : (R:ℝ)^(40/29:ℝ)≤H := hb.1
  have hu : (H:ℝ)≤2*(R:ℝ)^(40/29:ℝ) := hb.2.1
  have bl : (R:ℝ)^(60/29:ℝ)≤B := bb.1
  have bu : (B:ℝ)≤2*(R:ℝ)^(60/29:ℝ) := bb.2.1
  have el : 2*(R:ℝ)^(38/29:ℝ)≤E := eb.1
  have eu : (E:ℝ)≤3*(R:ℝ)^(38/29:ℝ) := eb.2.1
  have hh : 2≤H := by
    have low : (R:ℝ)≤(R:ℝ)^(40/29:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le rx
        (show (1:ℝ)≤40/29 by norm_num)
    have r2 : (2:ℝ)≤R := by exact_mod_cast rr
    exact_mod_cast r2.trans (low.trans hl)
  have rb : R^2≤B := by
    have low : (R:ℝ)^2≤(R:ℝ)^(60/29:ℝ) := by
      rw [←Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le rx (by norm_num)
    exact_mod_cast low.trans bl
  have balance : H*R^2≤E*B := by
    have left:=mul_le_mul_of_nonneg_right hu (sq_nonneg (R:ℝ))
    have right:=mul_le_mul el bl (by positivity) (by positivity)
    have eq : (2*(R:ℝ)^(40/29:ℝ))*(R:ℝ)^2=
        (2*(R:ℝ)^(38/29:ℝ))*(R:ℝ)^(60/29:ℝ) := by
      rw [←Real.rpow_two,mul_assoc,mul_assoc,←Real.rpow_add rp,←Real.rpow_add rp]
      norm_num
    exact_mod_cast left.trans (eq.trans_le right)
  have raw:=ab R H B E (by omega) hh eb.2.2 bb.2.2 rb balance S geometry bounds
  have power:=kb R H B E rr hl hu bu eu eb.2.2
  exact raw.trans (by nlinarith only [mul_le_mul_of_nonneg_left power ap.le])

end
end NoFourCircle.Arithmetic
