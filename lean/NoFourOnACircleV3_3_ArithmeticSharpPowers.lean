import NoFourOnACircleV3_3_ArithmeticSharpCutoff

/-! # The optimized 76/29 radius exponent before anchoring -/
namespace NoFourCircle.Arithmetic
noncomputable section

theorem scaled_rpow_bound (x h c t a : ℝ) (xn : 0≤x) (hn : 0≤h)
    (cn : 0≤c) (bound : h≤c*x^t) (an : 0≤a) :
    h^a≤c^a*x^(t*a) := by
  calc
    _≤(c*x^t)^a := Real.rpow_le_rpow hn bound an
    _=c^a*x^(t*a) := by
      rw [Real.mul_rpow cn (Real.rpow_nonneg xn _),←Real.rpow_mul xn]

theorem sharp_cutoff_expression_bound (ε ζ : ℝ) (zp : 0<ζ) (z1 : ζ<1)
    (loss : 4*ζ≤ε) :
    ∃ K : ℝ,0<K ∧ ∀ R H B E : ℕ,2≤R→
      (R:ℝ)^(40/29:ℝ)≤H→(H:ℝ)≤2*(R:ℝ)^(40/29:ℝ)→
      (B:ℝ)≤2*(R:ℝ)^(60/29:ℝ)→(E:ℝ)≤3*(R:ℝ)^(38/29:ℝ)→1≤E→
      (H.log2+1:ℝ)*B*(H:ℝ)^(2/5+ζ)+
        (E:ℝ)^ζ*((R^2).log2+1:ℝ)*((R:ℝ)^2+(E:ℝ)^2)+
        (R:ℝ)^(4+ζ)*((H:ℝ)/2)^(-1+ζ)
        ≤K*(R:ℝ)^(76/29+ε) := by
  obtain ⟨L,lp,lb⟩ := log2_add_one_subpower ζ zp
  let A : ℝ := (2:ℝ)^(2/5+2*ζ)
  let Q : ℝ := (3:ℝ)^ζ
  let C : ℝ := (1/2:ℝ)^(-1+ζ)
  refine ⟨2*L*A+10*L*Q+C,by dsimp [A,Q,C];positivity,?_⟩
  intro R H B E rr hl hu bu eu ee
  have rx : 1≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have rp : 0<(R:ℝ) := by linarith
  have hp : 0<(H:ℝ) := lt_of_lt_of_le (by positivity) hl
  have ep : 0<(E:ℝ) := by exact_mod_cast (show 0<E by omega)
  have rn : R≠0 := by omega
  have lh:=lb H (by exact_mod_cast hp.ne')
  have lr:=lb (R^2) (pow_ne_zero 2 rn)
  have hpower:=scaled_rpow_bound R H 2 (40/29:ℝ) (2/5+2*ζ)
    rp.le hp.le (by norm_num) hu (by linarith)
  have esmall:=scaled_rpow_bound R E 3 (38/29:ℝ) ζ
    rp.le ep.le (by norm_num) eu zp.le
  have esquare : (E:ℝ)^2≤9*(R:ℝ)^(76/29:ℝ) := by
    have h:=scaled_rpow_bound R E 3 (38/29:ℝ) 2 rp.le ep.le (by norm_num) eu (by norm_num)
    norm_num [Real.rpow_two] at h
    exact h
  have rsquare : (R:ℝ)^2≤(R:ℝ)^(76/29:ℝ) := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le rx (by norm_num)
  have first : (H.log2+1:ℝ)*B*(H:ℝ)^(2/5+ζ)≤
      2*L*A*(R:ℝ)^(76/29+ε) := by
    calc
      _≤L*(H:ℝ)^ζ*B*(H:ℝ)^(2/5+ζ) := by gcongr
      _=L*B*(H:ℝ)^(2/5+2*ζ) := by
        calc
          _=L*B*((H:ℝ)^ζ*(H:ℝ)^(2/5+ζ)) := by ring
          _=_ := by rw [←Real.rpow_add hp];congr 2;ring
      _≤L*(2*(R:ℝ)^(60/29:ℝ))*(A*(R:ℝ)^((40/29:ℝ)*(2/5+2*ζ))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left bu lp.le) hpower
          (by positivity) (by positivity)
      _=2*L*A*(R:ℝ)^((60/29:ℝ)+(40/29:ℝ)*(2/5+2*ζ)) := by
        rw [Real.rpow_add rp]
        ring
      _≤2*L*A*(R:ℝ)^(76/29+ε) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [A];positivity)
        apply Real.rpow_le_rpow_of_exponent_le rx
        linarith
  have second : (E:ℝ)^ζ*((R^2).log2+1:ℝ)*((R:ℝ)^2+(E:ℝ)^2)≤
      10*L*Q*(R:ℝ)^(76/29+ε) := by
    have lr' : ((R^2).log2+1:ℝ)≤L*(R:ℝ)^(2*ζ) := by
      convert lr using 1
      push_cast
      rw [←Real.rpow_natCast_mul rp.le]
      norm_num
    calc
      _≤(Q*(R:ℝ)^((38/29:ℝ)*ζ))*(L*(R:ℝ)^(2*ζ))*(10*(R:ℝ)^(76/29:ℝ)) := by
        apply mul_le_mul (mul_le_mul esmall lr' (by positivity) (by positivity))
          (by linarith only [rsquare,esquare]) (by positivity) (by positivity)
      _=10*L*Q*(R:ℝ)^(((38/29:ℝ)*ζ+2*ζ)+76/29) := by
        rw [Real.rpow_add rp,Real.rpow_add rp]
        ring
      _≤10*L*Q*(R:ℝ)^(76/29+ε) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [Q];positivity)
        apply Real.rpow_le_rpow_of_exponent_le rx
        linarith
  have neg : ((H:ℝ)/2)^(-1+ζ)≤C*(R:ℝ)^((40/29:ℝ)*(-1+ζ)) := by
    calc
      _≤((1/2:ℝ)*(R:ℝ)^(40/29:ℝ))^(-1+ζ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _=_ := by
        rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul rp.le]
  have third : (R:ℝ)^(4+ζ)*((H:ℝ)/2)^(-1+ζ)≤C*(R:ℝ)^(76/29+ε) := by
    calc
      _≤(R:ℝ)^(4+ζ)*(C*(R:ℝ)^((40/29:ℝ)*(-1+ζ))) :=
        mul_le_mul_of_nonneg_left neg (by positivity)
      _=C*(R:ℝ)^((4+ζ)+(40/29:ℝ)*(-1+ζ)) := by
        calc
          _=C*((R:ℝ)^(4+ζ)*(R:ℝ)^((40/29:ℝ)*(-1+ζ))) := by ring
          _=_ := by rw [←Real.rpow_add rp]
      _≤C*(R:ℝ)^(76/29+ε) := by
        apply mul_le_mul_of_nonneg_left _ (by dsimp [C];positivity)
        apply Real.rpow_le_rpow_of_exponent_le rx
        linarith
  nlinarith only [first,second,third]

end
end NoFourCircle.Arithmetic
