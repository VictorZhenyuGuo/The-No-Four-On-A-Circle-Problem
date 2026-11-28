import NoFourOnACircleV3_3_ArithmeticCutoff

/-! # An explicit positive saving from the variable cutoff estimate -/
namespace NoFourCircle.Arithmetic
noncomputable section

theorem cutoff_power_bound (x h : ℝ) (xp : 1≤x) (hp : 0≤h)
    (hu : h≤2*x^(4/3:ℝ)) (a : ℝ) (ap : 0≤a) :
    h^a≤(2:ℝ)^a*x^((4/3:ℝ)*a) := by
  calc
    h^a≤(2*x^(4/3:ℝ))^a := Real.rpow_le_rpow hp hu ap
    _=(2:ℝ)^a*x^((4/3:ℝ)*a) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul (by linarith)]

theorem cutoff_negative_power_bound (x h : ℝ) (xp : 1≤x)
    (hl : x^(4/3:ℝ)≤h) :
    (h/2)^(-99/100:ℝ)≤(1/2:ℝ)^(-99/100:ℝ)*x^(-33/25:ℝ) := by
  have xx : 0<x := by linarith
  calc
    (h/2)^(-99/100:ℝ)≤((1/2:ℝ)*x^(4/3:ℝ))^(-99/100:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    _=(1/2:ℝ)^(-99/100:ℝ)*x^(-33/25:ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul xx.le]
      norm_num

theorem cutoff_expression_bound :
    ∃ K : ℝ,0<K ∧ ∀ R H : ℕ,2≤R→
      (R:ℝ)^(4/3:ℝ)≤H→(H:ℝ)≤2*(R:ℝ)^(4/3:ℝ)→
      (H.log2+1:ℝ)*(R:ℝ)^2*(H:ℝ)^(1/2+(1/100:ℝ))+
        (H:ℝ)^(1/100:ℝ)*((R^2).log2+1:ℝ)*((R:ℝ)^2+(H:ℝ)^2)+
        (R:ℝ)^(4+(1/100:ℝ))*((H:ℝ)/2)^(-1+(1/100:ℝ))
        ≤K*(R:ℝ)^(11/4:ℝ) := by
  obtain ⟨L,lp,lb⟩ := log2_add_one_subpower (1/100:ℝ) (by norm_num)
  let A : ℝ := (2:ℝ)^(13/25:ℝ)
  let B : ℝ := (2:ℝ)^(1/100:ℝ)
  let C : ℝ := (1/2:ℝ)^(-99/100:ℝ)
  refine ⟨L*A+5*L*B+C,by dsimp [A,B,C]; positivity,?_⟩
  intro R H rr hl hu
  have rx : 1≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have rp : 0<(R:ℝ) := by linarith
  have hp : 0<(H:ℝ) := lt_of_lt_of_le (by positivity) hl
  have hn : H≠0 := by exact_mod_cast hp.ne'
  have rn : R≠0 := by omega
  have lh:=lb H hn
  have lr:=lb (R^2) (pow_ne_zero 2 rn)
  have hpower:=cutoff_power_bound R H rx hp.le hu (13/25:ℝ) (by norm_num)
  have hsmall:=cutoff_power_bound R H rx hp.le hu (1/100:ℝ) (by norm_num)
  have hsquare : (H:ℝ)^2≤4*(R:ℝ)^(8/3:ℝ) := by
    have h:=cutoff_power_bound R H rx hp.le hu 2 (by norm_num)
    norm_num [Real.rpow_two] at h
    exact h
  have rsquare : (R:ℝ)^2≤(R:ℝ)^(8/3:ℝ) := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le rx (by norm_num)
  have first :
      (H.log2+1:ℝ)*(R:ℝ)^2*(H:ℝ)^(1/2+(1/100:ℝ))≤
      L*A*(R:ℝ)^(11/4:ℝ) := by
    calc
      _≤L*(H:ℝ)^(1/100:ℝ)*(R:ℝ)^2*(H:ℝ)^(1/2+(1/100:ℝ)) := by
        gcongr
      _=L*(R:ℝ)^2*(H:ℝ)^(13/25:ℝ) := by
        calc
          _=L*(R:ℝ)^2*((H:ℝ)^(1/100:ℝ)*(H:ℝ)^(1/2+(1/100:ℝ))) := by ring
          _=_ := by rw [←Real.rpow_add hp];norm_num
      _≤L*(R:ℝ)^2*(A*(R:ℝ)^((4/3:ℝ)*(13/25:ℝ))) := by
        gcongr
      _=L*A*(R:ℝ)^(202/75:ℝ) := by
        rw [←Real.rpow_two,show (202/75:ℝ)=2+(4/3)*(13/25) by norm_num,
          Real.rpow_add rp]
        ring
      _≤L*A*(R:ℝ)^(11/4:ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le rx (by norm_num)) (by dsimp [A];positivity)
  have second :
      (H:ℝ)^(1/100:ℝ)*((R^2).log2+1:ℝ)*((R:ℝ)^2+(H:ℝ)^2)≤
      5*L*B*(R:ℝ)^(11/4:ℝ) := by
    have lr' : ((R^2).log2+1:ℝ)≤L*(R:ℝ)^(1/50:ℝ) := by
      convert lr using 1
      push_cast
      rw [←Real.rpow_two,←Real.rpow_mul rp.le]
      norm_num
    calc
      _≤(B*(R:ℝ)^((4/3:ℝ)*(1/100:ℝ)))*
          (L*(R:ℝ)^(1/50:ℝ))*(5*(R:ℝ)^(8/3:ℝ)) := by
        gcongr
        linarith only [rsquare,hsquare]
      _=5*L*B*(R:ℝ)^(27/10:ℝ) := by
        rw [show (27/10:ℝ)=((4/3)*(1/100)+1/50)+8/3 by norm_num,
          Real.rpow_add rp,Real.rpow_add rp]
        ring
      _≤5*L*B*(R:ℝ)^(11/4:ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le rx (by norm_num)) (by dsimp [B];positivity)
  have third :
      (R:ℝ)^(4+(1/100:ℝ))*((H:ℝ)/2)^(-1+(1/100:ℝ))≤
      C*(R:ℝ)^(11/4:ℝ) := by
    have neg:=cutoff_negative_power_bound R H rx hl
    calc
      _≤(R:ℝ)^(401/100:ℝ)*(C*(R:ℝ)^(-33/25:ℝ)) := by
        norm_num only [show (4+(1/100:ℝ))=401/100 by norm_num,
          show (-1+(1/100:ℝ))=(-99/100) by norm_num]
        exact mul_le_mul_of_nonneg_left (by convert neg using 1 <;> norm_num [C]) (by positivity)
      _=C*(R:ℝ)^(269/100:ℝ) := by
        rw [show (269/100:ℝ)=401/100+(-33/25) by norm_num,Real.rpow_add rp]
        ring
      _≤C*(R:ℝ)^(11/4:ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le rx (by norm_num)) (by dsimp [C];positivity)
  nlinarith only [first,second,third]

theorem primitive_quadrilateral_power_saving :
    ∃ C : ℝ,0<C ∧ ∀ R : ℕ,2≤R→∀ S : Finset GaussianTriple,
      (∀ t∈S,OrderedPrimitiveAsymmetric t)→
      (∀ t∈S,GaussianChordBounds R t)→
      (S.card:ℝ)≤C*(R:ℝ)^(11/4:ℝ) := by
  obtain ⟨A,ap,ab⟩ := primitive_cutoff_count
    (ε:=(1/100:ℝ)) (η:=(1/100:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K,kp,kb⟩ := cutoff_expression_bound
  refine ⟨A*K,mul_pos ap kp,?_⟩
  intro R rr S geometry bounds
  let H := ⌈(R:ℝ)^(4/3:ℝ)⌉₊
  have rp : 1≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have hl : (R:ℝ)^(4/3:ℝ)≤H := Nat.le_ceil _
  have rle : (R:ℝ)≤(R:ℝ)^(4/3:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le rp
      (show (1:ℝ)≤4/3 by norm_num)
  have hh : 2≤H := by
    have r2 : (2:ℝ)≤R := by exact_mod_cast rr
    exact_mod_cast (r2.trans (rle.trans hl))
  have hu : (H:ℝ)≤2*(R:ℝ)^(4/3:ℝ) := by
    have hc:=Nat.ceil_lt_add_one (show 0≤(R:ℝ)^(4/3:ℝ) by positivity)
    change (H:ℝ)<_ at hc
    linarith only [hc,rp,rle]
  have raw:=ab R H (by omega) hh S geometry bounds
  have power:=kb R H rr hl hu
  exact raw.trans (by nlinarith only [mul_le_mul_of_nonneg_left power ap.le])

end
end NoFourCircle.Arithmetic
