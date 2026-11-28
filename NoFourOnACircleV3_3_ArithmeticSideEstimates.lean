import NoFourOnACircleV3_3_ArithmeticSideFibers
import NoFourOnACircleV3_3_ArithmeticSideSum

/-! # Subpower estimates for the six fixed core factors -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators
open SideParameters

theorem coreDet_natAbs_bound (c : Fin 6 → ℕ) (N : ℕ) (bounds : ∀ i, c i ≤ N) :
    (coreDet c).natAbs ≤ N^4 := by
  have left : c 0*c 2*(c 4)^2 ≤ N^4 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (bounds 0) (bounds 2)) (Nat.pow_le_pow_left (bounds 4) 2)
    nlinarith only [h]
  have right : c 1*c 3*(c 5)^2 ≤ N^4 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (bounds 1) (bounds 3)) (Nat.pow_le_pow_left (bounds 5) 2)
    nlinarith only [h]
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  apply abs_le.mpr
  have il : (c 0:ℤ)*c 2*(c 4)^2 ≤ (N:ℤ)^4 := by exact_mod_cast left
  have ir : (c 1:ℤ)*c 3*(c 5)^2 ≤ (N:ℤ)^4 := by exact_mod_cast right
  have nl : (0:ℤ) ≤ (c 0:ℤ)*c 2*(c 4)^2 := by positivity
  have nr : (0:ℤ) ≤ (c 1:ℤ)*c 3*(c 5)^2 := by positivity
  dsimp only [coreDet]
  push_cast
  constructor <;> linarith only [il,ir,nl,nr]

/-- Divisor and dyadic losses are uniformly subpower throughout the core
box. The exponent accounts for the degree-four core determinant. -/
theorem core_divisor_log_subpower (ε : ℝ) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D → ∀ c : Fin 6 → ℕ,
      (∀ i, c i ≤ 2*D) → coreDet c ≠ 0 →
      ((coreDet c).natAbs.divisors.card:ℝ)*((2*D).log2+1:ℝ) ≤ C*(D:ℝ)^ε := by
  let η := ε/5
  have hp : 0 < η := div_pos ep (by norm_num)
  obtain ⟨A,ap,divisor⟩ := divisor_card_subpower η hp
  obtain ⟨B,bp,logarithm⟩ := log2_add_one_subpower η hp
  refine ⟨A*B*(2:ℝ)^ε,by positivity,fun D dp c bounds hn => ?_⟩
  have dp' : (0:ℝ) < D := by exact_mod_cast dp
  have nd : 0 < 2*D := Nat.mul_pos (by decide) dp
  have hd := divisor (coreDet c).natAbs (Nat.ne_of_gt (Int.natAbs_pos.mpr hn))
  have hl := logarithm (2*D) nd.ne'
  have bound : ((coreDet c).natAbs:ℝ) ≤ ((2*D:ℕ):ℝ)^4 := by exact_mod_cast coreDet_natAbs_bound c (2*D) bounds
  have db : ((coreDet c).natAbs.divisors.card:ℝ) ≤ A*(((2*D:ℕ):ℝ)^4)^η :=
    hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) bound hp.le) ap.le)
  have raw := mul_le_mul db hl (by positivity : (0:ℝ)≤((2*D).log2+1:ℝ)) (by positivity : (0:ℝ)≤A*(((2*D:ℕ):ℝ)^4)^η)
  have powers : (A*(((2*D:ℕ):ℝ)^4)^η)*(B*((2*D:ℕ):ℝ)^η) =
      A*B*(2:ℝ)^ε*(D:ℝ)^ε := by
    rw [←Real.rpow_natCast_mul (by positivity : (0:ℝ)≤((2*D:ℕ):ℝ))]
    norm_num only [Nat.cast_ofNat]
    have combine : (((2*D:ℕ):ℝ)^(4*η))*(((2*D:ℕ):ℝ)^η)=((2*D:ℕ):ℝ)^ε := by
      rw [←Real.rpow_add (by positivity : (0:ℝ)<((2*D:ℕ):ℝ))]
      congr 1; dsimp only [η]; ring
    calc
      _ = A*B*((((2*D:ℕ):ℝ)^(4*η))*(((2*D:ℕ):ℝ)^η)) := by ring
      _ = A*B*((2*D:ℕ):ℝ)^ε := by rw [combine]
      _ = _ := by rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2) dp'.le]; ring
  exact raw.trans_eq powers

private theorem core_product (c : Fin 6 → ℕ) :
    (∏ i, (c i:ℝ))=(c 0:ℝ)*c 1*c 2*c 3*c 4*c 5 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change (c 0:ℝ)*((c 1:ℝ)*((c 2:ℝ)*((c 3:ℝ)*((c 4:ℝ)*(c 5:ℝ)))))=_
  ring

private theorem core_weight_power_bound (d K t A η p : ℝ) (d1 : 1 ≤ d) (pp : 0 < p)
    (tn : 0 ≤ t) (tb : t ≤ A*d^η) (kb : K ≤ d^(3/2:ℝ)) :
    2*t*(128*d+4*K)/(d*p) ≤ 264*A*d^(1/2+η)/p := by
  have dp : 0 < d := lt_of_lt_of_le zero_lt_one d1
  have half : 1 ≤ d^(1/2:ℝ) := Real.one_le_rpow d1 (by norm_num)
  have third : d^(3/2:ℝ)=d*d^(1/2:ℝ) := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add dp,Real.rpow_one]
  have bound : 128*d+4*K ≤ 132*d*d^(1/2:ℝ) := by rw [third] at kb; nlinarith only [kb,half,dp]
  calc
    _ ≤ 2*t*(132*d*d^(1/2:ℝ))/(d*p) := (div_le_div_iff_of_pos_right (mul_pos dp pp)).mpr
      (mul_le_mul_of_nonneg_left bound (by positivity))
    _ = 264*t*d^(1/2:ℝ)/p := by field_simp; ring
    _ ≤ 264*(A*d^η)*d^(1/2:ℝ)/p := (div_le_div_iff_of_pos_right pp).mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tb (by norm_num)) (Real.rpow_nonneg dp.le _))
    _ = _ := by rw [Real.rpow_add dp]; ring

/-- HK Lemma 7 with `theta = 1/2`, as an actual finite weighted sum over
the eleven normalized positive factors. All counting inputs have been
proved for these same factors in the preceding modules. -/
theorem hk7_weight_sum (ε : ℝ) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D → ∀ T : Finset SideParameters,
      (∀ v ∈ T, Good v) →
      (∀ v ∈ T, D ≤ area v 4 ∧ area v 4 ≤ 2*D) →
      (∀ v ∈ T, area v 2 ≠ area v 1 ∧ area v 2 ≠ area v 3) →
      (∀ v ∈ T, (v 0:ℝ)*v 2*(v 9:ℝ)^2 ≤ (D:ℝ)^(3/2:ℝ)) →
      (∑ v∈T,weight v) ≤ C*(D:ℝ)^(1/2+ε) := by
  let η := ε/2
  have hp : 0 < η := div_pos ep (by norm_num)
  obtain ⟨A,ap,losses⟩ := core_divisor_log_subpower η hp
  obtain ⟨B,bp,harmonic⟩ := harmonic_box_subpower 6 (by decide) η hp
  refine ⟨264*A*B*(2:ℝ)^η,by positivity,fun D dp T good range nonsym small => ?_⟩
  classical
  have dr : (0:ℝ) < D := by exact_mod_cast dp
  have d1 : (1:ℝ) ≤ D := by exact_mod_cast dp
  let J := T.image core
  have coreInfo (c) (hc : c ∈ J) : (∀ i,0<c i ∧ c i ≤ 2*D) ∧ coreDet c ≠ 0 ∧
      (c 0:ℝ)*c 2*(c 4:ℝ)^2 ≤ (D:ℝ)^(3/2:ℝ) := by
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hc
    have coords (i : Fin 11) : 0 < v i ∧ v i ≤ 2*D :=
      ⟨(good v hv).1 i,(coordinate_le_total v (good v hv) i).trans (range v hv).2⟩
    have cb : ∀ i,0<c i ∧ c i ≤ 2*D := by
      rw [←eq]
      intro i
      fin_cases i
      · exact coords 0
      · exact coords 1
      · exact coords 2
      · exact coords 3
      · exact coords 9
      · exact coords 10
    obtain ⟨a,an,ad,hn,_⟩ := elimination v (good v hv) (nonsym v hv).1 (nonsym v hv).2
    refine ⟨cb,eq ▸ hn,?_⟩
    rw [←eq]
    exact small v hv
  have each (c) (hc : c ∈ J) : (∑ v∈T.filter (fun v => core v=c),weight v) ≤
      (264*A*(D:ℝ)^(1/2+η))*(1/(∏ i,(c i:ℝ))) := by
    let F := T.filter (fun v => core v=c)
    have info := coreInfo c hc
    have raw := fixed_core_weight_bound F c D dp
      (fun v hv => good v (Finset.mem_filter.mp hv).1)
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun v hv => range v (Finset.mem_filter.mp hv).1)
      (fun v hv => nonsym v (Finset.mem_filter.mp hv).1)
    have cp (i : Fin 6) : (0:ℝ)<c i := by exact_mod_cast (info.1 i).1
    have product_pos : (0:ℝ)<∏ i,(c i:ℝ) := Finset.prod_pos (fun i _ => cp i)
    have loss := losses D dp c (fun i => (info.1 i).2) info.2.1
    have bound := core_weight_power_bound D ((c 0:ℝ)*c 2*(c 4:ℝ)^2)
      (((coreDet c).natAbs.divisors.card:ℝ)*((2*D).log2+1:ℝ)) A η (∏ i,(c i:ℝ)) d1 product_pos
      (by positivity) loss info.2.2
    have denominator : (D:ℝ)*(∏ i,(c i:ℝ)) = (D:ℝ)*c 0*c 1*c 2*c 3*c 4*c 5 := by
      rw [core_product]; ring
    rw [denominator] at bound
    have same : 2*((coreDet c).natAbs.divisors.card:ℝ)*((2*D).log2+1:ℝ)*
        (128*D+4*((c 0:ℝ)*c 2*(c 4:ℝ)^2)) /
        ((D:ℝ)*c 0*c 1*c 2*c 3*c 4*c 5) =
      2*(((coreDet c).natAbs.divisors.card:ℝ)*((2*D).log2+1:ℝ))*
        (128*D+4*((c 0:ℝ)*c 2*(c 4:ℝ)^2)) /
        ((D:ℝ)*c 0*c 1*c 2*c 3*c 4*c 5) := by ring
    exact raw.trans (same ▸ (by simpa only [div_eq_mul_inv,one_div,one_mul] using bound))
  have regroup : (∑ c∈J,∑ v∈T.filter (fun v => core v=c),weight v) = ∑ v∈T,weight v :=
    Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem core hv) weight
  have harm := harmonic (2*D) (by omega) J (fun c hc => (coreInfo c hc).1)
  calc
    _ = ∑ c∈J,∑ v∈T.filter (fun v => core v=c),weight v := regroup.symm
    _ ≤ ∑ c∈J,(264*A*(D:ℝ)^(1/2+η))*(1/(∏ i,(c i:ℝ))) := Finset.sum_le_sum each
    _ = (264*A*(D:ℝ)^(1/2+η))*(∑ c∈J,1/(∏ i,(c i:ℝ))) := by rw [Finset.mul_sum]
    _ ≤ (264*A*(D:ℝ)^(1/2+η))*(B*((2*D:ℕ):ℝ)^η) :=
      mul_le_mul_of_nonneg_left harm (by positivity)
    _ = (264*A*B*(2:ℝ)^η)*(D:ℝ)^(1/2+ε) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2) dr.le]
      have powers : (D:ℝ)^(1/2+η)*(D:ℝ)^η=(D:ℝ)^(1/2+ε) := by
        rw [←Real.rpow_add dr]
        congr 1; dsimp only [η]; ring
      linear_combination (264*A*B*(2:ℝ)^η)*powers

end
end NoFourCircle.Arithmetic
