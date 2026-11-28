import NoFourOnACircleV3_3_ArithmeticSideEstimates

/-! # HK Lemma 7 at the optimized parameter theta = 2/5 -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators
open SideParameters

private theorem core_product (c : Fin 6 → ℕ) :
    (∏ i, (c i:ℝ))=(c 0:ℝ)*c 1*c 2*c 3*c 4*c 5 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change (c 0:ℝ)*((c 1:ℝ)*((c 2:ℝ)*((c 3:ℝ)*((c 4:ℝ)*(c 5:ℝ)))))=_
  ring

private theorem core_weight_power_bound (d K t A η p : ℝ) (d1 : 1 ≤ d) (pp : 0 < p)
    (tn : 0 ≤ t) (tb : t ≤ A*d^η) (kb : K ≤ d^(7/5:ℝ)) :
    2*t*(128*d+4*K)/(d*p) ≤ 264*A*d^(2/5+η)/p := by
  have dp : 0 < d := lt_of_lt_of_le zero_lt_one d1
  have half : 1 ≤ d^(2/5:ℝ) := Real.one_le_rpow d1 (by norm_num)
  have third : d^(7/5:ℝ)=d*d^(2/5:ℝ) := by
    rw [show (7/5:ℝ)=1+2/5 by norm_num,Real.rpow_add dp,Real.rpow_one]
  have bound : 128*d+4*K ≤ 132*d*d^(2/5:ℝ) := by rw [third] at kb; nlinarith only [kb,half,dp]
  calc
    _ ≤ 2*t*(132*d*d^(2/5:ℝ))/(d*p) := (div_le_div_iff_of_pos_right (mul_pos dp pp)).mpr
      (mul_le_mul_of_nonneg_left bound (by positivity))
    _ = 264*t*d^(2/5:ℝ)/p := by field_simp; ring
    _ ≤ 264*(A*d^η)*d^(2/5:ℝ)/p := (div_le_div_iff_of_pos_right pp).mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tb (by norm_num)) (Real.rpow_nonneg dp.le _))
    _ = _ := by rw [Real.rpow_add dp]; ring

/-- HK Lemma 7 with `theta = 2/5`, as an actual finite weighted sum over
the eleven normalized positive factors. All counting inputs have been
proved for these same factors in the preceding modules. -/
theorem hk7_sharp_weight_sum (ε : ℝ) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D → ∀ T : Finset SideParameters,
      (∀ v ∈ T, Good v) →
      (∀ v ∈ T, D ≤ area v 4 ∧ area v 4 ≤ 2*D) →
      (∀ v ∈ T, area v 2 ≠ area v 1 ∧ area v 2 ≠ area v 3) →
      (∀ v ∈ T, (v 0:ℝ)*v 2*(v 9:ℝ)^2 ≤ (D:ℝ)^(7/5:ℝ)) →
      (∑ v∈T,weight v) ≤ C*(D:ℝ)^(2/5+ε) := by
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
      (c 0:ℝ)*c 2*(c 4:ℝ)^2 ≤ (D:ℝ)^(7/5:ℝ) := by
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
      (264*A*(D:ℝ)^(2/5+η))*(1/(∏ i,(c i:ℝ))) := by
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
    _ ≤ ∑ c∈J,(264*A*(D:ℝ)^(2/5+η))*(1/(∏ i,(c i:ℝ))) := Finset.sum_le_sum each
    _ = (264*A*(D:ℝ)^(2/5+η))*(∑ c∈J,1/(∏ i,(c i:ℝ))) := by rw [Finset.mul_sum]
    _ ≤ (264*A*(D:ℝ)^(2/5+η))*(B*((2*D:ℕ):ℝ)^η) :=
      mul_le_mul_of_nonneg_left harm (by positivity)
    _ = (264*A*B*(2:ℝ)^η)*(D:ℝ)^(2/5+ε) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2) dr.le]
      have powers : (D:ℝ)^(2/5+η)*(D:ℝ)^η=(D:ℝ)^(2/5+ε) := by
        rw [←Real.rpow_add dr]
        congr 1; dsimp only [η]; ring
      linear_combination (264*A*B*(2:ℝ)^η)*powers

end
end NoFourCircle.Arithmetic
