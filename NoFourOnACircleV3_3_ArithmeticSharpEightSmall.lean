import NoFourOnACircleV3_3_ArithmeticSharpEightFibers
import NoFourOnACircleV3_3_ArithmeticSideProductCount

/-! # The small-e024 branch of optimized HK Lemma 8 -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators
open SideParameters

private def head3 (c : Fin 7 → ℕ) : Fin 3 → ℕ := ![c 0,c 1,c 2]
private def tail4 (c : Fin 7 → ℕ) : Fin 4 → ℕ := ![c 3,c 4,c 5,c 6]

private theorem split_ext {c d : Fin 7 → ℕ} (h : head3 c=head3 d) (t : tail4 c=tail4 d) : c=d := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  have h3 := congrFun t 0; have h4 := congrFun t 1; have h5 := congrFun t 2; have h6 := congrFun t 3
  funext i
  fin_cases i <;> assumption

private theorem product3 (c : Fin 7 → ℕ) :
    (∏ i,(head3 c i:ℝ))=(c 0:ℝ)*c 1*c 2 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change (c 0:ℝ)*((c 1:ℝ)*(c 2:ℝ))=_
  ring

private theorem product7 (c : Fin 7 → ℕ) :
    (∏ i,(c i:ℝ))=(c 0:ℝ)*c 1*c 2*c 3*c 4*c 5*c 6 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change (c 0:ℝ)*((c 1:ℝ)*((c 2:ℝ)*((c 3:ℝ)*((c 4:ℝ)*((c 5:ℝ)*(c 6:ℝ))))))=_
  ring

private theorem tail4_product (c : Fin 7 → ℕ) :
    (∏ i,tail4 c i)=c 3*c 4*c 5*c 6 := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  change c 3*(c 4*(c 5*c 6))=_
  ring

private theorem remainder_sum_bound (J : Finset (Fin 7 → ℕ)) (N : ℕ) (H : ℝ)
    (bounds : ∀ c∈J,∀ i,0<c i ∧ c i≤N)
    (harmonic : ∀ S : Finset (Fin 3 → ℕ), (∀ v∈S,∀ i,0<v i ∧ v i≤N) →
      (∑ v∈S,1/(∏ i,(v i:ℝ)))≤H) :
    (∑ c∈J,1/((c 0:ℝ)*c 1*c 2))≤((J.image tail4).card:ℝ)*H := by
  classical
  have each (t) (_ht : t∈J.image tail4) :
      (∑ c∈J.filter (fun c => tail4 c=t),1/((c 0:ℝ)*c 1*c 2))≤H := by
    let F := J.filter (fun c => tail4 c=t)
    have inj : Set.InjOn head3 (F : Set (Fin 7 → ℕ)) := by
      intro c hc d hd h
      exact split_ext h ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hd).2.symm)
    have hb : ∀ v∈F.image head3,∀ i,0<v i ∧ v i≤N := by
      intro v hv i
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
      have cb := bounds c (Finset.mem_filter.mp hc).1
      fin_cases i
      · exact cb 0
      · exact cb 1
      · exact cb 2
    have harm := harmonic (F.image head3) hb
    rw [Finset.sum_image inj] at harm
    simpa only [product3] using harm
  have regroup : (∑ t∈J.image tail4,∑ c∈J.filter (fun c => tail4 c=t),1/((c 0:ℝ)*c 1*c 2))=
      ∑ c∈J,1/((c 0:ℝ)*c 1*c 2) :=
    Finset.sum_fiberwise_of_maps_to (fun c hc => Finset.mem_image_of_mem tail4 hc) _
  calc
    _ = _ := regroup.symm
    _ ≤ ∑ _t∈J.image tail4,H := Finset.sum_le_sum each
    _ = _ := by simp

/-- The small-e024 branch of optimized HK8: e024 is at most D^(4/5),
and the four side factors have product at most 4 D^(3/5). -/
theorem hk8_small_factor_weight_sum (ε : ℝ) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D → ∀ T : Finset SideParameters,
      (∀ v∈T,Good v) →
      (∀ v∈T,D≤area v 4 ∧ area v 4≤2*D) →
      (∀ v∈T,((v 5*v 6*v 7*v 8:ℕ):ℝ)≤4*(D:ℝ)^(3/5:ℝ)) →
      (∀ v∈T,(v 9:ℝ)≤(D:ℝ)^(4/5:ℝ)) →
      (∑ v∈T,weight v)≤C*(D:ℝ)^(2/5+ε) := by
  let η := ε/5
  have hp : 0<η := div_pos ep (by norm_num)
  obtain ⟨A,ap,divisor⟩ := divisor_card_subpower η hp
  obtain ⟨B,bp,harmonic7⟩ := harmonic_box_subpower 7 (by decide) η hp
  obtain ⟨H,hp',harmonic3⟩ := harmonic_box_subpower 3 (by decide) η hp
  obtain ⟨K,kp,tuples⟩ := positive_tuple_product_count 4 ε ep
  let C := A*(2:ℝ)^η*(2*B*(2:ℝ)^η+K*(4:ℝ)^(1+ε)*H*(2:ℝ)^η)
  refine ⟨C,by dsimp only [C]; positivity,fun D dp T good range small low => ?_⟩
  classical
  have dr : (0:ℝ)<D := by exact_mod_cast dp
  have d1 : (1:ℝ)≤D := by exact_mod_cast dp
  have n1 : 1≤2*D := by omega
  let J := T.image hk8Key
  have bounds (c) (hc : c∈J) (i) : 0<c i ∧ c i≤2*D := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨(hk8Key_bounds v (good v hv) i).1,((hk8Key_bounds v (good v hv) i).2).trans (range v hv).2⟩
  have db (c) (hc : c∈J) : ((hk8Dividend c).divisors.card:ℝ)≤A*((2*D:ℕ):ℝ)^η := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
    have nb := hk8Dividend_bounds v (good v hv)
    exact (divisor _ nb.1.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast nb.2.trans (range v hv).2) hp.le) ap.le)
  have each (c) (hc : c∈J) : (∑ v∈T.filter (fun v => hk8Key v=c),weight v)≤
      (A*((2*D:ℕ):ℝ)^η)*(2/(∏ i,(c i:ℝ))+(D:ℝ)^(4/5:ℝ)/D*(1/((c 0:ℝ)*c 1*c 2))) := by
    have raw := hk8_fixed_key_weight_small (T.filter (fun v => hk8Key v=c)) c D dp ((D:ℝ)^(4/5:ℝ)) (by positivity)
      (fun v hv => good v (Finset.mem_filter.mp hv).1)
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun v hv => range v (Finset.mem_filter.mp hv).1)
      (fun v hv => low v (Finset.mem_filter.mp hv).1)
    have denom : (D:ℝ)^(4/5:ℝ)/((D:ℝ)*c 0*c 1*c 2)=(D:ℝ)^(4/5:ℝ)/D*(1/((c 0:ℝ)*c 1*c 2)) := by ring
    rw [←product7,denom] at raw
    exact raw.trans (mul_le_mul_of_nonneg_right (db c hc) (by positivity))
  have regroup : (∑ c∈J,∑ v∈T.filter (fun v => hk8Key v=c),weight v)=∑ v∈T,weight v :=
    Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem hk8Key hv) weight
  have harm7 := harmonic7 (2*D) n1 J bounds
  have rem := remainder_sum_bound J (2*D) (H*((2*D:ℕ):ℝ)^η) bounds (harmonic3 (2*D) n1)
  have tailpos (t) (ht : t∈J.image tail4) (i) : 0<t i := by
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ht
    have cb := bounds c hc
    fin_cases i
    · exact (cb 3).1
    · exact (cb 4).1
    · exact (cb 5).1
    · exact (cb 6).1
  have tailprod (t) (ht : t∈J.image tail4) : ((∏ i,t i:ℕ):ℝ)≤4*(D:ℝ)^(3/5:ℝ) := by
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hc
    rw [tail4_product]
    exact small v hv
  have half : 1≤(D:ℝ)^(3/5:ℝ) := Real.one_le_rpow d1 (by norm_num)
  have tailcount := tuples (4*(D:ℝ)^(3/5:ℝ)) (by linarith) (J.image tail4) tailpos tailprod
  have rem' : (∑ c∈J,1/((c 0:ℝ)*c 1*c 2))≤
      (K*(4*(D:ℝ)^(3/5:ℝ))^(1+ε))*(H*((2*D:ℕ):ℝ)^η) :=
    rem.trans (mul_le_mul_of_nonneg_right tailcount (by positivity))
  have sumBound : (∑ v∈T,weight v)≤(A*((2*D:ℕ):ℝ)^η)*
      (2*(B*((2*D:ℕ):ℝ)^η)+((D:ℝ)^(4/5:ℝ)/D)*
        ((K*(4*(D:ℝ)^(3/5:ℝ))^(1+ε))*(H*((2*D:ℕ):ℝ)^η))) := by
    calc
      _ = _ := regroup.symm
      _ ≤ ∑ c∈J,(A*((2*D:ℕ):ℝ)^η)*(2/(∏ i,(c i:ℝ))+
          (D:ℝ)^(4/5:ℝ)/D*(1/((c 0:ℝ)*c 1*c 2))) := Finset.sum_le_sum each
      _ = (A*((2*D:ℕ):ℝ)^η)*(2*(∑ c∈J,1/(∏ i,(c i:ℝ)))+
          ((D:ℝ)^(4/5:ℝ)/D)*(∑ c∈J,1/((c 0:ℝ)*c 1*c 2))) := by
        rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
        congr 2
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left harm7 (by norm_num))
        (mul_le_mul_of_nonneg_left rem' (by positivity))) (by positivity)
  have power2 : ((2*D:ℕ):ℝ)^η=(2:ℝ)^η*(D:ℝ)^η := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2) dr.le]
  have power4 : (4*(D:ℝ)^(3/5:ℝ))^(1+ε)=(4:ℝ)^(1+ε)*(D:ℝ)^(3/5+3*ε/5) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (Real.rpow_nonneg dr.le _),←Real.rpow_mul dr.le]
    congr 2
    ring
  have mainpowers : (D:ℝ)^η*(D:ℝ)^η≤(D:ℝ)^(2/5+ε) := by
    rw [←Real.rpow_add dr]
    apply Real.rpow_le_rpow_of_exponent_le d1
    dsimp only [η]
    linarith only [ep]
  have ratio : (D:ℝ)^(4/5:ℝ)/D=(D:ℝ)^(-1/5:ℝ) := by
    calc
      _=(D:ℝ)^(4/5:ℝ)/(D:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _=(D:ℝ)^((4/5:ℝ)-1) := (Real.rpow_sub dr _ _).symm
      _=_ := by norm_num
  have remainderpowers : (D:ℝ)^η*((D:ℝ)^(-1/5:ℝ)*((D:ℝ)^(3/5+3*ε/5)*(D:ℝ)^η))=(D:ℝ)^(2/5+ε) := by
    rw [←Real.rpow_add dr,←Real.rpow_add dr,←Real.rpow_add dr]
    congr 1
    dsimp only [η]
    ring
  rw [power2,power4,ratio] at sumBound
  have analytic : (A*((2:ℝ)^η*(D:ℝ)^η))*(2*(B*((2:ℝ)^η*(D:ℝ)^η))+
      (D:ℝ)^(-1/5:ℝ)*((K*((4:ℝ)^(1+ε)*(D:ℝ)^(3/5+3*ε/5)))*(H*((2:ℝ)^η*(D:ℝ)^η))))≤C*(D:ℝ)^(2/5+ε) := by
    have main := mul_le_mul_of_nonneg_left mainpowers (show 0≤2*A*B*(2:ℝ)^η*(2:ℝ)^η by positivity)
    have remainder := congrArg (fun x : ℝ => (A*K*(4:ℝ)^(1+ε)*H*(2:ℝ)^η*(2:ℝ)^η)*x) remainderpowers
    dsimp only [C]
    nlinarith only [main,remainder]
  exact sumBound.trans analytic

end
end NoFourCircle.Arithmetic
