import NoFourOnACircleV3_3_ArithmeticMainCount
import NoFourOnACircleV3_3_ArithmeticSharpSeven
import NoFourOnACircleV3_3_ArithmeticSharpEight

/-! # The optimized HK main-parameter estimate -/
namespace NoFourCircle.Arithmetic
noncomputable section
open SideParameters
open scoped BigOperators

/-- The complement of the HK7 range lies in the optimized HK8 range. -/
theorem sharp_side_product_alternative (v : SideParameters) (good : Good v) (D : ℕ) (dp : 0<D)
    (upper : area v 4≤2*D)
    (large : ¬(v 0:ℝ)*v 2*(v 9:ℝ)^2≤(D:ℝ)^(7/5:ℝ)) :
    ((v 5*v 6*v 7*v 8:ℕ):ℝ)≤4*(D:ℝ)^(3/5:ℝ) := by
  have dr : (0:ℝ)<D := by exact_mod_cast dp
  have a0 := (area_le_total v good.2.2 0).trans upper
  have a2 := (area_le_total v good.2.2 2).trans upper
  have prod := Nat.mul_le_mul a0 a2
  have total : ((v 0:ℝ)*v 2*(v 9:ℝ)^2)*((v 5*v 6*v 7*v 8:ℕ):ℝ)≤4*(D:ℝ)^2 := by
    have h : (area v 0:ℝ)*(area v 2:ℝ)≤(2*(D:ℝ))*(2*(D:ℝ)) := by exact_mod_cast prod
    change ((v 0*v 5*v 6*v 9:ℕ):ℝ)*((v 2*v 7*v 8*v 9:ℕ):ℝ)≤_ at h
    push_cast at h ⊢
    nlinarith only [h]
  have mid : (D:ℝ)^(7/5:ℝ)*((v 5*v 6*v 7*v 8:ℕ):ℝ)≤4*(D:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge large)) (by positivity)).trans total
  have powers : (D:ℝ)^(7/5:ℝ)*(4*(D:ℝ)^(3/5:ℝ))=4*(D:ℝ)^2 := by
    calc
      _ = 4*((D:ℝ)^(7/5:ℝ)*(D:ℝ)^(3/5:ℝ)) := by ring
      _ = 4*(D:ℝ)^((7/5:ℝ)+3/5) := by rw [Real.rpow_add dr]
      _ = _ := by norm_num
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos dr (7/5:ℝ))).mp
  rwa [powers]

/-- HK7 and HK8 together bound all normalized nonsymmetric parameters. -/
theorem sharp_side_weight_sum (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ D : ℕ,0<D → ∀ T : Finset SideParameters,
      (∀ v∈T,Good v) → (∀ v∈T,D≤area v 4 ∧ area v 4≤2*D) →
      (∀ v∈T,area v 2≠area v 1 ∧ area v 2≠area v 3) →
      (∑ v∈T,weight v)≤C*(D:ℝ)^(2/5+ε) := by
  obtain ⟨A,ap,hk7⟩ := hk7_sharp_weight_sum ε ep
  obtain ⟨B,bp,hk8⟩ := hk8_sharp_weight_sum ε ep
  refine ⟨A+B,add_pos ap bp,fun D dp T good range nonsym => ?_⟩
  classical
  let P := fun v : SideParameters => (v 0:ℝ)*v 2*(v 9:ℝ)^2≤(D:ℝ)^(7/5:ℝ)
  have first := hk7 D dp (T.filter P)
    (fun v hv => good v (Finset.mem_filter.mp hv).1)
    (fun v hv => range v (Finset.mem_filter.mp hv).1)
    (fun v hv => nonsym v (Finset.mem_filter.mp hv).1)
    (fun v hv => (Finset.mem_filter.mp hv).2)
  have second := hk8 D dp (T.filter (fun v => ¬P v))
    (fun v hv => good v (Finset.mem_filter.mp hv).1)
    (fun v hv => range v (Finset.mem_filter.mp hv).1)
    (fun v hv => sharp_side_product_alternative v (good v (Finset.mem_filter.mp hv).1) D dp
      (range v (Finset.mem_filter.mp hv).1).2 (Finset.mem_filter.mp hv).2)
  have sum := Finset.sum_filter_add_sum_filter_not T P weight
  nlinarith only [first,second,sum]

/-- Actual finite main-branch parameter families satisfy the full HK6
summed bound. The only inputs are their algebraic model and size ranges. -/
theorem sharp_main_parameter_count (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ D R : ℕ,0<D → ∀ S : Finset MainPoint,
      (∀ q∈S,MainModel q) →
      (∀ q∈S,D≤area q.1 4 ∧ area q.1 4≤2*D) →
      (∀ q∈S,area q.1 2≠area q.1 1 ∧ area q.1 2≠area q.1 3) →
      (∀ q∈S,gaussianNorm (mainMiddle q)≤R) →
      (∀ q∈S,mainWeight q.1≤R) →
      (S.card:ℝ)≤C*R*(D:ℝ)^(2/5+ε) := by
  let η := ε/2
  have hp : 0<η := div_pos ep (by norm_num)
  obtain ⟨K,kp,sigmas⟩ := sigma_tuple_card_subpower η hp
  obtain ⟨B,bp,weights⟩ := sharp_side_weight_sum η hp
  refine ⟨20*K*(2:ℝ)^η*B,by positivity,fun D R dp S model range nonsym norm branch => ?_⟩
  classical
  have dr : (0:ℝ)<D := by exact_mod_cast dp
  let J := S.image Prod.fst
  have info (v) (hv : v∈J) : Good v ∧ (D≤area v 4 ∧ area v 4≤2*D) ∧
      (area v 2≠area v 1 ∧ area v 2≠area v 3) ∧ mainWeight v≤R := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(model q hq).good,range q hq,nonsym q hq,branch q hq⟩
  have each (v) (hv : v∈J) : ((S.filter (fun q => q.1=v)).card:ℝ)≤
      (20*(R:ℝ)*K*((2*D:ℕ):ℝ)^η)*weight v := by
    let F := S.filter (fun q => q.1=v)
    let U := F.image (fun q => q.2.1)
    let nv : Fin 4 → ℕ := ![v 0,v 1,v 2,v 3]
    have cb (i : Fin 11) : 0<v i ∧ v i≤2*D :=
      ⟨(info v hv).1.1 i,(coordinate_le_total v (info v hv).1 i).trans (info v hv).2.1.2⟩
    have nb (i : Fin 4) : 0<nv i ∧ nv i≤2*D := by
      fin_cases i
      · exact cb 0
      · exact cb 1
      · exact cb 2
      · exact cb 3
    have sn (s) (hs : s∈U) (i : Fin 4) : gaussianNorm (s i)=nv i := by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hs
      have m := model q (Finset.mem_filter.mp hq).1
      have eq := (Finset.mem_filter.mp hq).2
      fin_cases i
      · exact m.norm0.trans (congrFun eq 0)
      · exact m.norm1.trans (congrFun eq 1)
      · exact m.norm2.trans (congrFun eq 2)
      · exact m.norm3.trans (congrFun eq 3)
    have scount := sigmas (2*D) nv nb U sn
    have fiber (s) (_hs : s∈U) : ((F.filter (fun q => q.2.1=s)).card:ℝ)≤20*(R:ℝ)*weight v :=
      main_fixed_sigma_count _ v s R
        (fun q hq => model q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2,(Finset.mem_filter.mp hq).2⟩)
        (fun q hq => norm q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (info v hv).2.2.2
    have cards : (F.card:ℝ)=∑ s∈U,((F.filter (fun q => q.2.1=s)).card:ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image (fun q : MainPoint => q.2.1) F
    calc
      _ = _ := cards
      _ ≤ ∑ _s∈U,20*(R:ℝ)*weight v := Finset.sum_le_sum fiber
      _ = (U.card:ℝ)*(20*(R:ℝ)*weight v) := by simp
      _ ≤ (K*((2*D:ℕ):ℝ)^η)*(20*(R:ℝ)*weight v) :=
        mul_le_mul_of_nonneg_right scount (by dsimp only [weight];positivity)
      _ = _ := by ring
  have card : (S.card:ℝ)=∑ v∈J,((S.filter (fun q => q.1=v)).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image Prod.fst S
  have wb := weights D dp J (fun v hv => (info v hv).1)
    (fun v hv => (info v hv).2.1) (fun v hv => (info v hv).2.2.1)
  calc
    _ = _ := card
    _ ≤ ∑ v∈J,(20*(R:ℝ)*K*((2*D:ℕ):ℝ)^η)*weight v := Finset.sum_le_sum each
    _ = (20*(R:ℝ)*K*((2*D:ℕ):ℝ)^η)*(∑ v∈J,weight v) := by rw [Finset.mul_sum]
    _ ≤ (20*(R:ℝ)*K*((2*D:ℕ):ℝ)^η)*(B*(D:ℝ)^(2/5+η)) :=
      mul_le_mul_of_nonneg_left wb (by positivity)
    _ = (20*K*(2:ℝ)^η*B)*R*(D:ℝ)^(2/5+ε) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2) dr.le]
      have powers : (D:ℝ)^η*(D:ℝ)^(2/5+η)=(D:ℝ)^(2/5+ε) := by
        rw [←Real.rpow_add dr]
        congr 1
        dsimp only [η]
        ring
      linear_combination (20*(R:ℝ)*K*(2:ℝ)^η*B)*powers

end
end NoFourCircle.Arithmetic
