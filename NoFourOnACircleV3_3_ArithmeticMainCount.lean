import NoFourOnACircleV3_3_ArithmeticMainModel
import NoFourOnACircleV3_3_ArithmeticSideEstimates
import NoFourOnACircleV3_3_ArithmeticSideEightEstimates

/-! # Summation of the HK6 main branch -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators
open SideParameters

/-- Gaussian integers of a fixed positive norm have subpower multiplicity. -/
theorem gaussian_norm_card_subpower (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,n≠0 → ∀ S : Finset GaussianInt,
      (∀ z∈S,gaussianNorm z=n) → (S.card:ℝ)≤C*(n:ℝ)^ε := by
  obtain ⟨C,cp,count⟩ := gaussian_divisor_card_subpower (ε/2) (by linarith)
  refine ⟨C,cp,fun n nn S norm => ?_⟩
  have bound := count (n:GaussianInt) (by exact_mod_cast nn) S (by
    intro z hz
    refine ⟨star z,?_⟩
    rw [←gaussianNorm_cast,norm z hz])
  rw [gaussianNorm_natCast,Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg n)] at bound
  norm_num only [Nat.cast_ofNat] at bound
  simpa only [show (2:ℝ)*(ε/2)=ε by ring] using bound

/-- Four sigmas of four prescribed norms in a common positive box still
have subpower total multiplicity. -/
theorem sigma_tuple_card_subpower (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,∀ v : Fin 4 → ℕ,
      (∀ i,0<v i ∧ v i≤N) → ∀ S : Finset SigmaTuple,
      (∀ s∈S,∀ i,gaussianNorm (s i)=v i) → (S.card:ℝ)≤C*(N:ℝ)^ε := by
  classical
  obtain ⟨C,cp,count⟩ := gaussian_norm_card_subpower (ε/4) (by linarith)
  refine ⟨C^4,pow_pos cp _,fun N v bounds S norms => ?_⟩
  let T (i : Fin 4) := S.image (fun s => s i)
  have cover : S⊆Fintype.piFinset T := by
    intro s hs
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ hs)
  have each (i : Fin 4) : ((T i).card:ℝ)≤C*(N:ℝ)^(ε/4) := by
    have raw := count (v i) (bounds i).1.ne' (T i) (by
      intro z hz
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
      exact norms s hs i)
    exact raw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast (bounds i).2) (by linarith)) cp.le)
  have cards : (S.card:ℝ)≤∏ i : Fin 4,((T i).card:ℝ) := by
    have h := Finset.card_le_card cover
    rw [Fintype.card_piFinset] at h
    exact_mod_cast h
  have product := Finset.prod_le_prod
    (fun i (_ : i∈(Finset.univ : Finset (Fin 4))) => Nat.cast_nonneg (T i).card)
    (fun i _ => each i)
  have eq : (∏ _i : Fin 4,C*(N:ℝ)^(ε/4))=C^4*(N:ℝ)^ε := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num
  exact cards.trans (product.trans_eq eq)

/-- The complement of the HK7 range lies in the simplified HK8 range. -/
theorem side_product_alternative (v : SideParameters) (good : Good v) (D : ℕ) (dp : 0<D)
    (upper : area v 4≤2*D)
    (large : ¬(v 0:ℝ)*v 2*(v 9:ℝ)^2≤(D:ℝ)^(3/2:ℝ)) :
    ((v 5*v 6*v 7*v 8:ℕ):ℝ)≤4*(D:ℝ)^(1/2:ℝ) := by
  have dr : (0:ℝ)<D := by exact_mod_cast dp
  have a0 := (area_le_total v good.2.2 0).trans upper
  have a2 := (area_le_total v good.2.2 2).trans upper
  have prod := Nat.mul_le_mul a0 a2
  have total : ((v 0:ℝ)*v 2*(v 9:ℝ)^2)*((v 5*v 6*v 7*v 8:ℕ):ℝ)≤4*(D:ℝ)^2 := by
    have h : (area v 0:ℝ)*(area v 2:ℝ)≤(2*(D:ℝ))*(2*(D:ℝ)) := by exact_mod_cast prod
    change ((v 0*v 5*v 6*v 9:ℕ):ℝ)*((v 2*v 7*v 8*v 9:ℕ):ℝ)≤_ at h
    push_cast at h ⊢
    nlinarith only [h]
  have mid : (D:ℝ)^(3/2:ℝ)*((v 5*v 6*v 7*v 8:ℕ):ℝ)≤4*(D:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge large)) (by positivity)).trans total
  have powers : (D:ℝ)^(3/2:ℝ)*(4*(D:ℝ)^(1/2:ℝ))=4*(D:ℝ)^2 := by
    calc
      _ = 4*((D:ℝ)^(3/2:ℝ)*(D:ℝ)^(1/2:ℝ)) := by ring
      _ = 4*(D:ℝ)^((3/2:ℝ)+1/2) := by rw [Real.rpow_add dr]
      _ = _ := by norm_num
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos dr (3/2:ℝ))).mp
  rwa [powers]

/-- HK7 and HK8 together bound all normalized nonsymmetric parameters. -/
theorem side_weight_sum (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ D : ℕ,0<D → ∀ T : Finset SideParameters,
      (∀ v∈T,Good v) → (∀ v∈T,D≤area v 4 ∧ area v 4≤2*D) →
      (∀ v∈T,area v 2≠area v 1 ∧ area v 2≠area v 3) →
      (∑ v∈T,weight v)≤C*(D:ℝ)^(1/2+ε) := by
  obtain ⟨A,ap,hk7⟩ := hk7_weight_sum ε ep
  obtain ⟨B,bp,hk8⟩ := hk8_weight_sum ε ep
  refine ⟨A+B,add_pos ap bp,fun D dp T good range nonsym => ?_⟩
  classical
  let P := fun v : SideParameters => (v 0:ℝ)*v 2*(v 9:ℝ)^2≤(D:ℝ)^(3/2:ℝ)
  have first := hk7 D dp (T.filter P)
    (fun v hv => good v (Finset.mem_filter.mp hv).1)
    (fun v hv => range v (Finset.mem_filter.mp hv).1)
    (fun v hv => nonsym v (Finset.mem_filter.mp hv).1)
    (fun v hv => (Finset.mem_filter.mp hv).2)
  have second := hk8 D dp (T.filter (fun v => ¬P v))
    (fun v hv => good v (Finset.mem_filter.mp hv).1)
    (fun v hv => range v (Finset.mem_filter.mp hv).1)
    (fun v hv => side_product_alternative v (good v (Finset.mem_filter.mp hv).1) D dp
      (range v (Finset.mem_filter.mp hv).1).2 (Finset.mem_filter.mp hv).2)
  have sum := Finset.sum_filter_add_sum_filter_not T P weight
  nlinarith only [first,second,sum]

/-- Actual finite main-branch parameter families satisfy the full HK6
summed bound. The only inputs are their algebraic model and size ranges. -/
theorem main_parameter_count (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ D R : ℕ,0<D → ∀ S : Finset MainPoint,
      (∀ q∈S,MainModel q) →
      (∀ q∈S,D≤area q.1 4 ∧ area q.1 4≤2*D) →
      (∀ q∈S,area q.1 2≠area q.1 1 ∧ area q.1 2≠area q.1 3) →
      (∀ q∈S,gaussianNorm (mainMiddle q)≤R) →
      (∀ q∈S,mainWeight q.1≤R) →
      (S.card:ℝ)≤C*R*(D:ℝ)^(1/2+ε) := by
  let η := ε/2
  have hp : 0<η := div_pos ep (by norm_num)
  obtain ⟨K,kp,sigmas⟩ := sigma_tuple_card_subpower η hp
  obtain ⟨B,bp,weights⟩ := side_weight_sum η hp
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
    _ ≤ (20*(R:ℝ)*K*((2*D:ℕ):ℝ)^η)*(B*(D:ℝ)^(1/2+η)) :=
      mul_le_mul_of_nonneg_left wb (by positivity)
    _ = (20*K*(2:ℝ)^η*B)*R*(D:ℝ)^(1/2+ε) := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2) dr.le]
      have powers : (D:ℝ)^η*(D:ℝ)^(1/2+η)=(D:ℝ)^(1/2+ε) := by
        rw [←Real.rpow_add dr]
        congr 1
        dsimp only [η]
        ring
      linear_combination (20*(R:ℝ)*K*(2:ℝ)^η*B)*powers

end
end NoFourCircle.Arithmetic
