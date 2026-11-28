import NoFourOnACircleV3_3_ArithmeticGaussianFractions
import NoFourOnACircleV3_3_ArithmeticFactorizations

/-! # Subpower multiplicity of the three tau norm factorizations -/
namespace NoFourCircle.Arithmetic
noncomputable section

abbrev TauFactor := ℕ×ℕ×GaussianInt

def tauFactorWeight (t : TauFactor) : ℕ := t.1*t.2.1*gaussianNorm t.2.2

/-- Two ordinary factors and one Gaussian factor of prescribed norm
product have subpower multiplicity. The Gaussian factor divides the whole
ordinary product, so no summation over representations is needed. -/
theorem tau_factor_card_subpower (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,n≠0→∀ S : Finset TauFactor,
      (∀ t∈S,tauFactorWeight t=n)→(S.card:ℝ)≤C*(n:ℝ)^ε := by
  classical
  obtain ⟨C,cp,cb⟩ := divisor_card_pow_subpower 2 (ε/2) (by linarith)
  obtain ⟨K,kp,kb⟩ := gaussian_divisor_card_subpower (ε/4) (by linarith)
  refine ⟨C*K,mul_pos cp kp,?_⟩
  intro n nn S weight
  let G := S.image (fun t => t.2.2)
  have gd (z : GaussianInt) (hz : z∈G) : z∣(n:GaussianInt) := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    have h : (t.1:GaussianInt)*t.2.1*(gaussianNorm t.2.2:GaussianInt)=(n:GaussianInt) := by
      exact_mod_cast weight t ht
    rw [gaussianNorm_cast] at h
    exact ⟨(t.1:GaussianInt)*t.2.1*star t.2.2,by linear_combination -h⟩
  have cover : S⊆n.divisors×ˢ(n.divisors×ˢG) := by
    intro t ht
    have h := weight t ht
    change t.1*t.2.1*gaussianNorm t.2.2=n at h
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,nn⟩,
      Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,nn⟩,Finset.mem_image_of_mem _ ht⟩⟩
    · rw [← h]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · rw [← h]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have card : (S.card:ℝ)≤(n.divisors.card:ℝ)^2*(G.card:ℝ) := by
    have h:=Finset.card_le_card cover
    simp only [Finset.card_product] at h
    have hc : (S.card:ℝ)≤(n.divisors.card:ℝ)*((n.divisors.card:ℝ)*G.card) := by exact_mod_cast h
    nlinarith only [hc]
  have gb := kb (n:GaussianInt) (by exact_mod_cast nn) G gd
  have ge : (gaussianNorm (n:GaussianInt):ℝ)^(ε/4)=(n:ℝ)^(ε/2) := by
    rw [gaussianNorm_natCast,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg n)]
    congr 1
    norm_num
    ring
  rw [ge] at gb
  have prod := mul_le_mul (cb n nn) gb (Nat.cast_nonneg G.card)
    (by positivity : 0≤C*(n:ℝ)^(ε/2))
  have total : (C*(n:ℝ)^(ε/2))*(K*(n:ℝ)^(ε/2))=(C*K)*(n:ℝ)^ε := by
    rw [mul_mul_mul_comm,← Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero nn)]
    congr 2
    ring
  exact card.trans (prod.trans_eq total)

abbrev TauConfiguration := Fin 3 → TauFactor

/-- For fixed three norm products, all three tau factorizations together
still have subpower multiplicity, uniformly below a common bound. -/
theorem tau_configuration_card_subpower (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ N : ℕ,∀ v : Fin 3 → ℕ,
      (∀ i,0<v i ∧ v i≤N)→∀ S : Finset TauConfiguration,
      (∀ t∈S,∀ i,tauFactorWeight (t i)=v i)→(S.card:ℝ)≤C*(N:ℝ)^ε := by
  classical
  obtain ⟨C,cp,cb⟩ := tau_factor_card_subpower (ε/3) (by linarith)
  refine ⟨C^3,pow_pos cp _,?_⟩
  intro N v vb S values
  let T (i : Fin 3) := S.image (fun t => t i)
  have cover : S⊆Fintype.piFinset T := by
    intro t ht
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ ht)
  have each (i : Fin 3) : ((T i).card:ℝ)≤C*(N:ℝ)^(ε/3) := by
    have b := cb (v i) (vb i).1.ne' (T i) (by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
      exact values s hs i)
    have vn : (v i:ℝ)≤N := by exact_mod_cast (vb i).2
    exact b.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) vn (by linarith)) cp.le)
  have count : (S.card:ℝ)≤∏ i : Fin 3,((T i).card:ℝ) := by
    have h:=Finset.card_le_card cover
    rw [Fintype.card_piFinset] at h
    exact_mod_cast h
  have multiplied := Finset.prod_le_prod
    (fun i (_ : i∈(Finset.univ : Finset (Fin 3))) => Nat.cast_nonneg (T i).card)
    (fun i _ => each i)
  have prod_eq : (∏ _i : Fin 3,C*(N:ℝ)^(ε/3))=C^3*(N:ℝ)^ε := by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num
  exact count.trans (multiplied.trans_eq prod_eq)

end
end NoFourCircle.Arithmetic
