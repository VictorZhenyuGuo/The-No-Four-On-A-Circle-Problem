import NoFourOnACircleV3_3_ArithmeticDyadicPairs
import NoFourOnACircleV3_3_ArithmeticQuadrilateralRelations

/-! # The simultaneous congruences for small tau parameters -/
namespace NoFourCircle.Arithmetic
noncomputable section

/-- Two congruences whose first coefficients jointly generate the unit
ideal with the modulus force divisibility of every determinant. No choice
of a congruence slope is required. -/
theorem two_gaussian_congruences_determinant_dvd
    (m a b c d : GaussianInt) (u v : GaussianPair)
    (primitive : ∃ s t r : GaussianInt,s*a+t*b+r*m=1)
    (u₁ : m∣a*u.2-c*u.1) (u₂ : m∣b*u.2-d*u.1)
    (v₁ : m∣a*v.2-c*v.1) (v₂ : m∣b*v.2-d*v.1) :
    m∣gaussianDet u v := by
  obtain ⟨s,t,r,bez⟩ := primitive
  obtain ⟨h₁,hu₁⟩ := u₁
  obtain ⟨h₂,hu₂⟩ := u₂
  obtain ⟨k₁,hv₁⟩ := v₁
  obtain ⟨k₂,hv₂⟩ := v₂
  refine ⟨s*(u.1*k₁-v.1*h₁)+t*(u.1*k₂-v.1*h₂)+r*gaussianDet u v,?_⟩
  dsimp [gaussianDet]
  linear_combination -(u.1*v.2-u.2*v.1)*bez+
    s*u.1*hv₁-s*v.1*hu₁+t*u.1*hv₂-t*v.1*hu₂

theorem two_gaussian_congruences_product_count
    (S : Finset GaussianPair) (m a b c d : GaussianInt) (mn : m≠0) (P : ℕ)
    (coefficients : ∃ s t r : GaussianInt,s*a+t*b+r*m=1)
    (primitive : ∀ z∈S,IsCoprime z.1 z.2)
    (first : ∀ z∈S,m∣a*z.2-c*z.1)
    (second : ∀ z∈S,m∣b*z.2-d*z.1)
    (positive : ∀ z∈S,z.1≠0 ∧ z.2≠0)
    (product : ∀ z∈S,gaussianNorm z.1*gaussianNorm z.2≤P) :
    S.card*gaussianNorm m≤(P.log2+1)*(4*gaussianNorm m+93312*P) :=
  primitive_gaussian_product_count S m mn P primitive
    (fun u hu v hv => two_gaussian_congruences_determinant_dvd m a b c d u v
      coefficients (first u hu) (second u hu) (first v hv) (second v hv)) positive product

theorem gaussian_coprime_of_norm_coprime (a b : GaussianInt)
    (cop : (gaussianNorm a).Coprime (gaussianNorm b)) : IsCoprime a b := by
  have ad : a∣(gaussianNorm a:GaussianInt) := ⟨star a,gaussianNorm_cast a⟩
  have bd : b∣(gaussianNorm b:GaussianInt) := ⟨star b,gaussianNorm_cast b⟩
  exact ((natCoprime_gaussian _ _ cop).of_isCoprime_of_dvd_left ad).of_isCoprime_of_dvd_right bd

namespace GaussianQuadrilateralFactors

variable {a b c : GaussianInt} {e : Finset (Fin 5) → ℕ}

/-- The coefficients of the two congruences for `(sigma1,sigma3)` jointly
generate the unit ideal, as a consequence of the actual vertex primitivity. -/
theorem tau_coefficients_primitive (f : GaussianQuadrilateralFactors a b c e)
    (primitive : ∃ s₁ s₂ s₃ : GaussianInt,s₁*a+s₂*b+s₃*c=1) :
    ∃ s t r : GaussianInt,
      s*((e {2,3}:GaussianInt)*f.τ₁)+t*((e {0,3}:GaussianInt)*star f.τ₃)+
      r*((e {0,2,4}:GaussianInt)*star f.τ₂)=1 := by
  obtain ⟨s₁,s₂,s₃,bez⟩ := primitive
  refine ⟨(s₁+s₂+s₃)*f.σ₂*f.σ₃,-s₂*star f.σ₀*f.σ₃,
    -s₃*star f.σ₀*f.σ₂,?_⟩
  linear_combination bez-(s₁+s₂+s₃)*f.vertex₁+s₂*f.side₃+s₃*f.side₂

theorem sigma_pair_coprime (f : GaussianQuadrilateralFactors a b c e)
    (coprime : ∀ s t,¬s⊆t→¬t⊆s→Nat.Coprime (e s) (e t)) : IsCoprime f.σ₁ f.σ₃ := by
  apply gaussian_coprime_of_norm_coprime
  rw [f.norm₁,f.norm₃]
  exact coprime _ _ (by decide) (by decide)

theorem sigma_pair_congruences (f : GaussianQuadrilateralFactors a b c e)
    (ep : ∀ s,0<e s)
    (conjugate : (e {0,1}:GaussianInt)*star f.σ₁*f.τ₁+
      (e {0,3}:GaussianInt)*star f.σ₃*f.τ₃=(e {0,2,4}:GaussianInt)*star f.σ₂*f.τ₂) :
    (e {0,2,4}:GaussianInt)*star f.τ₂ ∣
      ((e {2,3}:GaussianInt)*f.τ₁)*f.σ₃-((e {1,2}:GaussianInt)*f.τ₃)*f.σ₁ ∧
    (e {0,2,4}:GaussianInt)*star f.τ₂ ∣
      ((e {0,3}:GaussianInt)*star f.τ₃)*f.σ₃-
        (-(e {0,1}:GaussianInt)*star f.τ₁)*f.σ₁ := by
  have side := (f.side_relations ep).2.1
  refine ⟨⟨star f.σ₀,?_⟩,⟨f.σ₂,?_⟩⟩
  · linear_combination side
  · have h:=congrArg star conjugate
    simp only [star_add,star_mul,star_natCast,star_star] at h
    linear_combination h

end GaussianQuadrilateralFactors
end
end NoFourCircle.Arithmetic
