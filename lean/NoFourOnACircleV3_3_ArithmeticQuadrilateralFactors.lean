import NoFourOnACircleV3_3_ArithmeticGaussianParametrization
import NoFourOnACircleV3_3_ArithmeticSideDivisibility

/-! # Gaussian factors attached to the simultaneous area decomposition -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

/-- The linear dependence and the matching norm dependence give the
three equal circumcentre fractions, before any cancellation. -/
theorem gaussian_weighted_cyclic_relations (a b c : GaussianInt) (d₀ d₁ d₂ d₃ : ℕ)
    (area : d₀+d₂=d₁+d₃)
    (linear : (d₁:GaussianInt)*a+(d₃:GaussianInt)*c=(d₂:GaussianInt)*b)
    (norm : d₁*gaussianNorm a+d₃*gaussianNorm c=d₂*gaussianNorm b) :
    (d₂:GaussianInt)*b*star (b-c)=(d₁:GaussianInt)*a*star (a-c) ∧
    (d₂:GaussianInt)*b*star (a-b)=(d₃:GaussianInt)*c*star (a-c) ∧
    d₁*d₃*gaussianNorm (a-c)=d₀*d₂*gaussianNorm b := by
  have normg : (d₁:GaussianInt)*(gaussianNorm a:GaussianInt)+
      (d₃:GaussianInt)*(gaussianNorm c:GaussianInt)=
      (d₂:GaussianInt)*(gaussianNorm b:GaussianInt) := by exact_mod_cast norm
  rw [gaussianNorm_cast,gaussianNorm_cast,gaussianNorm_cast] at normg
  have areag : (d₀:GaussianInt)+(d₂:GaussianInt)=(d₁:GaussianInt)+(d₃:GaussianInt) := by
    exact_mod_cast area
  refine ⟨?_,?_,?_⟩
  · rw [star_sub,star_sub]
    linear_combination -normg+star c*linear
  · rw [star_sub,star_sub]
    linear_combination normg-star a*linear
  · have h : (d₁:GaussianInt)*d₃*(gaussianNorm (a-c):GaussianInt)=
        (d₀:GaussianInt)*d₂*(gaussianNorm b:GaussianInt) := by
      rw [gaussianNorm_cast,gaussianNorm_cast,star_sub]
      have barlin := congrArg star linear
      simp only [star_add,star_mul,star_natCast] at barlin
      linear_combination ((d₁:GaussianInt)+d₃)*normg-
        ((d₁:GaussianInt)*star a+(d₃:GaussianInt)*star c)*linear-
        (d₂:GaussianInt)*b*barlin-(d₂:GaussianInt)*b*star b*areag
    exact_mod_cast h

/-- The seven Gaussian parameters in HK's six side factorizations. -/
structure GaussianQuadrilateralFactors (a b c : GaussianInt) (e : Finset (Fin 5) → ℕ) where
  σ₀ : GaussianInt
  σ₁ : GaussianInt
  σ₂ : GaussianInt
  σ₃ : GaussianInt
  τ₁ : GaussianInt
  τ₂ : GaussianInt
  τ₃ : GaussianInt
  norm₀ : gaussianNorm σ₀=e {0}
  norm₁ : gaussianNorm σ₁=e {1}
  norm₂ : gaussianNorm σ₂=e {2}
  norm₃ : gaussianNorm σ₃=e {3}
  vertex₁ : a=(e {2,3}:GaussianInt)*σ₂*σ₃*τ₁
  vertex₂ : b=(e {1,3,4}:GaussianInt)*σ₁*σ₃*τ₂
  vertex₃ : c=(e {1,2}:GaussianInt)*σ₁*σ₂*τ₃
  side₁ : b-c=(e {0,1}:GaussianInt)*star σ₀*σ₁*star τ₁
  side₂ : a-c=(e {0,2,4}:GaussianInt)*star σ₀*σ₂*star τ₂
  side₃ : a-b=(e {0,3}:GaussianInt)*star σ₀*σ₃*star τ₃

/-- Existence of all six side factorizations, using only the simultaneous
integer decomposition, the two cyclic linear identities, and primitivity
of the three Gaussian vertices. -/
theorem nonempty_gaussianQuadrilateralFactors
    (d : Fin 5 → ℕ) (e : Finset (Fin 5) → ℕ)
    (ep : ∀ a,0<e a)
    (reconstruct : ∀ j,d j=∏ a∈Finset.univ.filter (fun a : Finset (Fin 5) => j∈a),e a)
    (coprime : ∀ a b,¬a⊆b→¬b⊆a→Nat.Coprime (e a) (e b))
    (support : ∀ a,a∉quadrilateralFactorSets→e a=1)
    (even : d 0+d 2=d 4) (odd : d 1+d 3=d 4)
    (a b c : GaussianInt) (bn : b≠0)
    (linear : (d 1:GaussianInt)*a+(d 3:GaussianInt)*c=(d 2:GaussianInt)*b)
    (norm : d 1*gaussianNorm a+d 3*gaussianNorm c=d 2*gaussianNorm b)
    (primitive : ∃ s₁ s₂ s₃ : GaussianInt,s₁*a+s₂*b+s₃*c=1) :
    Nonempty (GaussianQuadrilateralFactors a b c e) := by
  obtain ⟨v₁,v₂,v₃,s₁,s₂,s₃⟩ := quadrilateral_side_divisibility d e ep reconstruct
    coprime support even odd a b c linear
  obtain ⟨β₁,v₁⟩ := v₁
  obtain ⟨β₂,v₂⟩ := v₂
  obtain ⟨β₃,v₃⟩ := v₃
  obtain ⟨β₀₁,s₁⟩ := s₁
  obtain ⟨β₀₂,s₂⟩ := s₂
  obtain ⟨β₀₃,s₃⟩ := s₃
  obtain ⟨h0,h1,h2,h3,_⟩ := quadrilateral_factor_products d e reconstruct support
  obtain ⟨cross₁,cross₃,normcross⟩ := gaussian_weighted_cyclic_relations a b c
    (d 0) (d 1) (d 2) (d 3) (even.trans odd.symm) linear norm
  have enz (s : Finset (Fin 5)) : (e s:GaussianInt)≠0 := by exact_mod_cast (ep s).ne'
  have crossβ₁ : star β₀₁*((e {2}:GaussianInt)*β₂)=
      star β₀₂*((e {1}:GaussianInt)*β₁) := by
    apply mul_left_cancel₀ (show ((e {1,2}:GaussianInt)*e {2,3}*e {0,2,4}*
      e {1,3,4}*e {0,1}*e Finset.univ)≠0 by simp only [ne_eq,mul_eq_zero];tauto)
    rw [s₁,s₂,v₁,v₂,h1,h2] at cross₁
    simp only [star_mul,star_natCast,Nat.cast_mul] at cross₁
    linear_combination cross₁
  have crossβ₃ : star β₀₃*((e {2}:GaussianInt)*β₂)=
      star β₀₂*((e {3}:GaussianInt)*β₃) := by
    apply mul_left_cancel₀ (show ((e {1,2}:GaussianInt)*e {2,3}*e {0,2,4}*
      e {1,3,4}*e {0,3}*e Finset.univ)≠0 by simp only [ne_eq,mul_eq_zero];tauto)
    rw [s₃,s₂,v₂,v₃,h2,h3] at cross₃
    simp only [star_mul,star_natCast,Nat.cast_mul] at cross₃
    linear_combination cross₃
  have normβ : e {1}*e {3}*gaussianNorm (star β₀₂)=
      e {0}*e {2}*gaussianNorm β₂ := by
    rw [gaussianNorm_star]
    apply Nat.eq_of_mul_eq_mul_left (show
      0<e {0,1}*e {0,3}*e {1,2}*e {2,3}*e {1,3,4}^2*e {0,2,4}^2*e Finset.univ^2 by
      repeat' first | apply mul_pos | apply pow_pos | apply ep)
    rw [s₂,v₂,h0,h1,h2,h3] at normcross
    simp only [map_mul,gaussianNorm_natCast] at normcross
    nlinarith only [normcross]
  have pb : ∃ t₁ t₂ t₃ : GaussianInt,t₁*β₁+t₂*β₂+t₃*β₃=1 := by
    obtain ⟨t₁,t₂,t₃,bez⟩ := primitive
    exact ⟨t₁*(e {2,3}:GaussianInt),t₂*(e {1,3,4}:GaussianInt),
      t₃*(e {1,2}:GaussianInt),by rw [v₁,v₂,v₃] at bez;linear_combination bez⟩
  have b₂ : β₂≠0 := by intro eq;apply bn;rw [v₂,eq,mul_zero]
  have c₀ : (e {0}).Coprime (e {1}*e {2}*e {3}) := by
    repeat' apply Nat.Coprime.mul_right
    all_goals exact coprime _ _ (by decide) (by decide)
  obtain ⟨σ₀,σ₁,σ₂,σ₃,τ₁,τ₂,τ₃,n₀,n₁,n₂,n₃,f₁,f₂,f₃,g₁,g₂,g₃⟩ :=
    gaussian_three_fraction_parametrization (star β₀₁) (star β₀₂) (star β₀₃)
      β₁ β₂ β₃ (e {0}) (e {1}) (e {2}) (e {3})
      (ep _) (ep _) (ep _) (ep _) b₂ c₀
      (coprime _ _ (by decide) (by decide)) (coprime _ _ (by decide) (by decide))
      (coprime _ _ (by decide) (by decide)) crossβ₁ crossβ₃ normβ pb
  refine ⟨⟨σ₀,σ₁,σ₂,σ₃,τ₁,τ₂,τ₃,n₀,n₁,n₂,n₃,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [v₁,f₁];ring
  · rw [v₂,f₂];ring
  · rw [v₃,f₃];ring
  · have h := congrArg star g₁
    simp only [star_star,star_mul] at h
    rw [s₁,h];ring
  · have h := congrArg star g₂
    simp only [star_star,star_mul] at h
    rw [s₂,h];ring
  · have h := congrArg star g₃
    simp only [star_star,star_mul] at h
    rw [s₃,h];ring

end
end NoFourCircle.Arithmetic
