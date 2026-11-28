import NoFourOnACircleV3_3_ArithmeticGaussianSplitting

/-! # The common Gaussian fraction in a cyclic quadrilateral -/
namespace NoFourCircle.Arithmetic
noncomputable section

@[simp] theorem gaussianNorm_star (z : GaussianInt) : gaussianNorm (star z)=gaussianNorm z := by
  simp only [gaussianNorm,MonoidHom.coe_mk,OneHom.coe_mk,Zsqrtd.norm_conj]

/-- Removing the common divisor from the middle of three equal fractions,
then using a primitive denominator triple, determines the exact norms of
the reduced numerator and denominator. -/
theorem gaussian_three_fraction_reduction
    (x₁ x₂ x₃ β₁ β₂ β₃ : GaussianInt) (e₀ e₁ e₂ e₃ : ℕ)
    (p₀ : 0<e₀) (p₁ : 0<e₁) (p₂ : 0<e₂) (p₃ : 0<e₃) (b₂ : β₂≠0)
    (cop : e₀.Coprime (e₁*e₂*e₃))
    (eq₁ : x₁*((e₂:GaussianInt)*β₂)=x₂*((e₁:GaussianInt)*β₁))
    (eq₃ : x₃*((e₂:GaussianInt)*β₂)=x₂*((e₃:GaussianInt)*β₃))
    (normeq : e₁*e₃*gaussianNorm x₂=e₀*e₂*gaussianNorm β₂)
    (primitive : ∃ s₁ s₂ s₃ : GaussianInt,s₁*β₁+s₂*β₂+s₃*β₃=1) :
    ∃ a b : GaussianInt,b≠0 ∧ IsCoprime a b ∧
      gaussianNorm a=e₀ ∧ gaussianNorm b=e₁*e₂*e₃ ∧
      b∣((e₁*e₂*e₃:ℕ):GaussianInt) ∧
      b*x₁=a*((e₁:GaussianInt)*β₁) ∧
      b*x₂=a*((e₂:GaussianInt)*β₂) ∧
      b*x₃=a*((e₃:GaussianInt)*β₃) := by
  have den : (e₂:GaussianInt)*β₂≠0 := mul_ne_zero (by exact_mod_cast p₂.ne') b₂
  obtain ⟨δ,b,a,dn,de,ne,copab⟩ :=
    exists_primitive_gaussian_factors ((e₂:GaussianInt)*β₂) x₂ den
  have bn : b≠0 := by intro eq;apply den;rw [de,eq,mul_zero]
  have f₁ : b*x₁=a*((e₁:GaussianInt)*β₁) := by
    apply mul_left_cancel₀ dn
    linear_combination eq₁-x₁*de+((e₁:GaussianInt)*β₁)*ne
  have f₂ : b*x₂=a*((e₂:GaussianInt)*β₂) := by
    rw [de,ne];ring
  have f₃ : b*x₃=a*((e₃:GaussianInt)*β₃) := by
    apply mul_left_cancel₀ dn
    linear_combination eq₃-x₃*de+((e₃:GaussianInt)*β₃)*ne
  have bd := gaussian_common_denominator_dvd a b x₁ x₂ x₃ β₁ β₂ β₃ e₁ e₂ e₃
    copab.symm f₁ f₂ f₃ primitive
  have nd : 0<gaussianNorm δ := Nat.pos_of_ne_zero ((gaussianNorm_eq_zero δ).not.mpr dn)
  have ndn : e₂^2*gaussianNorm β₂=gaussianNorm δ*gaussianNorm b := by
    simpa only [map_mul,gaussianNorm_natCast] using congrArg gaussianNorm de
  have nn : gaussianNorm x₂=gaussianNorm δ*gaussianNorm a := by
    simpa only [map_mul] using congrArg gaussianNorm ne
  have ratio : gaussianNorm a*(e₁*e₂*e₃)=e₀*gaussianNorm b := by
    apply Nat.eq_of_mul_eq_mul_left nd
    nlinarith only [congrArg (fun n : ℕ => e₂*n) normeq,
      congrArg (fun n : ℕ => e₁*e₂*e₃*n) nn,
      congrArg (fun n : ℕ => e₀*n) ndn]
  obtain ⟨an,bnn⟩ := reduced_gaussian_norm_ratio a b e₀ (e₁*e₂*e₃) bn p₀
    (mul_pos (mul_pos p₁ p₂) p₃) copab.symm cop bd ratio
  exact ⟨a,b,bn,copab.symm,an,bnn,bd,f₁,f₂,f₃⟩

/-- One denominator factor cancels from the common fraction; the other
coprime factors divide the corresponding vertex. -/
theorem gaussian_fraction_component (a y w x β : GaussianInt)
    (yn : y≠0) (wn : w≠0) (wa : IsCoprime w a) (wy : IsCoprime w (star y))
    (eq : (w*y)*x=a*(gaussianNorm y:GaussianInt)*β) :
    ∃ τ : GaussianInt,β=w*τ ∧ x=a*star y*τ := by
  have reduced : w*x=(a*star y)*β := by
    apply mul_left_cancel₀ yn
    rw [gaussianNorm_cast] at eq
    linear_combination eq
  have bd : w∣β := (wa.mul_right wy).dvd_of_dvd_mul_left ⟨x,reduced.symm⟩
  obtain ⟨τ,be⟩ := bd
  refine ⟨τ,be,?_⟩
  apply mul_left_cancel₀ wn
  linear_combination reduced+(a*star y)*be

/-- Full factorization of three equal Gaussian fractions. This is the
arithmetic content of HK (4.28), including exact norms and the three
remaining Gaussian factors. -/
theorem gaussian_three_fraction_parametrization
    (x₁ x₂ x₃ β₁ β₂ β₃ : GaussianInt) (e₀ e₁ e₂ e₃ : ℕ)
    (p₀ : 0<e₀) (p₁ : 0<e₁) (p₂ : 0<e₂) (p₃ : 0<e₃) (b₂ : β₂≠0)
    (c₀ : e₀.Coprime (e₁*e₂*e₃))
    (c₁₂ : e₁.Coprime e₂) (c₁₃ : e₁.Coprime e₃) (c₂₃ : e₂.Coprime e₃)
    (eq₁ : x₁*((e₂:GaussianInt)*β₂)=x₂*((e₁:GaussianInt)*β₁))
    (eq₃ : x₃*((e₂:GaussianInt)*β₂)=x₂*((e₃:GaussianInt)*β₃))
    (normeq : e₁*e₃*gaussianNorm x₂=e₀*e₂*gaussianNorm β₂)
    (primitive : ∃ s₁ s₂ s₃ : GaussianInt,s₁*β₁+s₂*β₂+s₃*β₃=1) :
    ∃ σ₀ σ₁ σ₂ σ₃ τ₁ τ₂ τ₃ : GaussianInt,
      gaussianNorm σ₀=e₀ ∧ gaussianNorm σ₁=e₁ ∧
      gaussianNorm σ₂=e₂ ∧ gaussianNorm σ₃=e₃ ∧
      β₁=σ₂*σ₃*τ₁ ∧ β₂=σ₁*σ₃*τ₂ ∧ β₃=σ₁*σ₂*τ₃ ∧
      x₁=σ₀*star σ₁*τ₁ ∧ x₂=σ₀*star σ₂*τ₂ ∧ x₃=σ₀*star σ₃*τ₃ := by
  obtain ⟨a,b,bn,ab,an,bnn,bd,f₁,f₂,f₃⟩ :=
    gaussian_three_fraction_reduction x₁ x₂ x₃ β₁ β₂ β₃ e₀ e₁ e₂ e₃
      p₀ p₁ p₂ p₃ b₂ c₀ eq₁ eq₃ normeq primitive
  obtain ⟨s₁,s₂,s₃,be,n₁,n₂,n₃,d₁,d₂,d₃⟩ :=
    gaussian_split_three_norm b e₁ e₂ e₃ bn p₁ p₂ c₁₂ c₁₃ c₂₃ bd bnn
  have z₁ : s₁≠0 := by intro eq;rw [eq,gaussianNorm_zero] at n₁;omega
  have z₂ : s₂≠0 := by intro eq;rw [eq,gaussianNorm_zero] at n₂;omega
  have z₃ : s₃≠0 := by intro eq;rw [eq,gaussianNorm_zero] at n₃;omega
  have sd₁ : star s₁∣(e₁:GaussianInt) := by
    refine ⟨s₁,?_⟩;rw [← n₁,gaussianNorm_cast,mul_comm]
  have sd₂ : star s₂∣(e₂:GaussianInt) := by
    refine ⟨s₂,?_⟩;rw [← n₂,gaussianNorm_cast,mul_comm]
  have sd₃ : star s₃∣(e₃:GaussianInt) := by
    refine ⟨s₃,?_⟩;rw [← n₃,gaussianNorm_cast,mul_comm]
  have w₁b : s₂*s₃∣b := ⟨s₁,by rw [be];ring⟩
  have w₂b : s₁*s₃∣b := ⟨s₂,by rw [be];ring⟩
  have w₃b : s₁*s₂∣b := ⟨s₃,be⟩
  have w₁y : IsCoprime (s₂*s₃) (star s₁) := by
    apply ((natCoprime_gaussian (e₂*e₃) e₁
      (c₁₂.mul_right c₁₃).symm).of_isCoprime_of_dvd_left (by simpa only [Nat.cast_mul] using mul_dvd_mul d₂ d₃)).of_isCoprime_of_dvd_right sd₁
  have w₂y : IsCoprime (s₁*s₃) (star s₂) := by
    apply ((natCoprime_gaussian (e₁*e₃) e₂
      (c₁₂.symm.mul_right c₂₃).symm).of_isCoprime_of_dvd_left (by simpa only [Nat.cast_mul] using mul_dvd_mul d₁ d₃)).of_isCoprime_of_dvd_right sd₂
  have w₃y : IsCoprime (s₁*s₂) (star s₃) := by
    apply ((natCoprime_gaussian (e₁*e₂) e₃
      (c₁₃.symm.mul_right c₂₃.symm).symm).of_isCoprime_of_dvd_left (by simpa only [Nat.cast_mul] using mul_dvd_mul d₁ d₂)).of_isCoprime_of_dvd_right sd₃
  obtain ⟨t₁,v₁,xv₁⟩ := gaussian_fraction_component a s₁ (s₂*s₃) x₁ β₁ z₁
    (mul_ne_zero z₂ z₃) (ab.symm.of_isCoprime_of_dvd_left w₁b) w₁y (by
      rw [n₁];linear_combination f₁-x₁*be)
  obtain ⟨t₂,v₂,xv₂⟩ := gaussian_fraction_component a s₂ (s₁*s₃) x₂ β₂ z₂
    (mul_ne_zero z₁ z₃) (ab.symm.of_isCoprime_of_dvd_left w₂b) w₂y (by
      rw [n₂];linear_combination f₂-x₂*be)
  obtain ⟨t₃,v₃,xv₃⟩ := gaussian_fraction_component a s₃ (s₁*s₂) x₃ β₃ z₃
    (mul_ne_zero z₁ z₂) (ab.symm.of_isCoprime_of_dvd_left w₃b) w₃y (by
      rw [n₃];linear_combination f₃-x₃*be)
  exact ⟨a,s₁,s₂,s₃,t₁,t₂,t₃,an,n₁,n₂,n₃,v₁,v₂,v₃,xv₁,xv₂,xv₃⟩

end
end NoFourCircle.Arithmetic
