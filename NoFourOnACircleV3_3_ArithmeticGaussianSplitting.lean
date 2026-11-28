import NoFourOnACircleV3_3_ArithmeticGaussianFractions

/-! # Splitting Gaussian denominators of coprime rational norm -/
namespace NoFourCircle.Arithmetic
noncomputable section

/-- A Gaussian divisor of an ordinary product with exactly that norm splits
according to coprime ordinary factors. -/
theorem gaussian_split_coprime_norm (z : GaussianInt) (u v : ℕ)
    (hz : z≠0) (up : 0<u) (uv : u.Coprime v)
    (zd : z∣((u*v:ℕ):GaussianInt)) (zn : gaussianNorm z=u*v) :
    ∃ x y : GaussianInt,z=x*y ∧ gaussianNorm x=u ∧ gaussianNorm y=v ∧
      x∣(u:GaussianInt) ∧ y∣(v:GaussianInt) ∧ IsCoprime x y := by
  obtain ⟨x,y,b,xz,ze,ue,cop⟩ := exists_primitive_gaussian_factors z (u:GaussianInt) hz
  have xd : x∣(u:GaussianInt) := ⟨b,ue⟩
  have yd : y∣(v:GaussianInt) := by
    apply cop.dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left xz).mp
    simpa only [← ze,← mul_assoc,← ue,Nat.cast_mul] using zd
  have nx : gaussianNorm x∣u^2 := by
    obtain ⟨b,eq⟩ := xd
    refine ⟨gaussianNorm b,?_⟩
    simpa only [gaussianNorm_natCast,map_mul] using congrArg gaussianNorm eq
  have ny : gaussianNorm y∣v^2 := by
    obtain ⟨b,eq⟩ := yd
    refine ⟨gaussianNorm b,?_⟩
    simpa only [gaussianNorm_natCast,map_mul] using congrArg gaussianNorm eq
  have normprod : gaussianNorm x*gaussianNorm y=u*v := by
    simpa only [ze,map_mul] using zn
  have nxv : (gaussianNorm x).Coprime v := (uv.pow_left 2).of_dvd_left nx
  have uny : u.Coprime (gaussianNorm y) := (uv.pow_right 2).of_dvd_right ny
  have nxd : gaussianNorm x∣u := nxv.dvd_of_dvd_mul_right (by
    rw [← normprod];exact dvd_mul_right _ _)
  have udx : u∣gaussianNorm x := uny.dvd_of_dvd_mul_right (by
    rw [normprod];exact dvd_mul_right _ _)
  have nxe : gaussianNorm x=u := Nat.dvd_antisymm nxd udx
  have nye : gaussianNorm y=v := by
    rw [nxe] at normprod
    exact Nat.eq_of_mul_eq_mul_left up normprod
  exact ⟨x,y,ze,nxe,nye,xd,yd,
    ((natCoprime_gaussian u v uv).of_isCoprime_of_dvd_left xd).of_isCoprime_of_dvd_right yd⟩

/-- Three Gaussian fractions representing one reduced fraction force its
denominator to divide the product of the ordinary coefficients, whenever the
three Gaussian denominator parts generate the unit ideal. -/
theorem gaussian_common_denominator_dvd (a b x₁ x₂ x₃ β₁ β₂ β₃ : GaussianInt)
    (e₁ e₂ e₃ : ℕ) (cop : IsCoprime a b)
    (eq₁ : b*x₁=a*((e₁:GaussianInt)*β₁))
    (eq₂ : b*x₂=a*((e₂:GaussianInt)*β₂))
    (eq₃ : b*x₃=a*((e₃:GaussianInt)*β₃))
    (primitive : ∃ s₁ s₂ s₃ : GaussianInt,s₁*β₁+s₂*β₂+s₃*β₃=1) :
    b∣((e₁*e₂*e₃:ℕ):GaussianInt) := by
  have d₁ : b∣(e₁:GaussianInt)*β₁ := cop.symm.dvd_of_dvd_mul_left ⟨x₁,eq₁.symm⟩
  have d₂ : b∣(e₂:GaussianInt)*β₂ := cop.symm.dvd_of_dvd_mul_left ⟨x₂,eq₂.symm⟩
  have d₃ : b∣(e₃:GaussianInt)*β₃ := cop.symm.dvd_of_dvd_mul_left ⟨x₃,eq₃.symm⟩
  obtain ⟨s₁,s₂,s₃,bez⟩ := primitive
  obtain ⟨t₁,h₁⟩ := d₁
  obtain ⟨t₂,h₂⟩ := d₂
  obtain ⟨t₃,h₃⟩ := d₃
  refine ⟨s₁*(e₂:GaussianInt)*e₃*t₁+s₂*(e₁:GaussianInt)*e₃*t₂+
    s₃*(e₁:GaussianInt)*e₂*t₃,?_⟩
  push_cast
  linear_combination -(e₁:GaussianInt)*e₂*e₃*bez+
    s₁*(e₂:GaussianInt)*e₃*h₁+s₂*(e₁:GaussianInt)*e₃*h₂+
    s₃*(e₁:GaussianInt)*e₂*h₃

/-- The three-factor version used for a cyclic quadrilateral. -/
theorem gaussian_split_three_norm (z : GaussianInt) (e₁ e₂ e₃ : ℕ)
    (hz : z≠0) (p₁ : 0<e₁) (p₂ : 0<e₂)
    (c₁₂ : e₁.Coprime e₂) (c₁₃ : e₁.Coprime e₃) (c₂₃ : e₂.Coprime e₃)
    (zd : z∣((e₁*e₂*e₃:ℕ):GaussianInt)) (zn : gaussianNorm z=e₁*e₂*e₃) :
    ∃ σ₁ σ₂ σ₃ : GaussianInt,z=σ₁*σ₂*σ₃ ∧
      gaussianNorm σ₁=e₁ ∧ gaussianNorm σ₂=e₂ ∧ gaussianNorm σ₃=e₃ ∧
      σ₁∣(e₁:GaussianInt) ∧ σ₂∣(e₂:GaussianInt) ∧ σ₃∣(e₃:GaussianInt) := by
  rw [mul_assoc] at zd zn
  obtain ⟨σ₁,y,ze,n₁,ny,d₁,dy,_⟩ :=
    gaussian_split_coprime_norm z e₁ (e₂*e₃) hz p₁ (c₁₂.mul_right c₁₃) zd zn
  have yz : y≠0 := by intro eq;apply hz;rw [ze,eq,mul_zero]
  obtain ⟨σ₂,σ₃,ye,n₂,n₃,d₂,d₃,_⟩ :=
    gaussian_split_coprime_norm y e₂ e₃ yz p₂ c₂₃ dy ny
  exact ⟨σ₁,σ₂,σ₃,by rw [ze,ye,mul_assoc],n₁,n₂,n₃,d₁,d₂,d₃⟩

end
end NoFourCircle.Arithmetic
