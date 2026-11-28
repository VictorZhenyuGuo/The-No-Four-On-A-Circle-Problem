import NoFourOnACircleV3_3_ArithmeticPrimitiveQuadrilateral

/-! # Radial rigidity for primitive quadrilateral parameters -/
namespace NoFourCircle.Arithmetic
noncomputable section

theorem gaussian_area_zero_star (z w : GaussianInt) (area : gaussianArea z w=0) :
    z*star w=w*star z := by
  apply Zsqrtd.ext
  · simp;ring
  · simp
    dsimp [gaussianArea] at area
    linear_combination -2*area

/-- Proportional primitive triples have a Gaussian unit as proportionality
factor. If the proportionality is real, that unit is `1` or `-1`. -/
theorem primitive_triple_radial_rigidity
    (z w a₁ a₂ a₃ b₁ b₂ b₃ : GaussianInt) (zn : z≠0)
    (pa : ∃ s₁ s₂ s₃ : GaussianInt,s₁*a₁+s₂*a₂+s₃*a₃=1)
    (pb : ∃ t₁ t₂ t₃ : GaussianInt,t₁*b₁+t₂*b₂+t₃*b₃=1)
    (cross₁ : z*b₁=w*a₁) (cross₂ : z*b₂=w*a₂) (cross₃ : z*b₃=w*a₃)
    (area : gaussianArea z w=0) : w=z ∨ w=-z := by
  obtain ⟨s₁,s₂,s₃,sa⟩ := pa
  let ξ := s₁*b₁+s₂*b₂+s₃*b₃
  have wz : w=z*ξ := by
    dsimp [ξ]
    linear_combination -w*sa-s₁*cross₁-s₂*cross₂-s₃*cross₃
  have ba₁ : b₁=ξ*a₁ := by
    apply mul_left_cancel₀ zn
    linear_combination cross₁+a₁*wz
  have ba₂ : b₂=ξ*a₂ := by
    apply mul_left_cancel₀ zn
    linear_combination cross₂+a₂*wz
  have ba₃ : b₃=ξ*a₃ := by
    apply mul_left_cancel₀ zn
    linear_combination cross₃+a₃*wz
  obtain ⟨t₁,t₂,t₃,tb⟩ := pb
  have lu : IsUnit ξ := isUnit_iff_dvd_one.mpr ⟨t₁*a₁+t₂*a₂+t₃*a₃,by
    linear_combination -tb+t₁*ba₁+t₂*ba₂+t₃*ba₃⟩
  have normξ : ξ.norm=1 := by
    have h:=Zsqrtd.norm_eq_one_iff.mpr lu
    have hc : (ξ.norm.natAbs:ℤ)=1 := by exact_mod_cast h
    simpa only [GaussianInt.abs_natCast_norm] using hc
  have iz : ξ.im*z.norm=0 := by
    have eq := congrArg (fun v => gaussianArea z v) wz
    change gaussianArea z w=gaussianArea z (z*ξ) at eq
    rw [area] at eq
    dsimp [gaussianArea,Zsqrtd.norm] at eq ⊢
    linear_combination -eq
  have imag : ξ.im=0 := (mul_eq_zero.mp iz).resolve_right (GaussianInt.norm_pos.mpr zn).ne'
  have real : ξ.re=1 ∨ ξ.re=-1 := by
    simp [Zsqrtd.norm,imag] at normξ
    have : (ξ.re-1)*(ξ.re+1)=0 := by nlinarith only [normξ]
    rcases mul_eq_zero.mp this with h | h
    · left;linarith
    · right;linarith
  rcases real with re | re
  · left
    have le : ξ=1 := Zsqrtd.ext re imag
    simpa only [le,mul_one] using wz
  · right
    have le : ξ=-1 := Zsqrtd.ext re imag
    simpa only [le,mul_neg_one] using wz

/-- Any common real-linear reconstruction with primitive Gaussian output
has at most the two opposite points on each line through the origin. This
does not assume that the input's two integer coordinates are coprime. -/
theorem primitive_antilinear_radial_rigidity
    (z w m A B C D k₁ k₂ k₃ t₁ t₃ u₁ u₃ : GaussianInt)
    (zn : z≠0) (mn : m≠0)
    (first : m*t₁=A*z+B*star z) (third : m*t₃=C*z+D*star z)
    (first' : m*u₁=A*w+B*star w) (third' : m*u₃=C*w+D*star w)
    (pt : ∃ s₁ s₂ s₃ : GaussianInt,s₁*(k₁*t₁)+s₂*(k₂*z)+s₃*(k₃*t₃)=1)
    (pu : ∃ s₁ s₂ s₃ : GaussianInt,s₁*(k₁*u₁)+s₂*(k₂*w)+s₃*(k₃*u₃)=1)
    (area : gaussianArea z w=0) : w=z ∨ w=-z := by
  have starcross := gaussian_area_zero_star z w area
  have cross₁ : z*u₁=w*t₁ := by
    apply mul_left_cancel₀ mn
    linear_combination z*first'-w*first+B*starcross
  have cross₃ : z*u₃=w*t₃ := by
    apply mul_left_cancel₀ mn
    linear_combination z*third'-w*third+D*starcross
  apply primitive_triple_radial_rigidity z w (k₁*t₁) (k₂*z) (k₃*t₃)
    (k₁*u₁) (k₂*w) (k₃*u₃) zn pt pu
  · linear_combination k₁*cross₁
  · ring
  · linear_combination k₃*cross₃
  · exact area

end
end NoFourCircle.Arithmetic
