import NoFourOnACircleV3_3_ArithmeticCongruence

/-! # Cancellation factors of a primitive Gaussian triangle -/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

/-- The positive integer content of the two coordinates. -/
def gaussianContent (z : GaussianInt) : ℕ := Int.gcd z.re z.im

def gaussianArea (a b : GaussianInt) : ℤ := a.re*b.im-b.re*a.im

theorem content_combination (z : GaussianInt) :
    ∃ u v : GaussianInt,u*z+v*star z=(2*gaussianContent z:ℕ) := by
  let a := Int.gcdA z.re z.im
  let b := Int.gcdB z.re z.im
  have bez : (gaussianContent z:ℤ)=z.re*a+z.im*b := Int.gcd_eq_gcd_ab _ _
  refine ⟨⟨a,-b⟩,⟨a,b⟩,?_⟩
  apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]
  · dsimp [gaussianContent] at bez ⊢
    linear_combination -2*bez
  · ring

/-- The area determinant is the imaginary part of the conjugate product. -/
theorem gaussian_area_identity (a b : GaussianInt) :
    star a*b-a*star b=(⟨0,2⟩:GaussianInt)*(gaussianArea a b:GaussianInt) := by
  apply Zsqrtd.ext
  all_goals simp [Zsqrtd.re_mul,Zsqrtd.im_mul,gaussianArea]
  all_goals ring

/-- Coprimality turns the conjugate factor into an area factor, up to twice
the ordinary integer content. -/
theorem area_content_combination (a b : GaussianInt) (cop : IsCoprime a b) :
    ∃ u v : GaussianInt,u*a+v*(gaussianArea a b:GaussianInt)=(2*gaussianContent a:ℕ) := by
  obtain ⟨s,t,bez⟩ := cop
  obtain ⟨u,v,content⟩ := content_combination a
  have cross := gaussian_area_identity a b
  have bar : star a=(s*star a+t*star b)*a+(t*(⟨0,2⟩:GaussianInt))*(gaussianArea a b:GaussianInt) := by
    linear_combination -(star a)*bez+t*cross
  refine ⟨u+v*(s*star a+t*star b),v*t*(⟨0,2⟩:GaussianInt),?_⟩
  linear_combination content-v*bar

/-- Conjugating preserves Gaussian coprimality. -/
theorem gaussian_coprime_star (a b : GaussianInt) (cop : IsCoprime a b) :
    IsCoprime (star a) (star b) := by
  obtain ⟨s,t,h⟩ := cop
  refine ⟨star s,star t,?_⟩
  have eq := congrArg star h
  simpa only [star_add,star_mul,star_one,mul_comm] using eq

@[simp] theorem gaussianContent_star (a : GaussianInt) : gaussianContent (star a)=gaussianContent a := by
  simp [gaussianContent]

theorem dvd_replace_factor {R : Type*} [CommRing R] (m a x q u v k : R)
    (prod : m∣a*x) (modulus : m∣q) (comb : u*x+v*q=k) : m∣a*k := by
  obtain ⟨s,hs⟩ := prod
  obtain ⟨t,ht⟩ := modulus
  refine ⟨u*s+a*v*t,?_⟩
  linear_combination -a*comb+u*hs+a*v*ht

/-- The common divisor of the numerator and area of a primitive Gaussian
triangle divides a fixed multiple of the three integer contents and δ.
The factor 8 avoids a separate parity case. -/
theorem primitive_triangle_cancellation (a b δ m : GaussianInt) (cop : IsCoprime a b)
    (num : m∣δ*a*b*star (b-a)) (area : m∣(gaussianArea a b:GaussianInt)) :
    m∣(8*gaussianContent a*gaussianContent b*gaussianContent (b-a):ℕ)*δ := by
  obtain ⟨u₁,v₁,h₁⟩ := area_content_combination a b cop
  obtain ⟨u₂,v₂,h₂⟩ := area_content_combination b a cop.symm
  have swapped : gaussianArea b a= -gaussianArea a b := by dsimp [gaussianArea];ring
  rw [swapped,Int.cast_neg] at h₂
  have comb₂ : u₂*b+(-v₂)*(gaussianArea a b:GaussianInt)=(2*gaussianContent b:ℕ) := by
    linear_combination h₂
  have ca : IsCoprime (b-a) a := by
    obtain ⟨s,t,h⟩ := cop
    refine ⟨t,s+t,?_⟩
    linear_combination h
  obtain ⟨u₃,v₃,h₃⟩ := area_content_combination (star (b-a)) (star a)
    (gaussian_coprime_star _ _ ca)
  have conjarea : gaussianArea (star (b-a)) (star a)=gaussianArea a b := by
    simp [gaussianArea]
    ring
  rw [conjarea,gaussianContent_star] at h₃
  have start : m∣(δ*b*star (b-a))*a := by convert num using 1;ring
  have s₁ := dvd_replace_factor m (δ*b*star (b-a)) a (gaussianArea a b) u₁ v₁
    (2*gaussianContent a:ℕ) start area h₁
  have start₂ : m∣(δ*(2*gaussianContent a:ℕ)*star (b-a))*b := by convert s₁ using 1;ring
  have s₂ := dvd_replace_factor m (δ*(2*gaussianContent a:ℕ)*star (b-a)) b (gaussianArea a b)
    u₂ (-v₂) (2*gaussianContent b:ℕ) start₂ area comb₂
  have start₃ : m∣(δ*(2*gaussianContent a:ℕ)*(2*gaussianContent b:ℕ))*star (b-a) := by
    convert s₂ using 1;ring
  have s₃ := dvd_replace_factor m (δ*(2*gaussianContent a:ℕ)*(2*gaussianContent b:ℕ)) (star (b-a))
    (gaussianArea a b) u₃ v₃ (2*gaussianContent (b-a):ℕ) start₃ area h₃
  convert s₃ using 1
  push_cast
  ring

/-- An ordinary integer divisor of a Gaussian integer divides its content. -/
theorem int_dvd_content_of_gaussian_dvd (n : ℤ) (z : GaussianInt) (h : (n:GaussianInt)∣z) :
    n∣(gaussianContent z:ℤ) := by
  obtain ⟨w,hw⟩ := h
  have re : n∣z.re := ⟨w.re,by simpa using congrArg Zsqrtd.re hw⟩
  have im : n∣z.im := ⟨w.im,by simpa using congrArg Zsqrtd.im hw⟩
  rw [gaussianContent,Int.gcd_eq_gcd_ab]
  exact dvd_add (dvd_mul_of_dvd_left re _) (dvd_mul_of_dvd_left im _)

/-- The same cancellation bound for ordinary integer common divisors. -/
theorem primitive_triangle_integer_cancellation (a b δ : GaussianInt) (d : ℤ)
    (cop : IsCoprime a b) (num : (d:GaussianInt)∣δ*a*b*star (b-a))
    (area : (d:GaussianInt)∣(gaussianArea a b:GaussianInt)) :
    d∣(8*gaussianContent a*gaussianContent b*gaussianContent (b-a)*gaussianContent δ:ℕ) := by
  have h := primitive_triangle_cancellation a b δ d cop num area
  have cont := int_dvd_content_of_gaussian_dvd d _ h
  have content_mul (k : ℕ) : gaussianContent ((k:GaussianInt)*δ)=k*gaussianContent δ := by
    simp [gaussianContent,Int.gcd_mul_left]
  rw [content_mul] at cont
  exact cont

theorem int_gaussian_dvd_iff (n : ℤ) (z : GaussianInt) :
    (n:GaussianInt)∣z ↔ n∣z.re ∧ n∣z.im := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨⟨w.re,by simpa using congrArg Zsqrtd.re hw⟩,
      ⟨w.im,by simpa using congrArg Zsqrtd.im hw⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨⟨x,y⟩,?_⟩
    apply Zsqrtd.ext
    · simpa using hx
    · simpa using hy

/-- Gaussian form of the two Cramer numerators for a circle through 0. -/
def gaussianCircleNumerator (a b : GaussianInt) : GaussianInt :=
  (⟨0,1⟩:GaussianInt)*a*b*star (b-a)

theorem gaussianCircleNumerator_coordinates (a b : GaussianInt) :
    (gaussianCircleNumerator a b).re=triangleA ⟨a.re,a.im⟩ ⟨b.re,b.im⟩ ∧
    (gaussianCircleNumerator a b).im=triangleB ⟨a.re,a.im⟩ ⟨b.re,b.im⟩ := by
  constructor
  all_goals simp [gaussianCircleNumerator,triangleA,triangleB]
  all_goals ring

def gaussianTriangleCommon (a b : GaussianInt) : ℕ :=
  Int.gcd (gaussianArea a b) (gaussianContent (gaussianCircleNumerator a b):ℤ)

theorem gaussianArea_mul_left (δ a b : GaussianInt) :
    gaussianArea (δ*a) (δ*b)=δ.norm*gaussianArea a b := by
  simp [gaussianArea,Zsqrtd.norm]
  ring

theorem gaussianContent_nat_mul (n : ℕ) (z : GaussianInt) :
    gaussianContent ((n:GaussianInt)*z)=n*gaussianContent z := by
  simp [gaussianContent,Int.gcd_mul_left]

theorem gaussianContent_i_mul (z : GaussianInt) :
    gaussianContent ((⟨0,1⟩:GaussianInt)*z)=gaussianContent z := by
  simp [gaussianContent,Int.gcd_comm]

theorem gaussianCircleNumerator_mul_left (δ a b : GaussianInt) :
    gaussianCircleNumerator (δ*a) (δ*b)=
      (gaussianNorm δ:GaussianInt)*((⟨0,1⟩:GaussianInt)*(δ*a*b*star (b-a))) := by
  have ne : (gaussianNorm δ:GaussianInt)=(δ.norm:GaussianInt) := by
    rw [← Int.cast_natCast]
    congr 1
    exact GaussianInt.abs_natCast_norm δ
  rw [ne,Zsqrtd.norm_eq_mul_conj]
  simp only [gaussianCircleNumerator,star_sub,star_mul]
  ring

/-- Gaussian gcd normalization factors the ordinary common denominator. -/
theorem gaussianTriangleCommon_mul_left (δ a b : GaussianInt) :
    gaussianTriangleCommon (δ*a) (δ*b)=gaussianNorm δ*
      Int.gcd (gaussianArea a b) (gaussianContent (δ*a*b*star (b-a)):ℤ) := by
  rw [gaussianTriangleCommon,gaussianArea_mul_left,gaussianCircleNumerator_mul_left,
    gaussianContent_nat_mul,gaussianContent_i_mul]
  have ne : δ.norm=(gaussianNorm δ:ℤ) := (GaussianInt.abs_natCast_norm δ).symm
  rw [ne,Nat.cast_mul,Int.gcd_mul_left]
  simp

/-- The actual triangle common factor divides the coarse cancellation bound,
whenever the two normalized Gaussian sides are coprime. -/
theorem gaussianTriangleCommon_dvd (δ a b : GaussianInt) (cop : IsCoprime a b) :
    gaussianTriangleCommon (δ*a) (δ*b) ∣
      8*gaussianContent a*gaussianContent b*gaussianContent (b-a)*
        gaussianContent δ*gaussianNorm δ := by
  let W := δ*a*b*star (b-a)
  let d := Int.gcd (gaussianArea a b) (gaussianContent W:ℤ)
  have da : (d:ℤ)∣gaussianArea a b := Int.gcd_dvd_left _ _
  have dc : (d:ℤ)∣(gaussianContent W:ℤ) := Int.gcd_dvd_right _ _
  have dw : (d:GaussianInt)∣W := by
    apply (int_gaussian_dvd_iff d W).mpr
    exact ⟨dc.trans (Int.gcd_dvd_left W.re W.im),dc.trans (Int.gcd_dvd_right W.re W.im)⟩
  have dg : (d:GaussianInt)∣(gaussianArea a b:GaussianInt) := by exact_mod_cast da
  have h := primitive_triangle_integer_cancellation a b δ d cop dw dg
  have hn : d∣8*gaussianContent a*gaussianContent b*gaussianContent (b-a)*gaussianContent δ := by
    exact_mod_cast h
  rw [gaussianTriangleCommon_mul_left]
  simpa [Nat.mul_comm,d,W] using Nat.mul_dvd_mul_left (gaussianNorm δ) hn

/-- Every nonzero pair can be divided by a common Gaussian gcd so that the
remaining two factors are coprime. -/
theorem exists_primitive_gaussian_factors (p q : GaussianInt) (hp : p≠0) :
    ∃ δ a b : GaussianInt,δ≠0 ∧ p=δ*a ∧ q=δ*b ∧ IsCoprime a b := by
  let δ := EuclideanDomain.gcd p q
  have nz : δ≠0 := fun eq => hp (EuclideanDomain.gcd_eq_zero_iff.mp eq).1
  obtain ⟨a,ha⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨b,hb⟩ := EuclideanDomain.gcd_dvd_right p q
  refine ⟨δ,a,b,nz,ha,hb,EuclideanDomain.gcdA p q,EuclideanDomain.gcdB p q,?_⟩
  apply mul_left_cancel₀ nz
  have bez := EuclideanDomain.gcd_eq_gcd_ab p q
  change δ=p*EuclideanDomain.gcdA p q+q*EuclideanDomain.gcdB p q at bez
  change p=δ*a at ha
  change q=δ*b at hb
  linear_combination -bez-(EuclideanDomain.gcdA p q)*ha-(EuclideanDomain.gcdB p q)*hb

theorem gaussianContent_pos (z : GaussianInt) (hz : z≠0) : 0<gaussianContent z := by
  apply Nat.pos_of_ne_zero
  intro eq
  have both := Int.gcd_eq_zero_iff.mp eq
  exact hz (Zsqrtd.ext both.1 both.2)

/-- Removing ordinary integer content leaves relatively prime integer
coordinates. -/
theorem exists_primitive_integer_factor (z : GaussianInt) (hz : z≠0) :
    ∃ β : GaussianInt,gaussianContent β=1 ∧ z=(gaussianContent z:GaussianInt)*β := by
  obtain ⟨x,y,cop,hx,hy⟩ := Int.exists_gcd_one (gaussianContent_pos z hz)
  refine ⟨⟨x,y⟩,cop,?_⟩
  apply Zsqrtd.ext
  · simpa [gaussianContent,mul_comm] using hx
  · simpa [gaussianContent,mul_comm] using hy

/-- Integer content divides the Gaussian integer itself. -/
theorem gaussianContent_dvd (z : GaussianInt) : (gaussianContent z:GaussianInt)∣z := by
  apply (int_gaussian_dvd_iff (gaussianContent z) z).mpr
  exact ⟨Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _⟩

/-- Ordinary contents inherit coprimality from the Gaussian integers. -/
theorem gaussianContent_coprime (a b : GaussianInt) (cop : IsCoprime a b) :
    IsCoprime (gaussianContent a:GaussianInt) (gaussianContent b:GaussianInt) :=
  (cop.of_isCoprime_of_dvd_left (gaussianContent_dvd a)).of_isCoprime_of_dvd_right
    (gaussianContent_dvd b)

end
end NoFourCircle.Arithmetic
