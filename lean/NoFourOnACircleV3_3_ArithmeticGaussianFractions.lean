import NoFourOnACircleV3_3_ArithmeticTriangleCount

/-! # Norms of reduced Gaussian fractions -/
namespace NoFourCircle.Arithmetic
noncomputable section

theorem gaussianNorm_cast (a : GaussianInt) : (gaussianNorm a:GaussianInt)=a*star a := by
  rw [← Zsqrtd.norm_eq_mul_conj]
  change ((a.norm.natAbs:ℕ):GaussianInt)=(a.norm:GaussianInt)
  rw [← Int.cast_natCast,GaussianInt.abs_natCast_norm]

theorem gaussianNorm_natCast (n : ℕ) : gaussianNorm (n:GaussianInt)=n^2 := by
  simp [gaussianNorm,Zsqrtd.norm_natCast,Int.natAbs_mul,pow_two]

theorem natCoprime_gaussian (u v : ℕ) (cop : u.Coprime v) :
    IsCoprime (u:GaussianInt) (v:GaussianInt) := by
  have h : IsCoprime (u:ℤ) (v:ℤ) := cop.isCoprime
  simpa using h.map (Int.castRingHom GaussianInt)

/-- A reduced Gaussian fraction of reduced rational norm `u/v`, whose
Gaussian denominator divides the integer `v`, has numerator and denominator
norms exactly `u` and `v`. No classification of Gaussian primes is needed. -/
theorem reduced_gaussian_norm_ratio (a b : GaussianInt) (u v : ℕ)
    (hb : b≠0) (up : 0<u) (vp : 0<v) (cop : IsCoprime a b)
    (uv : u.Coprime v) (denominator : b∣(v:GaussianInt))
    (ratio : gaussianNorm a*v=u*gaussianNorm b) :
    gaussianNorm a=u ∧ gaussianNorm b=v := by
  obtain ⟨c,vc⟩ := denominator
  have nr : (gaussianNorm a:GaussianInt)*(v:GaussianInt)=
      (u:GaussianInt)*(gaussianNorm b:GaussianInt) := by exact_mod_cast ratio
  rw [gaussianNorm_cast,gaussianNorm_cast,vc] at nr
  have cancelled : (c*a)*star a=(u:GaussianInt)*star b := by
    apply mul_left_cancel₀ hb
    linear_combination nr
  have bard : star a∣(u:GaussianInt) :=
    (gaussian_coprime_star a b cop).dvd_of_dvd_mul_right
      ⟨c*a,by linear_combination -cancelled⟩
  have ad : a∣(u:GaussianInt) := by
    obtain ⟨w,hw⟩ := bard
    refine ⟨star w,?_⟩
    have h := congrArg star hw
    simpa only [star_natCast,star_mul,star_star,mul_comm] using h
  have unitcop := natCoprime_gaussian u v uv
  have productcop := (unitcop.of_isCoprime_of_dvd_left ad).mul_left
    (unitcop.of_isCoprime_of_dvd_left bard)
  rw [← gaussianNorm_cast] at productcop
  have intcop := gaussian_intCast_coprime (gaussianNorm a) v productcop
  have normcop : (gaussianNorm a).Coprime v := Nat.isCoprime_iff_coprime.mp intcop
  have normb_dvd : gaussianNorm b∣v^2 := by
    refine ⟨gaussianNorm c,?_⟩
    have h := congrArg gaussianNorm vc
    simpa only [gaussianNorm_natCast,map_mul] using h
  have dividend : gaussianNorm a*v∣(u*v)*v := by
    rw [ratio]
    simpa only [pow_two,mul_assoc] using Nat.mul_dvd_mul_left u normb_dvd
  have norm_dvd_u : gaussianNorm a∣u :=
    normcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right vp dividend)
  have u_dvd_norm : u∣gaussianNorm a := uv.dvd_of_dvd_mul_right (by rw [ratio];exact dvd_mul_right _ _)
  have normeq : gaussianNorm a=u := Nat.dvd_antisymm norm_dvd_u u_dvd_norm
  refine ⟨normeq,?_⟩
  rw [normeq] at ratio
  exact (Nat.eq_of_mul_eq_mul_left up ratio).symm

end
end NoFourCircle.Arithmetic
