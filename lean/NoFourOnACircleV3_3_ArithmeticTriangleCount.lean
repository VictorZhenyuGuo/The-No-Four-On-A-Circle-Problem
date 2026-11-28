import NoFourOnACircleV3_3_ArithmeticTriangle

/-! # Uniform counting with the triangle's scale parameters -/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

theorem gaussianArea_sq_le (a b : GaussianInt) :
    (gaussianArea a b).natAbs^2≤gaussianNorm a*gaussianNorm b := by
  apply Int.ofNat_le.mp
  simp only [Nat.cast_pow,Nat.cast_mul,Int.natCast_natAbs]
  change |gaussianArea a b|^2≤(a.norm.natAbs:ℤ)*(b.norm.natAbs:ℤ)
  rw [GaussianInt.abs_natCast_norm,GaussianInt.abs_natCast_norm,sq_abs]
  dsimp [gaussianArea,Zsqrtd.norm]
  nlinarith [sq_nonneg (a.re*b.re+a.im*b.im)]

theorem gaussian_intCast_coprime (a b : ℤ) (h : IsCoprime (a:GaussianInt) (b:GaussianInt)) :
    IsCoprime a b := by
  obtain ⟨u,v,eq⟩ := h
  refine ⟨u.re,v.re,?_⟩
  simpa using congrArg Zsqrtd.re eq

/-- An ordinary modulus dividing an integral linear combination also
divides the oriented area, when the other coefficient is coprime to it. -/
theorem area_dvd_of_linear_congruence (a c m : ℕ) (x y : GaussianInt)
    (cop : IsCoprime (c:GaussianInt) (m:GaussianInt))
    (congruence : (m:GaussianInt)∣(a:GaussianInt)*x+(c:GaussianInt)*y) :
    (m:ℤ)∣gaussianArea x y := by
  obtain ⟨z,hz⟩ := congruence
  have areaEq : (c:ℤ)*gaussianArea x y=(m:ℤ)*gaussianArea x z := by
    have h := congrArg (gaussianArea x) hz
    simp [gaussianArea] at h
    dsimp [gaussianArea]
    linear_combination h
  have cp : IsCoprime (m:ℤ) (c:ℤ) := (gaussian_intCast_coprime c m cop).symm
  exact cp.dvd_of_dvd_mul_left ⟨gaussianArea x z,areaEq⟩

/-- Noncollinearity forces a full modulus into the area. -/
theorem modulus_sq_le_norm_product (a c m : ℕ) (x y : GaussianInt)
    (cop : IsCoprime (c:GaussianInt) (m:GaussianInt))
    (congruence : (m:GaussianInt)∣(a:GaussianInt)*x+(c:GaussianInt)*y)
    (noncollinear : gaussianArea x y≠0) : m^2≤gaussianNorm x*gaussianNorm y := by
  have dvd := area_dvd_of_linear_congruence a c m x y cop congruence
  have dn : m∣(gaussianArea x y).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr dvd
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr noncollinear) dn
  exact (Nat.pow_le_pow_left le 2).trans (gaussianArea_sq_le x y)

/-- For noncollinear primitive pairs the exceptional constant term is
absorbed by the scale bound. The norm weights can later be instantiated as
`c₁² Norm δ` and `c₃² Norm δ`. -/
theorem scaled_primitive_triangle_count (S : Finset GaussianPair)
    (primitive : ∀ w∈S,IsCoprime w.1 w.2)
    (a c m : ℕ) (mp : 0<m)
    (acop : IsCoprime (a:GaussianInt) (m:GaussianInt))
    (ccop : IsCoprime (c:GaussianInt) (m:GaussianInt))
    (congruence : ∀ w∈S,(m:GaussianInt)∣(a:GaussianInt)*w.1+(c:GaussianInt)*w.2)
    (noncollinear : ∀ w∈S,gaussianArea w.1 w.2≠0)
    (R L M : ℕ) (lp : 0<L) (mp' : 0<M)
    (bounds : ∀ w∈S,L*gaussianNorm w.1≤R^2 ∧ M*gaussianNorm w.2≤R^2) :
    S.card*L*M*m^2≤46660*R^4 := by
  classical
  by_cases ne : S.Nonempty
  · obtain ⟨w,hw⟩ := ne
    have mh : (m:GaussianInt)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt mp)
    have normm : gaussianNorm (m:GaussianInt)=m^2 := by
      simp [gaussianNorm,Zsqrtd.norm_natCast,Int.natAbs_mul,pow_two]
    have pointBound : ∀ z∈S,gaussianNorm z.1≤R^2/L ∧ gaussianNorm z.2≤R^2/M := by
      intro z hz
      exact ⟨(Nat.le_div_iff_mul_le lp).mpr (by simpa [Nat.mul_comm] using (bounds z hz).1),
        (Nat.le_div_iff_mul_le mp').mpr (by simpa [Nat.mul_comm] using (bounds z hz).2)⟩
    have count := primitive_gaussian_congruence_count S primitive a c m mh acop congruence
      (R^2/L) (R^2/M) pointBound
    rw [normm] at count
    have area := modulus_sq_le_norm_product a c m w.1 w.2 ccop (congruence w hw) (noncollinear w hw)
    have lim : L*M*m^2≤R^4 := by
      calc
        L*M*m^2≤L*M*(gaussianNorm w.1*gaussianNorm w.2) := Nat.mul_le_mul_left _ area
        _ = (L*gaussianNorm w.1)*(M*gaussianNorm w.2) := by ring
        _ ≤ (R^2)*(R^2) := Nat.mul_le_mul (bounds w hw).1 (bounds w hw).2
        _ = _ := by ring
    have fractions : L*M*((R^2/L)*(R^2/M))≤R^4 := by
      calc
        _ = ((R^2/L)*L)*((R^2/M)*M) := by ring
        _ ≤ (R^2)*(R^2) := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        _ = _ := by ring
    have result := Nat.mul_le_mul_left (L*M) count
    nlinarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end
end NoFourCircle.Arithmetic
