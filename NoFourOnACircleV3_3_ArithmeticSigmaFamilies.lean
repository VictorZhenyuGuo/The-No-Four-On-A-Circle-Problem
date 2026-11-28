import NoFourOnACircleV3_3_ArithmeticDoubleCongruence

/-! # Counting sigma parameters with the tau parameters fixed -/
namespace NoFourCircle.Arithmetic
noncomputable section

abbrev SigmaTuple := Fin 4 → GaussianInt

theorem sigma_pair_determines_tuple
    (h u v t w : ℕ) (hp : 0<h) (τ₁ τ₂ τ₃ : GaussianInt) (tn : τ₂≠0)
    (S : Finset SigmaTuple)
    (first : ∀ s∈S,(h:GaussianInt)*star (s 0)*star τ₂=
      (u:GaussianInt)*s 3*τ₁-(v:GaussianInt)*s 1*τ₃)
    (second : ∀ s∈S,(h:GaussianInt)*star (s 2)*τ₂=
      (t:GaussianInt)*star (s 1)*τ₁+(w:GaussianInt)*star (s 3)*τ₃) :
    Set.InjOn (fun s : SigmaTuple => (s 1,s 3)) S := by
  intro s hs r hr eq
  have eq₁ : s 1=r 1 := congrArg Prod.fst eq
  have eq₃ : s 3=r 3 := congrArg Prod.snd eq
  have hn : (h:GaussianInt)≠0 := by exact_mod_cast hp.ne'
  have sn : star τ₂≠0 := star_ne_zero.mpr tn
  have eq₀ : s 0=r 0 := by
    apply star_injective
    apply mul_left_cancel₀ (mul_ne_zero hn sn)
    have f:=first s hs
    have g:=first r hr
    rw [← eq₁,← eq₃] at g
    linear_combination f-g
  have eq₂ : s 2=r 2 := by
    apply star_injective
    apply mul_left_cancel₀ (mul_ne_zero hn tn)
    have f:=second s hs
    have g:=second r hr
    rw [← eq₁,← eq₃] at g
    linear_combination f-g
  funext i
  fin_cases i
  · exact eq₀
  · exact eq₁
  · exact eq₂
  · exact eq₃

/-- The fixed-tau fibre in HK Lemma 9, with an explicit logarithm and
constant. It uses both actual Gaussian congruences and primitive sigma
pairs; it does not assume a lattice-counting statement. -/
theorem sigma_family_count
    (h k u v t w Z R : ℕ) (hp : 0<h) (kp : 0<k) (zp : 0<Z)
    (τ₁ τ₂ τ₃ : GaussianInt) (tn : τ₂≠0) (S : Finset SigmaTuple)
    (coefficients : ∃ a b c : GaussianInt,
      a*((u:GaussianInt)*τ₁)+b*((w:GaussianInt)*star τ₃)+
      c*((h:GaussianInt)*star τ₂)=1)
    (primitive : ∀ s∈S,IsCoprime (s 1) (s 3))
    (positive : ∀ s∈S,s 1≠0 ∧ s 3≠0)
    (first : ∀ s∈S,(h:GaussianInt)*star (s 0)*star τ₂=
      (u:GaussianInt)*s 3*τ₁-(v:GaussianInt)*s 1*τ₃)
    (second : ∀ s∈S,(h:GaussianInt)*star (s 2)*τ₂=
      (t:GaussianInt)*star (s 1)*τ₁+(w:GaussianInt)*star (s 3)*τ₃)
    (bounded : ∀ s∈S,k^2*gaussianNorm τ₂*Z*(gaussianNorm (s 1)*gaussianNorm (s 3))≤R) :
    S.card*((h*k*gaussianNorm τ₂)^2*Z)≤
      (R.log2+1)*(4*((h*k*gaussianNorm τ₂)^2*Z)+93312*R) := by
  classical
  let T := S.image (fun s => (s 1,s 3))
  let m : GaussianInt := (h:GaussianInt)*star τ₂
  let W := k^2*gaussianNorm τ₂*Z
  have mn : m≠0 := mul_ne_zero (by exact_mod_cast hp.ne') (star_ne_zero.mpr tn)
  have tp : 0<gaussianNorm τ₂ := Nat.pos_of_ne_zero ((gaussianNorm_eq_zero τ₂).not.mpr tn)
  have wp : 0<W := mul_pos (mul_pos (pow_pos kp _) tp) zp
  have prim (z : GaussianPair) (hz : z∈T) : IsCoprime z.1 z.2 := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    exact primitive s hs
  have pos (z : GaussianPair) (hz : z∈T) : z.1≠0 ∧ z.2≠0 := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    exact positive s hs
  have congr₁ (z : GaussianPair) (hz : z∈T) :
      m∣((u:GaussianInt)*τ₁)*z.2-((v:GaussianInt)*τ₃)*z.1 := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨star (s 0),?_⟩
    dsimp [m]
    linear_combination -(first s hs)
  have congr₂ (z : GaussianPair) (hz : z∈T) :
      m∣((w:GaussianInt)*star τ₃)*z.2-(-(t:GaussianInt)*star τ₁)*z.1 := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨s 2,?_⟩
    have hs:=congrArg star (second s hs)
    simp only [star_mul,star_add,star_natCast,star_star] at hs
    dsimp [m]
    linear_combination -hs
  have mods (z : GaussianPair) (hz : z∈T) (y : GaussianPair) (hy : y∈T) :
      m∣gaussianDet z y := two_gaussian_congruences_determinant_dvd m
    ((u:GaussianInt)*τ₁) ((w:GaussianInt)*star τ₃) ((v:GaussianInt)*τ₃)
    (-(t:GaussianInt)*star τ₁) z y coefficients (congr₁ z hz) (congr₂ z hz)
    (congr₁ y hy) (congr₂ y hy)
  have product (z : GaussianPair) (hz : z∈T) : W*(gaussianNorm z.1*gaussianNorm z.2)≤R := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
    exact bounded s hs
  have bound := primitive_gaussian_weighted_product_count T m mn W R wp prim mods pos product
  have card : T.card=S.card := Finset.card_image_iff.mpr
    (sigma_pair_determines_tuple h u v t w hp τ₁ τ₂ τ₃ tn S first second)
  have weight : gaussianNorm m*W=(h*k*gaussianNorm τ₂)^2*Z := by
    dsimp [m,W]
    rw [map_mul,gaussianNorm_natCast,gaussianNorm_star]
    ring
  rw [card,mul_assoc,weight] at bound
  have other : 4*gaussianNorm m*W=4*((h*k*gaussianNorm τ₂)^2*Z) := by
    rw [mul_assoc,weight]
  simpa only [other] using bound

end
end NoFourCircle.Arithmetic
