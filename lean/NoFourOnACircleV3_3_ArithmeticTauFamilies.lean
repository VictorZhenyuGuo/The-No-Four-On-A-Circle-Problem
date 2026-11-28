import NoFourOnACircleV3_3_ArithmeticTauRigidity
import NoFourOnACircleV3_3_ArithmeticTauCount

/-! # Counting primitive triples reconstructed from one Gaussian parameter -/
namespace NoFourCircle.Arithmetic
noncomputable section

/-- The remaining parameters are determined by the middle parameter. -/
theorem antilinear_middle_injective (m A B C D : GaussianInt) (mn : m≠0)
    (S : Finset GaussianTriple)
    (first : ∀ t∈S,m*t.1=A*t.2.1+B*star t.2.1)
    (third : ∀ t∈S,m*t.2.2=C*t.2.1+D*star t.2.1) :
    Set.InjOn (fun t : GaussianTriple => t.2.1) S := by
  intro t ht u hu eq
  change t.2.1=u.2.1 at eq
  have e1 : t.1=u.1 := by
    apply mul_left_cancel₀ mn
    rw [first t ht,first u hu,eq]
  have e3 : t.2.2=u.2.2 := by
    apply mul_left_cancel₀ mn
    rw [third t ht,third u hu,eq]
  exact Prod.ext e1 (Prod.ext eq e3)

/-- Primitivity of the reconstructed triple excludes a zero middle
parameter, even though no coordinate primitivity of that parameter holds. -/
theorem antilinear_middle_ne_zero
    (z m A B C D k₁ k₂ k₃ t₁ t₃ : GaussianInt) (mn : m≠0)
    (first : m*t₁=A*z+B*star z) (third : m*t₃=C*z+D*star z)
    (primitive : ∃ s₁ s₂ s₃ : GaussianInt,s₁*(k₁*t₁)+s₂*(k₂*z)+s₃*(k₃*t₃)=1) : z≠0 := by
  intro zero
  have t1 : t₁=0 := by
    apply (mul_eq_zero.mp (show m*t₁=0 by simpa [zero] using first)).resolve_left mn
  have t3 : t₃=0 := by
    apply (mul_eq_zero.mp (show m*t₃=0 by simpa [zero] using third)).resolve_left mn
  obtain ⟨s₁,s₂,s₃,bez⟩ := primitive
  simp [zero,t1,t3] at bez

/-- A finite family of primitive triples with one fixed real-linear
reconstruction satisfies the area-over-modulus count needed in HK Lemma 6. -/
theorem primitive_antilinear_triple_count
    (m X : ℕ) (mp : 0<m) (A B C D k₁ k₂ k₃ : GaussianInt)
    (cop : IsCoprime A (m:GaussianInt)) (S : Finset GaussianTriple)
    (first : ∀ t∈S,(m:GaussianInt)*t.1=A*t.2.1+B*star t.2.1)
    (third : ∀ t∈S,(m:GaussianInt)*t.2.2=C*t.2.1+D*star t.2.1)
    (norm : ∀ t∈S,gaussianNorm t.2.1≤X)
    (primitive : ∀ t∈S,∃ s₁ s₂ s₃ : GaussianInt,
      s₁*(k₁*t.1)+s₂*(k₂*t.2.1)+s₃*(k₃*t.2.2)=1) :
    (S.card:ℚ)≤16*X/m+4 := by
  classical
  have mn : (m:GaussianInt)≠0 := by exact_mod_cast mp.ne'
  let T := S.image (fun t => t.2.1)
  have bound : (T.card:ℚ)≤16*X/m+4 := by
    apply antilinear_radial_gaussian_count T X m mp A B cop
    · intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨t.1,(first t ht).symm⟩
    · intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact norm t ht
    · intro z hz w hw area
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
      have zn := antilinear_middle_ne_zero t.2.1 m A B C D k₁ k₂ k₃ t.1 t.2.2 mn
        (first t ht) (third t ht) (primitive t ht)
      have result := primitive_antilinear_radial_rigidity t.2.1 u.2.1 m A B C D
        k₁ k₂ k₃ t.1 t.2.2 u.1 u.2.2 zn mn (first t ht) (third t ht)
        (first u hu) (third u hu) (primitive t ht) (primitive u hu) area
      rcases result with eq | eq
      · exact Or.inl eq.symm
      · exact Or.inr (by linear_combination eq)
  have card : T.card=S.card := Finset.card_image_iff.mpr
    (antilinear_middle_injective m A B C D mn S first third)
  simpa only [card] using bound

/-- The same bound with a weighted norm constraint and no rounding term.
This is the exact form used when the norm bound is `R²/weight`. -/
theorem primitive_antilinear_triple_weighted_count
    (m W R : ℕ) (mp : 0<m) (A B C D k₁ k₂ k₃ : GaussianInt)
    (cop : IsCoprime A (m:GaussianInt)) (S : Finset GaussianTriple)
    (first : ∀ t∈S,(m:GaussianInt)*t.1=A*t.2.1+B*star t.2.1)
    (third : ∀ t∈S,(m:GaussianInt)*t.2.2=C*t.2.1+D*star t.2.1)
    (norm : ∀ t∈S,W*gaussianNorm t.2.1≤R)
    (primitive : ∀ t∈S,∃ s₁ s₂ s₃ : GaussianInt,
      s₁*(k₁*t.1)+s₂*(k₂*t.2.1)+s₃*(k₃*t.2.2)=1) :
    S.card*W*m≤16*R+4*W*m := by
  classical
  let X := S.sup (fun t => gaussianNorm t.2.1)
  have bounded (t : GaussianTriple) (ht : t∈S) : gaussianNorm t.2.1≤X :=
    Finset.le_sup (f:=fun t : GaussianTriple => gaussianNorm t.2.1) ht
  have wx : W*X≤R := by
    by_cases ne : S.Nonempty
    · obtain ⟨t,ht,he⟩ := Finset.exists_mem_eq_sup S ne (fun t => gaussianNorm t.2.1)
      change W*(S.sup (fun t => gaussianNorm t.2.1))≤R
      rw [he]
      exact norm t ht
    · simp [X,Finset.not_nonempty_iff_eq_empty.mp ne]
  have count := primitive_antilinear_triple_count m X mp A B C D k₁ k₂ k₃ cop S
    first third bounded primitive
  have mq : (0:ℚ)<m := by exact_mod_cast mp
  have multiplied := mul_le_mul_of_nonneg_right count (show (0:ℚ)≤(W:ℚ)*m by positivity)
  have clean : (S.card:ℚ)*W*m≤16*(X:ℚ)*W+4*(W:ℚ)*m := by
    field_simp at multiplied
    nlinarith only [multiplied]
  have cn : S.card*W*m≤16*X*W+4*W*m := by exact_mod_cast clean
  nlinarith only [cn,wx]

end
end NoFourCircle.Arithmetic
