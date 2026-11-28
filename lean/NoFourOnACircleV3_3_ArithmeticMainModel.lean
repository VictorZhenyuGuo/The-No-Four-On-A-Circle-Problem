import NoFourOnACircleV3_3_ArithmeticSigmaFamilies
import NoFourOnACircleV3_3_ArithmeticTauFamilies
import NoFourOnACircleV3_3_ArithmeticSideParameters

/-! # The explicit parameter model for the HK6 main branch -/
namespace NoFourCircle.Arithmetic
noncomputable section
open SideParameters

abbrev MainPoint := SideParameters×SigmaTuple×GaussianTriple

def mainWeight (v : SideParameters) : ℕ := v 1*v 3*v 4*(v 10)^2

def mainMiddle (q : MainPoint) : GaussianInt := (q.1 10:GaussianInt)*q.2.1 1*q.2.1 3*q.2.2.2.1

/-- The actual factorization equations used in the main-branch count.
No counting conclusion is part of this model. -/
structure MainModel (q : MainPoint) : Prop where
  good : Good q.1
  norm0 : gaussianNorm (q.2.1 0)=q.1 0
  norm1 : gaussianNorm (q.2.1 1)=q.1 1
  norm2 : gaussianNorm (q.2.1 2)=q.1 2
  norm3 : gaussianNorm (q.2.1 3)=q.1 3
  first : (q.1 4:GaussianInt)*q.2.2.1=
    (q.1 7:GaussianInt)*q.2.1 1*star (q.2.1 2)*q.2.2.2.1+
    (q.1 6:GaussianInt)*star (q.2.1 0)*star (q.2.1 3)*star q.2.2.2.1
  third : (q.1 4:GaussianInt)*q.2.2.2.2=
    (q.1 8:GaussianInt)*star (q.2.1 2)*q.2.1 3*q.2.2.2.1-
    (q.1 5:GaussianInt)*star (q.2.1 0)*star (q.2.1 1)*star q.2.2.2.1
  primitive : ∃ a b c : GaussianInt,
    a*((q.1 8:GaussianInt)*q.2.1 2*q.2.1 3*q.2.2.1)+
    b*mainMiddle q+
    c*((q.1 7:GaussianInt)*q.2.1 1*q.2.1 2*q.2.2.2.2)=1

theorem MainModel.middle_norm {q : MainPoint} (m : MainModel q) :
    gaussianNorm (mainMiddle q)=(q.1 1*q.1 3*(q.1 10)^2)*gaussianNorm q.2.2.2.1 := by
  simp only [mainMiddle,map_mul,gaussianNorm_natCast,m.norm1,m.norm3]
  ring

theorem MainModel.coefficient_coprime {q : MainPoint} (m : MainModel q) :
    IsCoprime ((q.1 7:GaussianInt)*q.2.1 1*star (q.2.1 2)) (q.1 4:GaussianInt) := by
  apply IsCoprime.mul_left
  · apply IsCoprime.mul_left
    · exact natCoprime_gaussian _ _ (m.good.2.1 7 4 (by decide) (by decide))
    · apply gaussian_coprime_of_norm_coprime
      rw [m.norm1,gaussianNorm_natCast]
      exact (m.good.2.1 1 4 (by decide) (by decide)).pow_right 2
  · apply gaussian_coprime_of_norm_coprime
    rw [gaussianNorm_star,m.norm2,gaussianNorm_natCast]
    exact (m.good.2.1 2 4 (by decide) (by decide)).pow_right 2

/-- Once the eleven factors and four sigmas are fixed, the two antilinear
equations and primitivity give the HK6 main count. -/
theorem main_fixed_sigma_count (S : Finset MainPoint) (v : SideParameters) (s : SigmaTuple) (R : ℕ)
    (model : ∀ q∈S,MainModel q) (fixed : ∀ q∈S,q.1=v ∧ q.2.1=s)
    (norm : ∀ q∈S,gaussianNorm (mainMiddle q)≤R) (branch : mainWeight v≤R) :
    (S.card:ℝ)≤20*(R:ℝ)*weight v := by
  classical
  by_cases ne : S.Nonempty
  · obtain ⟨q,hq⟩ := ne
    have m := model q hq
    have vp : Positive v := (fixed q hq).1 ▸ m.good.1
    let T := S.image (fun q => q.2.2)
    have data (t) (ht : t∈T) : MainModel (v,s,t) ∧ gaussianNorm (mainMiddle (v,s,t))≤R := by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
      have eq : q=(v,s,q.2.2) := Prod.ext (fixed q hq).1 (Prod.ext (fixed q hq).2 rfl)
      exact ⟨eq ▸ model q hq,eq ▸ norm q hq⟩
    have cop : IsCoprime ((v 7:GaussianInt)*s 1*star (s 2)) (v 4:GaussianInt) := by
      simpa only [(fixed q hq).1,(fixed q hq).2] using m.coefficient_coprime
    have count := primitive_antilinear_triple_weighted_count (v 4) (v 1*v 3*(v 10)^2) R (vp 4)
      ((v 7:GaussianInt)*s 1*star (s 2)) ((v 6:GaussianInt)*star (s 0)*star (s 3))
      ((v 8:GaussianInt)*star (s 2)*s 3) (-((v 5:GaussianInt)*star (s 0)*star (s 1)))
      ((v 8:GaussianInt)*s 2*s 3) ((v 10:GaussianInt)*s 1*s 3) ((v 7:GaussianInt)*s 1*s 2) cop T
      (fun t ht => (data t ht).1.first)
      (by intro t ht;simpa only [neg_mul,sub_eq_add_neg] using (data t ht).1.third)
      (by intro t ht;rw [←(data t ht).1.middle_norm];exact (data t ht).2)
      (fun t ht => (data t ht).1.primitive)
    have inj : Set.InjOn (fun q : MainPoint => q.2.2) S := by
      intro q hq u hu eq
      exact Prod.ext ((fixed q hq).1.trans (fixed u hu).1.symm)
        (Prod.ext ((fixed q hq).2.trans (fixed u hu).2.symm) eq)
    rw [Finset.card_image_iff.mpr inj] at count
    have cn : S.card*mainWeight v≤20*R := by
      dsimp only [mainWeight] at branch ⊢
      nlinarith only [count,branch]
    have wr : (0:ℝ)<(v 1:ℝ)*v 3*v 4*(v 10:ℝ)^2 := by
      have p1 : (0:ℝ)<v 1 := by exact_mod_cast vp 1
      have p3 : (0:ℝ)<v 3 := by exact_mod_cast vp 3
      have p4 : (0:ℝ)<v 4 := by exact_mod_cast vp 4
      have p10 : (0:ℝ)<v 10 := by exact_mod_cast vp 10
      positivity
    dsimp only [weight]
    rw [mul_one_div]
    apply (le_div_iff₀ wr).mpr
    exact_mod_cast cn
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty,Nat.cast_zero]
    dsimp only [weight]
    positivity

end
end NoFourCircle.Arithmetic
