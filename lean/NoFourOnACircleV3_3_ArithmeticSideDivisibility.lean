import NoFourOnACircleV3_3_ArithmeticGaussianFractions
import NoFourOnACircleV3_3_ArithmeticSimultaneousGcd

/-! # Integer side factors of a cyclic quadrilateral

The six side divisibilities follow from the additive area relation and the
simultaneous gcd decomposition.  No primitivity assumption on the Gaussian
vertices is needed for this step of Huxley–Konyagin Lemma 5.
-/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

private theorem gaussian_dvd_linear {m a b c : ℕ} (cop : m.Coprime a)
    (mb : m ∣ b) (mc : m ∣ c) (x y z : GaussianInt)
    (linear : (a:GaussianInt)*x+(b:GaussianInt)*y=(c:GaussianInt)*z) :
    (m:GaussianInt) ∣ x := by
  apply (natCoprime_gaussian m a cop).dvd_of_dvd_mul_left
  obtain ⟨b',rfl⟩ := mb
  obtain ⟨c',rfl⟩ := mc
  refine ⟨(c':GaussianInt)*z-(b':GaussianInt)*y,?_⟩
  push_cast at linear
  linear_combination linear

/-- The six ordinary integer side factors of HK (4.9)–(4.12), before
splitting the remaining Gaussian factors into sigma and tau factors. -/
theorem quadrilateral_side_divisibility (d : Fin 5 → ℕ) (e : Finset (Fin 5) → ℕ)
    (ep : ∀ a, 0 < e a)
    (reconstruct : ∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset (Fin 5) => j ∈ a), e a)
    (coprime : ∀ a b, ¬ a ⊆ b → ¬ b ⊆ a → Nat.Coprime (e a) (e b))
    (support : ∀ a, a ∉ quadrilateralFactorSets → e a = 1)
    (even : d 0 + d 2 = d 4) (odd : d 1 + d 3 = d 4)
    (α₁ α₂ α₃ : GaussianInt)
    (linear : (d 1:GaussianInt)*α₁+(d 3:GaussianInt)*α₃=(d 2:GaussianInt)*α₂) :
    (e {2,3}:GaussianInt) ∣ α₁ ∧ (e {1,3,4}:GaussianInt) ∣ α₂ ∧
    (e {1,2}:GaussianInt) ∣ α₃ ∧ (e {0,1}:GaussianInt) ∣ α₂-α₃ ∧
    (e {0,2,4}:GaussianInt) ∣ α₁-α₃ ∧ (e {0,3}:GaussianInt) ∣ α₁-α₂ := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := quadrilateral_factor_products d e reconstruct support
  let c0 := e {0} * e {0,1} * e {0,3} * e {0,2,4}
  let c1 := e {1} * e {0,1} * e {1,2} * e {1,3,4}
  let c2 := e {2} * e {1,2} * e {2,3} * e {0,2,4}
  let c3 := e {3} * e {0,3} * e {2,3} * e {1,3,4}
  have commonNZ : (e Finset.univ:GaussianInt) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (ep Finset.univ)
  have lin : (c1:GaussianInt)*α₁+(c3:GaussianInt)*α₃=(c2:GaussianInt)*α₂ := by
    apply mul_right_cancel₀ commonNZ
    rw [h1,h2,h3] at linear
    dsimp only [c1,c2,c3]
    push_cast at linear ⊢
    linear_combination linear
  have area : c0 + c2 = c1 + c3 := by
    apply Nat.mul_right_cancel (ep Finset.univ)
    calc
      _ = d 0 + d 2 := by rw [h0,h2]; dsimp only [c0,c2]; ring
      _ = d 1 + d 3 := even.trans odd.symm
      _ = _ := by rw [h1,h3]; dsimp only [c1,c3]; ring
  have acast : (c0:GaussianInt)+(c2:GaussianInt)=(c1:GaussianInt)+(c3:GaussianInt) := by
    exact_mod_cast area
  have co23 : (e {2,3}).Coprime c1 := by
    dsimp only [c1]
    repeat' apply Nat.Coprime.mul_right
    all_goals exact coprime _ _ (by decide) (by decide)
  have co134 : (e {1,3,4}).Coprime c2 := by
    dsimp only [c2]
    repeat' apply Nat.Coprime.mul_right
    all_goals exact coprime _ _ (by decide) (by decide)
  have co12 : (e {1,2}).Coprime c3 := by
    dsimp only [c3]
    repeat' apply Nat.Coprime.mul_right
    all_goals exact coprime _ _ (by decide) (by decide)
  have co01 : (e {0,1}).Coprime c3 := by
    dsimp only [c3]
    repeat' apply Nat.Coprime.mul_right
    all_goals exact coprime _ _ (by decide) (by decide)
  have co024 : (e {0,2,4}).Coprime c1 := by
    dsimp only [c1]
    repeat' apply Nat.Coprime.mul_right
    all_goals exact coprime _ _ (by decide) (by decide)
  have co03 : (e {0,3}).Coprime c1 := by
    dsimp only [c1]
    repeat' apply Nat.Coprime.mul_right
    all_goals exact coprime _ _ (by decide) (by decide)
  have dv23_2 : e {2,3} ∣ c2 := by dsimp only [c2]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dv23_3 : e {2,3} ∣ c3 := by dsimp only [c3]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dv134_1 : e {1,3,4} ∣ c1 := by dsimp only [c1]; exact dvd_mul_left _ _
  have dv134_3 : e {1,3,4} ∣ c3 := by dsimp only [c3]; exact dvd_mul_left _ _
  have dv12_1 : e {1,2} ∣ c1 := by dsimp only [c1]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dv12_2 : e {1,2} ∣ c2 := by dsimp only [c2]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have dv01_0 : e {0,1} ∣ c0 := by dsimp only [c0]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have dv01_1 : e {0,1} ∣ c1 := by dsimp only [c1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have dv024_0 : e {0,2,4} ∣ c0 := by dsimp only [c0]; exact dvd_mul_left _ _
  have dv024_2 : e {0,2,4} ∣ c2 := by dsimp only [c2]; exact dvd_mul_left _ _
  have dv03_0 : e {0,3} ∣ c0 := by dsimp only [c0]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dv03_3 : e {0,3} ∣ c3 := by dsimp only [c3]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  refine ⟨gaussian_dvd_linear co23 dv23_3 dv23_2 α₁ α₃ α₂ lin,?_,?_,?_,?_,?_⟩
  · exact gaussian_dvd_linear co134 dv134_3 dv134_1 α₂ (-α₃) α₁ (by linear_combination -lin)
  · exact gaussian_dvd_linear co12 dv12_1 dv12_2 α₃ α₁ α₂ (by linear_combination lin)
  · apply gaussian_dvd_linear co01 dv01_1 dv01_0 (α₂-α₃) (α₂-α₁) α₂
    linear_combination -α₂*acast-lin
  · apply gaussian_dvd_linear co024 dv024_0 dv024_2 (α₁-α₃) α₃ (α₂-α₃)
    linear_combination lin+α₃*acast
  · apply gaussian_dvd_linear co03 dv03_3 dv03_0 (α₁-α₂) (α₃-α₂) (-α₂)
    linear_combination lin+α₂*acast

end
end NoFourCircle.Arithmetic
