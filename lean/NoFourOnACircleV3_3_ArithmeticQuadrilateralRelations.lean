import NoFourOnACircleV3_3_ArithmeticQuadrilateralFactors

/-! # Relations between the Gaussian quadrilateral parameters -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

namespace GaussianQuadrilateralFactors

variable {a b c : GaussianInt} {e : Finset (Fin 5) → ℕ}

theorem sigma_ne (f : GaussianQuadrilateralFactors a b c e) (ep : ∀ s,0<e s) :
    f.σ₀≠0 ∧ f.σ₁≠0 ∧ f.σ₂≠0 ∧ f.σ₃≠0 := by
  have h (z : GaussianInt) (s : Finset (Fin 5)) (hz : gaussianNorm z=e s) : z≠0 := by
    intro eq;rw [eq,gaussianNorm_zero] at hz;have hp:=ep s;omega
  exact ⟨h _ _ f.norm₀,h _ _ f.norm₁,h _ _ f.norm₂,h _ _ f.norm₃⟩

theorem side_relations (f : GaussianQuadrilateralFactors a b c e) (ep : ∀ s,0<e s) :
    (e {1,3,4}:GaussianInt)*f.σ₃*f.τ₂-(e {1,2}:GaussianInt)*f.σ₂*f.τ₃=
      (e {0,1}:GaussianInt)*star f.σ₀*star f.τ₁ ∧
    (e {2,3}:GaussianInt)*f.σ₃*f.τ₁-(e {1,2}:GaussianInt)*f.σ₁*f.τ₃=
      (e {0,2,4}:GaussianInt)*star f.σ₀*star f.τ₂ ∧
    (e {2,3}:GaussianInt)*f.σ₂*f.τ₁-(e {1,3,4}:GaussianInt)*f.σ₁*f.τ₂=
      (e {0,3}:GaussianInt)*star f.σ₀*star f.τ₃ := by
  obtain ⟨_,n₁,n₂,n₃⟩ := f.sigma_ne ep
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ n₁
    linear_combination f.side₁-f.vertex₂+f.vertex₃
  · apply mul_left_cancel₀ n₂
    linear_combination f.side₂-f.vertex₁+f.vertex₃
  · apply mul_left_cancel₀ n₃
    linear_combination f.side₃-f.vertex₁+f.vertex₂

theorem conjugate_relation (f : GaussianQuadrilateralFactors a b c e)
    (d : Fin 5 → ℕ) (ep : ∀ s,0<e s)
    (reconstruct : ∀ j,d j=∏ s∈Finset.univ.filter (fun s : Finset (Fin 5) => j∈s),e s)
    (support : ∀ s,s∉quadrilateralFactorSets→e s=1)
    (linear : (d 1:GaussianInt)*a+(d 3:GaussianInt)*c=(d 2:GaussianInt)*b) :
    (e {0,1}:GaussianInt)*star f.σ₁*f.τ₁+(e {0,3}:GaussianInt)*star f.σ₃*f.τ₃=
      (e {0,2,4}:GaussianInt)*star f.σ₂*f.τ₂ := by
  obtain ⟨_,h1,h2,h3,_⟩ := quadrilateral_factor_products d e reconstruct support
  have enz (s : Finset (Fin 5)) : (e s:GaussianInt)≠0 := by exact_mod_cast (ep s).ne'
  obtain ⟨_,n₁,n₂,n₃⟩ := f.sigma_ne ep
  apply mul_left_cancel₀ (show
    (e {1,2}:GaussianInt)*e {2,3}*e {1,3,4}*e Finset.univ*f.σ₁*f.σ₂*f.σ₃≠0 by
      simp only [ne_eq,mul_eq_zero];tauto)
  simp only [h1,h2,h3,f.vertex₁,f.vertex₂,f.vertex₃] at linear
  simp only [Nat.cast_mul] at linear
  have n1 : (e {1}:GaussianInt)=f.σ₁*star f.σ₁ := by rw [← f.norm₁,gaussianNorm_cast]
  have n2 : (e {2}:GaussianInt)=f.σ₂*star f.σ₂ := by rw [← f.norm₂,gaussianNorm_cast]
  have n3 : (e {3}:GaussianInt)=f.σ₃*star f.σ₃ := by rw [← f.norm₃,gaussianNorm_cast]
  rw [n1,n2,n3] at linear
  linear_combination linear

theorem tau_norm_relation (f : GaussianQuadrilateralFactors a b c e)
    (d : Fin 5 → ℕ) (ep : ∀ s,0<e s)
    (reconstruct : ∀ j,d j=∏ s∈Finset.univ.filter (fun s : Finset (Fin 5) => j∈s),e s)
    (support : ∀ s,s∉quadrilateralFactorSets→e s=1)
    (norm : d 1*gaussianNorm a+d 3*gaussianNorm c=d 2*gaussianNorm b) :
    e {0,1}*e {2,3}*gaussianNorm f.τ₁+e {0,3}*e {1,2}*gaussianNorm f.τ₃=
      e {0,2,4}*e {1,3,4}*gaussianNorm f.τ₂ := by
  obtain ⟨_,h1,h2,h3,_⟩ := quadrilateral_factor_products d e reconstruct support
  apply Nat.eq_of_mul_eq_mul_left (show
    0<e {1}*e {2}*e {3}*e {1,2}*e {2,3}*e {1,3,4}*e Finset.univ by
      repeat' first | apply mul_pos | apply ep)
  simp only [h1,h2,h3,f.vertex₁,f.vertex₂,f.vertex₃] at norm
  simp only [map_mul,gaussianNorm_natCast,f.norm₁,f.norm₂,f.norm₃] at norm
  nlinarith only [norm]

theorem tau_determination (f : GaussianQuadrilateralFactors a b c e)
    (d : Fin 5 → ℕ) (ep : ∀ s,0<e s)
    (reconstruct : ∀ j,d j=∏ s∈Finset.univ.filter (fun s : Finset (Fin 5) => j∈s),e s)
    (support : ∀ s,s∉quadrilateralFactorSets→e s=1)
    (even : d 0+d 2=d 4) (odd : d 1+d 3=d 4)
    (linear : (d 1:GaussianInt)*a+(d 3:GaussianInt)*c=(d 2:GaussianInt)*b) :
    (e {4}:GaussianInt)*f.τ₁=
      (e {1,2}:GaussianInt)*f.σ₁*star f.σ₂*f.τ₂+
      (e {0,3}:GaussianInt)*star f.σ₀*star f.σ₃*star f.τ₂ ∧
    (e {4}:GaussianInt)*f.τ₃=
      (e {2,3}:GaussianInt)*star f.σ₂*f.σ₃*f.τ₂-
      (e {0,1}:GaussianInt)*star f.σ₀*star f.σ₁*star f.τ₂ := by
  obtain ⟨_,rel,_⟩ := f.side_relations ep
  have con := f.conjugate_relation d ep reconstruct support linear
  obtain ⟨_,area⟩ := quadrilateral_factor_relations d e ep reconstruct support even odd
  have ac : (e {1}:GaussianInt)*e {0,1}*e {1,2}+
      (e {3}:GaussianInt)*e {0,3}*e {2,3}=(e {4}:GaussianInt)*e {0,2,4} := by
    exact_mod_cast area
  have n1 : (e {1}:GaussianInt)=f.σ₁*star f.σ₁ := by rw [← f.norm₁,gaussianNorm_cast]
  have n3 : (e {3}:GaussianInt)=f.σ₃*star f.σ₃ := by rw [← f.norm₃,gaussianNorm_cast]
  rw [n1,n3] at ac
  have nz : (e {0,2,4}:GaussianInt)≠0 := by exact_mod_cast (ep _).ne'
  constructor
  · apply mul_left_cancel₀ nz
    linear_combination (e {0,3}:GaussianInt)*star f.σ₃*rel+
      (e {1,2}:GaussianInt)*f.σ₁*con-f.τ₁*ac
  · apply mul_left_cancel₀ nz
    linear_combination -(e {0,1}:GaussianInt)*star f.σ₁*rel+
      (e {2,3}:GaussianInt)*f.σ₃*con-f.τ₃*ac

end GaussianQuadrilateralFactors
end
end NoFourCircle.Arithmetic
