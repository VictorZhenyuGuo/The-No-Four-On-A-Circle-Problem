import NoFourOnACircleV3_3_ArithmeticSigmaFamilies
import NoFourOnACircleV3_3_ArithmeticTauWeighted

/-! # The arithmetic parameter family for the small-tau count -/
namespace NoFourCircle.Arithmetic
noncomputable section

def tauLeft (t : TauConfiguration) (i : Fin 3) : ℕ := (t i).1
def tauRight (t : TauConfiguration) (i : Fin 3) : ℕ := (t i).2.1
def tauGaussian (t : TauConfiguration) (i : Fin 3) : GaussianInt := (t i).2.2

abbrev SmallTauPoint := TauConfiguration×SigmaTuple

/-- Explicit algebraic constraints, all established for an actual primitive
cyclic quadrilateral by the factorization theorem. -/
structure SmallTauModel (q : SmallTauPoint) : Prop where
  factorsPositive : ∀ i,0<tauLeft q.1 i ∧ 0<tauRight q.1 i ∧ tauGaussian q.1 i≠0
  sigmaPrimitive : IsCoprime (q.2 1) (q.2 3)
  sigmaPositive : q.2 1≠0 ∧ q.2 3≠0
  coefficients : ∃ a b c : GaussianInt,
    a*((tauRight q.1 0:GaussianInt)*tauGaussian q.1 0)+
    b*((tauLeft q.1 2:GaussianInt)*star (tauGaussian q.1 2))+
    c*((tauLeft q.1 1:GaussianInt)*star (tauGaussian q.1 1))=1
  first : (tauLeft q.1 1:GaussianInt)*star (q.2 0)*star (tauGaussian q.1 1)=
    (tauRight q.1 0:GaussianInt)*q.2 3*tauGaussian q.1 0-
    (tauRight q.1 2:GaussianInt)*q.2 1*tauGaussian q.1 2
  second : (tauLeft q.1 1:GaussianInt)*star (q.2 2)*tauGaussian q.1 1=
    (tauLeft q.1 0:GaussianInt)*star (q.2 1)*tauGaussian q.1 0+
    (tauLeft q.1 2:GaussianInt)*star (q.2 3)*tauGaussian q.1 2
  normIdentity : tauNorms q.1 0+tauNorms q.1 2=tauNorms q.1 1

theorem SmallTauModel.norm_positive {q : SmallTauPoint} (model : SmallTauModel q) (i : Fin 3) :
    0<tauNorms q.1 i := by
  obtain ⟨lp,rp,gn⟩ := model.factorsPositive i
  exact mul_pos (mul_pos lp rp)
    (Nat.pos_of_ne_zero ((gaussianNorm_eq_zero (tauGaussian q.1 i)).not.mpr gn))

namespace GaussianQuadrilateralFactors

variable {a b c : GaussianInt} {e : Finset (Fin 5) → ℕ}

def tauConfiguration (f : GaussianQuadrilateralFactors a b c e) : TauConfiguration :=
  ![(e {0,1},e {2,3},f.τ₁),(e {0,2,4},e {1,3,4},f.τ₂),(e {0,3},e {1,2},f.τ₃)]

def sigmaTuple (f : GaussianQuadrilateralFactors a b c e) : SigmaTuple := ![f.σ₀,f.σ₁,f.σ₂,f.σ₃]

/-- Every actual factorization satisfies the small-tau model; its
primitivity and congruence hypotheses are therefore derived facts. -/
theorem smallTauModel (f : GaussianQuadrilateralFactors a b c e)
    (ep : ∀ s,0<e s)
    (coprime : ∀ s t,¬s⊆t→¬t⊆s→Nat.Coprime (e s) (e t))
    (an : a≠0) (bn : b≠0) (cn : c≠0)
    (primitive : ∃ s₁ s₂ s₃ : GaussianInt,s₁*a+s₂*b+s₃*c=1)
    (conjugate : (e {0,1}:GaussianInt)*star f.σ₁*f.τ₁+
      (e {0,3}:GaussianInt)*star f.σ₃*f.τ₃=(e {0,2,4}:GaussianInt)*star f.σ₂*f.τ₂)
    (norm : e {0,1}*e {2,3}*gaussianNorm f.τ₁+e {0,3}*e {1,2}*gaussianNorm f.τ₃=
      e {0,2,4}*e {1,3,4}*gaussianNorm f.τ₂) :
    SmallTauModel (f.tauConfiguration,f.sigmaTuple) := by
  have tn₁ : f.τ₁≠0 := by intro eq;apply an;rw [f.vertex₁,eq,mul_zero]
  have tn₂ : f.τ₂≠0 := by intro eq;apply bn;rw [f.vertex₂,eq,mul_zero]
  have tn₃ : f.τ₃≠0 := by intro eq;apply cn;rw [f.vertex₃,eq,mul_zero]
  refine ⟨?_,f.sigma_pair_coprime coprime,?_,f.tau_coefficients_primitive primitive,?_,?_,norm⟩
  · intro i
    fin_cases i
    · exact ⟨ep _,ep _,tn₁⟩
    · exact ⟨ep _,ep _,tn₂⟩
    · exact ⟨ep _,ep _,tn₃⟩
  · exact ⟨(f.sigma_ne ep).2.1,(f.sigma_ne ep).2.2.2⟩
  · exact (f.side_relations ep).2.1.symm
  · exact conjugate.symm

theorem smallTau_budget (f : GaussianQuadrilateralFactors a b c e) (Z R : ℕ)
    (bound : Z*gaussianNorm b≤R) :
    tauRight f.tauConfiguration 1^2*gaussianNorm (tauGaussian f.tauConfiguration 1)*Z*
      (gaussianNorm (f.sigmaTuple 1)*gaussianNorm (f.sigmaTuple 3))≤R := by
  have hb:=congrArg gaussianNorm f.vertex₂
  simp only [map_mul,gaussianNorm_natCast] at hb
  change e {1,3,4}^2*gaussianNorm f.τ₂*Z*(gaussianNorm f.σ₁*gaussianNorm f.σ₃)≤R
  nlinarith only [bound,congrArg (fun n : ℕ => Z*n) hb]

end GaussianQuadrilateralFactors
end
end NoFourCircle.Arithmetic
