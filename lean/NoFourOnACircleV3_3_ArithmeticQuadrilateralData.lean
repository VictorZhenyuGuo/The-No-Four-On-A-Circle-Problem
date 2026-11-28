import NoFourOnACircleV3_3_ArithmeticBalance
import NoFourOnACircleV3_3_ArithmeticSmallTauModel
import NoFourOnACircleV3_3_ArithmeticMainModel

/-! # Concrete arithmetic data for an actual primitive cyclic triple -/
namespace NoFourCircle.Arithmetic
noncomputable section

def PrimitiveGaussianTriple (p q r : GaussianInt) : Prop :=
  ∃ a b c : GaussianInt,a*p+b*q+c*r=1

def normalizedTotalArea (p q r : GaussianInt) : ℕ :=
  cyclicAreaData p q r 4/rawAreaGcd p q r

structure PrimitiveQuadrilateralData (p q r : GaussianInt) where
  cyclic : GaussianCyclic p q r
  pq : 0<gaussianArea p q
  qr : 0<gaussianArea q r
  primitive : PrimitiveGaussianTriple p q r
  e : Finset (Fin 5) → ℕ
  ep : ∀ s,0<e s
  reconstruct : ∀ j,cyclicAreaData p q r j=
    ∏ s∈Finset.univ.filter (fun s : Finset (Fin 5) => j∈s),e s
  coprime : ∀ s t,¬s⊆t→¬t⊆s→Nat.Coprime (e s) (e t)
  support : ∀ s,s∉quadrilateralFactorSets→e s=1
  factors : GaussianQuadrilateralFactors p q r e

theorem nonempty_primitiveQuadrilateralData (p q r : GaussianInt)
    (cyclic : GaussianCyclic p q r) (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r)
    (primitive : PrimitiveGaussianTriple p q r) : Nonempty (PrimitiveQuadrilateralData p q r) := by
  obtain ⟨positive,even,odd,linear,norm⟩ := cyclicAreaData_properties p q r cyclic pq qr
  obtain ⟨e,_,ep,reconstruct,coprime,support⟩ := simultaneous_gcd_quadrilateral
    (cyclicAreaData p q r) positive even odd
  have qn : q≠0 := by intro eq;rw [eq] at pq;simp [gaussianArea] at pq
  obtain ⟨f⟩ := nonempty_gaussianQuadrilateralFactors (cyclicAreaData p q r) e ep
    reconstruct coprime support even odd p q r qn linear norm primitive
  exact ⟨⟨cyclic,pq,qr,primitive,e,ep,reconstruct,coprime,support,f⟩⟩

def primitiveQuadrilateralData (p q r : GaussianInt)
    (cyclic : GaussianCyclic p q r) (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r)
    (primitive : PrimitiveGaussianTriple p q r) : PrimitiveQuadrilateralData p q r :=
  Classical.choice (nonempty_primitiveQuadrilateralData p q r cyclic pq qr primitive)

def smallTauVertices (q : SmallTauPoint) : GaussianTriple :=
  ((tauRight q.1 0:GaussianInt)*q.2 2*q.2 3*tauGaussian q.1 0,
    (tauRight q.1 1:GaussianInt)*q.2 1*q.2 3*tauGaussian q.1 1,
    (tauRight q.1 2:GaussianInt)*q.2 1*q.2 2*tauGaussian q.1 2)

def mainVertices (q : MainPoint) : GaussianTriple :=
  ((q.1 8:GaussianInt)*q.2.1 2*q.2.1 3*q.2.2.1,
    mainMiddle q,
    (q.1 7:GaussianInt)*q.2.1 1*q.2.1 2*q.2.2.2.2)

namespace PrimitiveQuadrilateralData

variable {p q r : GaussianInt}

def parameters (d : PrimitiveQuadrilateralData p q r) : SideParameters := SideParameters.ofFactors d.e
def smallPoint (d : PrimitiveQuadrilateralData p q r) : SmallTauPoint :=
  (d.factors.tauConfiguration,d.factors.sigmaTuple)
def mainPoint (d : PrimitiveQuadrilateralData p q r) : MainPoint :=
  (d.parameters,d.factors.sigmaTuple,(d.factors.τ₁,d.factors.τ₂,d.factors.τ₃))

theorem vertex_nonzero (d : PrimitiveQuadrilateralData p q r) : p≠0 ∧ q≠0 ∧ r≠0 := by
  have pq:=d.pq
  have qr:=d.qr
  refine ⟨?_,?_,?_⟩
  · intro eq;rw [eq] at pq;simp [gaussianArea] at pq
  · intro eq;rw [eq] at pq;simp [gaussianArea] at pq
  · intro eq;rw [eq] at qr;simp [gaussianArea] at qr

theorem parameter_good (d : PrimitiveQuadrilateralData p q r) : SideParameters.Good d.parameters := by
  obtain ⟨_,even,odd,_,_⟩ := cyclicAreaData_properties p q r d.cyclic d.pq d.qr
  exact SideParameters.good_ofFactors (cyclicAreaData p q r) d.e d.ep d.reconstruct d.coprime d.support even odd

theorem parameter_nonsymmetric (d : PrimitiveQuadrilateralData p q r) (o : GaussianInt)
    (asym : ¬SquareDeletion.isosceles (translatedGaussianSites o p q r)) :
    SideParameters.area d.parameters 2≠SideParameters.area d.parameters 1 ∧
    SideParameters.area d.parameters 2≠SideParameters.area d.parameters 3 :=
  asymmetric_area_conditions o p q r d.cyclic d.pq d.qr asym d.e d.reconstruct d.support

theorem parameter_balanced (d : PrimitiveQuadrilateralData p q r) (bal : areaBalanced p q r) :
    SideParameters.lowerProduct d.parameters≤SideParameters.upperProduct d.parameters :=
  balanced_factors p q r d.cyclic d.pq d.qr bal d.e d.ep d.reconstruct d.support

theorem parameter_total (d : PrimitiveQuadrilateralData p q r) :
    SideParameters.area d.parameters 4=normalizedTotalArea p q r :=
  (normalized_area_of_factors p q r d.e d.ep d.reconstruct d.coprime d.support 4).symm

theorem parameter_nonsymmetric_of_raw (d : PrimitiveQuadrilateralData p q r)
    (ns₁ : gaussianArea p r≠gaussianArea q r) (ns₂ : gaussianArea p r≠gaussianArea p q) :
    SideParameters.area d.parameters 2≠SideParameters.area d.parameters 1 ∧
    SideParameters.area d.parameters 2≠SideParameters.area d.parameters 3 := by
  have pr:=cyclic_area_transitive p q r d.cyclic d.pq d.qr
  have h1:=SideParameters.area_ofFactors (cyclicAreaData p q r) d.e d.reconstruct d.support 1
  have h2:=SideParameters.area_ofFactors (cyclicAreaData p q r) d.e d.reconstruct d.support 2
  have h3:=SideParameters.area_ofFactors (cyclicAreaData p q r) d.e d.reconstruct d.support 3
  constructor
  · intro eq
    dsimp only [parameters] at eq
    have same : (gaussianArea p r).natAbs=(gaussianArea q r).natAbs := h2.trans (by rw [eq,←h1];rfl)
    have cast:=congrArg (Nat.cast : ℕ → ℤ) same
    exact ns₁ (by simpa only [Int.natCast_natAbs,abs_of_pos pr,abs_of_pos d.qr] using cast)
  · intro eq
    dsimp only [parameters] at eq
    have same : (gaussianArea p r).natAbs=(gaussianArea p q).natAbs := h2.trans (by rw [eq,←h3];rfl)
    have cast:=congrArg (Nat.cast : ℕ → ℤ) same
    exact ns₂ (by simpa only [Int.natCast_natAbs,abs_of_pos pr,abs_of_pos d.pq] using cast)

theorem small_model (d : PrimitiveQuadrilateralData p q r) : SmallTauModel d.smallPoint := by
  obtain ⟨_,even,odd,linear,norm⟩ := cyclicAreaData_properties p q r d.cyclic d.pq d.qr
  exact d.factors.smallTauModel d.ep d.coprime d.vertex_nonzero.1 d.vertex_nonzero.2.1
    d.vertex_nonzero.2.2 d.primitive
    (d.factors.conjugate_relation _ d.ep d.reconstruct d.support linear)
    (d.factors.tau_norm_relation _ d.ep d.reconstruct d.support norm)

theorem small_vertices (d : PrimitiveQuadrilateralData p q r) : smallTauVertices d.smallPoint=(p,q,r) :=
  Prod.ext d.factors.vertex₁.symm (Prod.ext d.factors.vertex₂.symm d.factors.vertex₃.symm)

theorem small_budget (d : PrimitiveQuadrilateralData p q r) (Z R : ℕ) (bound : Z*gaussianNorm q≤R) :
    tauRight d.smallPoint.1 1^2*gaussianNorm (tauGaussian d.smallPoint.1 1)*Z*
      (gaussianNorm (d.smallPoint.2 1)*gaussianNorm (d.smallPoint.2 3))≤R :=
  d.factors.smallTau_budget Z R bound

theorem main_model (d : PrimitiveQuadrilateralData p q r) : MainModel d.mainPoint := by
  obtain ⟨_,even,odd,linear,_⟩ := cyclicAreaData_properties p q r d.cyclic d.pq d.qr
  have equations:=d.factors.tau_determination _ d.ep d.reconstruct d.support even odd linear
  refine ⟨d.parameter_good,d.factors.norm₀,d.factors.norm₁,d.factors.norm₂,d.factors.norm₃,
    equations.1,equations.2,?_⟩
  obtain ⟨a,b,c,bez⟩ := d.primitive
  refine ⟨a,b,c,?_⟩
  change a*((d.e {2,3}:GaussianInt)*d.factors.σ₂*d.factors.σ₃*d.factors.τ₁)+
    b*((d.e {1,3,4}:GaussianInt)*d.factors.σ₁*d.factors.σ₃*d.factors.τ₂)+
    c*((d.e {1,2}:GaussianInt)*d.factors.σ₁*d.factors.σ₂*d.factors.τ₃)=1
  linear_combination bez-a*d.factors.vertex₁-b*d.factors.vertex₂-c*d.factors.vertex₃

theorem main_vertices (d : PrimitiveQuadrilateralData p q r) : mainVertices d.mainPoint=(p,q,r) :=
  Prod.ext d.factors.vertex₁.symm (Prod.ext d.factors.vertex₂.symm d.factors.vertex₃.symm)

theorem main_middle (d : PrimitiveQuadrilateralData p q r) : mainMiddle d.mainPoint=q :=
  d.factors.vertex₂.symm

/-- This exact identity gives the small-tau alternative directly, without
needing to balance the two opposite area products. -/
theorem middle_norm_identity (d : PrimitiveQuadrilateralData p q r) :
    tauNorms d.smallPoint.1 1*mainWeight d.parameters=
      SideParameters.area d.parameters 4*gaussianNorm q := by
  have norm:=congrArg gaussianNorm d.factors.vertex₂
  simp only [map_mul,gaussianNorm_natCast,d.factors.norm₁,d.factors.norm₃] at norm
  change (d.e {0,2,4}*d.e {1,3,4}*gaussianNorm d.factors.τ₂)*
    (d.e {1}*d.e {3}*d.e {4}*(d.e {1,3,4})^2)=
      (d.e {4}*d.e {0,2,4}*d.e {1,3,4})*gaussianNorm q
  nlinarith only [congrArg (fun n : ℕ => (d.e {4}*d.e {0,2,4}*d.e {1,3,4})*n) norm]

theorem small_of_large_weight (d : PrimitiveQuadrilateralData p q r)
    (R : ℕ) (norm : gaussianNorm q≤R) (large : R≤mainWeight d.parameters) :
    tauNorms d.smallPoint.1 1≤SideParameters.area d.parameters 4 := by
  have weightpos : 0<mainWeight d.parameters := by
    have h:=d.parameter_good.1
    exact mul_pos (mul_pos (mul_pos (h 1) (h 3)) (h 4)) (pow_pos (h 10) 2)
  apply Nat.le_of_mul_le_mul_right _ weightpos
  rw [d.middle_norm_identity]
  exact Nat.mul_le_mul_left _ (norm.trans large)

end PrimitiveQuadrilateralData
end
end NoFourCircle.Arithmetic
