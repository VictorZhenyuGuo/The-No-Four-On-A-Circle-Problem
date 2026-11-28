import NoFourOnACircleV3_3_ArithmeticOrdering

/-! # Balancing the opposite area products and the small-tau alternative -/
namespace NoFourCircle.Arithmetic
noncomputable section

def areaBalanced (p q r : GaussianInt) : Prop :=
  gaussianArea q r*gaussianArea p q≤fourthTriangleArea p q r*gaussianArea p r

theorem areaBalanced_or_rebase (p q r : GaussianInt) :
    areaBalanced p q r ∨ areaBalanced (q-p) (r-p) (-p) := by
  have a0 : fourthTriangleArea (q-p) (r-p) (-p)=gaussianArea q r := by
    dsimp [fourthTriangleArea,gaussianArea];ring
  have a1 : gaussianArea (r-p) (-p)=gaussianArea p r := by dsimp [gaussianArea];ring
  have a2 : gaussianArea (q-p) (-p)=gaussianArea p q := by dsimp [gaussianArea];ring
  have a3 : gaussianArea (q-p) (r-p)=fourthTriangleArea p q r := rfl
  dsimp [areaBalanced]
  rw [a0,a1,a2,a3]
  by_contra h
  push_neg at h
  nlinarith only [h.1,h.2]

theorem rebase_positive (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r) :
    0<gaussianArea (q-p) (r-p) ∧ 0<gaussianArea (r-p) (-p) := by
  have pr:=cyclic_area_transitive p q r cyclic pq qr
  refine ⟨fourthTriangleArea_pos p q r cyclic pq qr pr,?_⟩
  have eq : gaussianArea (r-p) (-p)=gaussianArea p r := by dsimp [gaussianArea];ring
  simpa only [eq] using pr

theorem rebase_sites (o p q r : GaussianInt) :
    translatedGaussianSites (o+p) (q-p) (r-p) (-p)=translatedGaussianSites o p q r := by
  have qeq : o+p+(q-p)=o+q := by ring
  have req : o+p+(r-p)=o+r := by ring
  have oeq : o+p+-p=o := by ring
  ext z
  simp only [translatedGaussianSites,qeq,req,oeq,Finset.mem_insert,Finset.mem_singleton]
  tauto

namespace SideParameters

def upperProduct (v : SideParameters) : ℕ := v 0*v 2*(v 9)^2
def lowerProduct (v : SideParameters) : ℕ := v 1*v 3*(v 10)^2
def sideProduct (v : SideParameters) : ℕ := v 5*v 6*v 7*v 8

theorem opposite_area_products (v : SideParameters) :
    area v 0*area v 2=upperProduct v*sideProduct v ∧
    area v 1*area v 3=lowerProduct v*sideProduct v := by
  dsimp [area,upperProduct,lowerProduct,sideProduct]
  constructor <;> ring

theorem product_balance (v : SideParameters) (vp : Positive v)
    (balance : area v 1*area v 3≤area v 0*area v 2) :
    lowerProduct v≤upperProduct v := by
  rw [(opposite_area_products v).1,(opposite_area_products v).2] at balance
  have sp : 0<sideProduct v := mul_pos (mul_pos (mul_pos (vp 5) (vp 6)) (vp 7)) (vp 8)
  exact Nat.le_of_mul_le_mul_right balance sp

end SideParameters

/-- The coefficient ordering needed for the small-tau alternative is
obtained from the actual raw-area product ordering. -/
theorem balanced_factors (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r) (balance : areaBalanced p q r)
    (e : Finset (Fin 5) → ℕ) (ep : ∀ s,0<e s)
    (reconstruct : ∀ j,cyclicAreaData p q r j=
      ∏ s∈Finset.univ.filter (fun s : Finset (Fin 5) => j∈s),e s)
    (support : ∀ s,s∉quadrilateralFactorSets→e s=1) :
    SideParameters.lowerProduct (SideParameters.ofFactors e)≤
      SideParameters.upperProduct (SideParameters.ofFactors e) := by
  have pr:=cyclic_area_transitive p q r cyclic pq qr
  have a0:=fourthTriangleArea_pos p q r cyclic pq qr pr
  have natbalance : cyclicAreaData p q r 1*cyclicAreaData p q r 3≤
      cyclicAreaData p q r 0*cyclicAreaData p q r 2 := by
    have b:=balance
    dsimp [areaBalanced] at b
    apply Int.ofNat_le.mp
    push_cast
    change ((gaussianArea q r).natAbs:ℤ)*(gaussianArea p q).natAbs≤
      ((fourthTriangleArea p q r).natAbs:ℤ)*(gaussianArea p r).natAbs
    simpa only [Int.natCast_natAbs,abs_of_pos pq,abs_of_pos qr,abs_of_pos pr,abs_of_pos a0] using b
  apply SideParameters.product_balance _ (fun i => ep _)
  have multiplied :
      (SideParameters.area (SideParameters.ofFactors e) 1*SideParameters.area (SideParameters.ofFactors e) 3)*
        e Finset.univ^2≤
      (SideParameters.area (SideParameters.ofFactors e) 0*SideParameters.area (SideParameters.ofFactors e) 2)*
        e Finset.univ^2 := by
    have h0:=SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 0
    have h1:=SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 1
    have h2:=SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 2
    have h3:=SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 3
    rw [h0,h1,h2,h3] at natbalance
    nlinarith only [natbalance]
  exact Nat.le_of_mul_le_mul_right multiplied (pow_pos (ep _) _)

end
end NoFourCircle.Arithmetic
