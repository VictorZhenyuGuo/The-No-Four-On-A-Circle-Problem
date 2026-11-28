import NoFourOnACircleV3_3_ArithmeticQuadrilateralRelations
import NoFourOnACircleV3_3_ArithmeticAreaCommon

/-! # Primitive normalization of an actual cyclic quadrilateral -/
namespace NoFourCircle.Arithmetic
noncomputable section

theorem exists_primitive_gaussian_triple (p q r : GaussianInt) (pn : p≠0) :
    ∃ δ a b c : GaussianInt,δ≠0 ∧ p=δ*a ∧ q=δ*b ∧ r=δ*c ∧
      ∃ s₁ s₂ s₃ : GaussianInt,s₁*a+s₂*b+s₃*c=1 := by
  obtain ⟨η,x,y,hn,pe,qe,xy⟩ := exists_primitive_gaussian_factors p q pn
  obtain ⟨δ,z,c,dn,he,re,zc⟩ := exists_primitive_gaussian_factors η r hn
  obtain ⟨u,v,bez⟩ := xy
  obtain ⟨s,t,bez₂⟩ := zc
  refine ⟨δ,z*x,z*y,c,dn,?_,?_,re,s*u,s*v,t,?_⟩
  · rw [pe,he];ring
  · rw [qe,he];ring
  · linear_combination s*z*bez+bez₂

def cyclicAreaData (p q r : GaussianInt) : Fin 5 → ℕ :=
  ![(fourthTriangleArea p q r).natAbs,(gaussianArea q r).natAbs,
    (gaussianArea p r).natAbs,(gaussianArea p q).natAbs,
    (gaussianArea q r+gaussianArea p q).natAbs]

theorem cyclicAreaData_properties (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r) :
    (∀ i,0<cyclicAreaData p q r i) ∧
    cyclicAreaData p q r 0+cyclicAreaData p q r 2=cyclicAreaData p q r 4 ∧
    cyclicAreaData p q r 1+cyclicAreaData p q r 3=cyclicAreaData p q r 4 ∧
    (cyclicAreaData p q r 1:GaussianInt)*p+(cyclicAreaData p q r 3:GaussianInt)*r=
      (cyclicAreaData p q r 2:GaussianInt)*q ∧
    cyclicAreaData p q r 1*gaussianNorm p+cyclicAreaData p q r 3*gaussianNorm r=
      cyclicAreaData p q r 2*gaussianNorm q := by
  have pr := cyclic_area_transitive p q r cyclic pq qr
  have fourth := fourthTriangleArea_pos p q r cyclic pq qr pr
  have sumpos := add_pos qr pq
  have h0 : (cyclicAreaData p q r 0:ℤ)=fourthTriangleArea p q r := by
    change ((_:ℤ).natAbs:ℤ)=_;rw [Int.natCast_natAbs,abs_of_pos fourth]
  have h1 : (cyclicAreaData p q r 1:ℤ)=gaussianArea q r := by
    change ((_:ℤ).natAbs:ℤ)=_;rw [Int.natCast_natAbs,abs_of_pos qr]
  have h2 : (cyclicAreaData p q r 2:ℤ)=gaussianArea p r := by
    change ((_:ℤ).natAbs:ℤ)=_;rw [Int.natCast_natAbs,abs_of_pos pr]
  have h3 : (cyclicAreaData p q r 3:ℤ)=gaussianArea p q := by
    change ((_:ℤ).natAbs:ℤ)=_;rw [Int.natCast_natAbs,abs_of_pos pq]
  have h4 : (cyclicAreaData p q r 4:ℤ)=gaussianArea q r+gaussianArea p q := by
    change ((_:ℤ).natAbs:ℤ)=_;rw [Int.natCast_natAbs,abs_of_pos sumpos]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    all_goals change 0<Int.natAbs _;apply Int.natAbs_pos.mpr;omega
  · apply Int.ofNat_inj.mp
    push_cast
    rw [h0,h2,h4,fourthTriangleArea_eq]
    ring
  · apply Int.ofNat_inj.mp
    push_cast
    rw [h1,h3,h4]
  · have h:=cyclic_area_linear p q r
    have g1 : (cyclicAreaData p q r 1:GaussianInt)=(gaussianArea q r:GaussianInt) := by exact_mod_cast h1
    have g2 : (cyclicAreaData p q r 2:GaussianInt)=(gaussianArea p r:GaussianInt) := by exact_mod_cast h2
    have g3 : (cyclicAreaData p q r 3:GaussianInt)=(gaussianArea p q:GaussianInt) := by exact_mod_cast h3
    rw [g1,g2,g3]
    linear_combination h
  · have h:=cyclic_area_norm p q r cyclic
    apply Int.ofNat_inj.mp
    push_cast
    rw [h1,h2,h3]
    change gaussianArea q r*(p.norm.natAbs:ℤ)+gaussianArea p q*(r.norm.natAbs:ℤ)=
      gaussianArea p r*(q.norm.natAbs:ℤ)
    rw [GaussianInt.abs_natCast_norm,GaussianInt.abs_natCast_norm,GaussianInt.abs_natCast_norm]
    linear_combination h

/-- Every cyclic quadrilateral in positive angular order has the full
Gaussian six-side parametrization after removing one common Gaussian
factor. This uses the actual geometric predicate, not an assumed arithmetic
parametrization. -/
theorem cyclic_quadrilateral_factorization (p q r : GaussianInt)
    (cyclic : GaussianCyclic p q r)
    (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r) :
    ∃ δ a b c : GaussianInt,∃ e : Finset (Fin 5) → ℕ,
      δ≠0 ∧ p=δ*a ∧ q=δ*b ∧ r=δ*c ∧
      (∃ s₁ s₂ s₃ : GaussianInt,s₁*a+s₂*b+s₃*c=1) ∧
      (∀ s,0<e s) ∧
      (∀ j,cyclicAreaData p q r j=∏ s∈Finset.univ.filter (fun s : Finset (Fin 5) => j∈s),e s) ∧
      (∀ s t,¬s⊆t→¬t⊆s→Nat.Coprime (e s) (e t)) ∧
      (∀ s,s∉quadrilateralFactorSets→e s=1) ∧
      Nonempty (GaussianQuadrilateralFactors a b c e) := by
  have pn : p≠0 := by intro eq;rw [eq] at pq;simp [gaussianArea] at pq
  have qn : q≠0 := by intro eq;rw [eq] at pq;simp [gaussianArea] at pq
  obtain ⟨δ,a,b,c,dn,pe,qe,re,primitive⟩ := exists_primitive_gaussian_triple p q r pn
  obtain ⟨positive,even,odd,linear,norm⟩ := cyclicAreaData_properties p q r cyclic pq qr
  obtain ⟨e,_,ep,reconstruct,coprime,support⟩ := simultaneous_gcd_quadrilateral
    (cyclicAreaData p q r) positive even odd
  have bn : b≠0 := by intro eq;apply qn;rw [qe,eq,mul_zero]
  have lina : (cyclicAreaData p q r 1:GaussianInt)*a+(cyclicAreaData p q r 3:GaussianInt)*c=
      (cyclicAreaData p q r 2:GaussianInt)*b := by
    apply mul_left_cancel₀ dn
    linear_combination linear-(cyclicAreaData p q r 1:GaussianInt)*pe-
      (cyclicAreaData p q r 3:GaussianInt)*re+(cyclicAreaData p q r 2:GaussianInt)*qe
  have norma : cyclicAreaData p q r 1*gaussianNorm a+cyclicAreaData p q r 3*gaussianNorm c=
      cyclicAreaData p q r 2*gaussianNorm b := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ((gaussianNorm_eq_zero δ).not.mpr dn))
    have np:=congrArg gaussianNorm pe
    have nq:=congrArg gaussianNorm qe
    have nr:=congrArg gaussianNorm re
    simp only [map_mul] at np nq nr
    nlinarith only [norm,congrArg (fun n : ℕ => cyclicAreaData p q r 1*n) np,
      congrArg (fun n : ℕ => cyclicAreaData p q r 2*n) nq,
      congrArg (fun n : ℕ => cyclicAreaData p q r 3*n) nr]
  exact ⟨δ,a,b,c,e,dn,pe,qe,re,primitive,ep,reconstruct,coprime,support,
    nonempty_gaussianQuadrilateralFactors _ e ep reconstruct coprime support even odd a b c bn lina norma primitive⟩

end
end NoFourCircle.Arithmetic
