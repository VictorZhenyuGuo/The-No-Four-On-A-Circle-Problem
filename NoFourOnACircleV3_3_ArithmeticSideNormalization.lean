import NoFourOnACircleV3_3_ArithmeticSideParameters
import NoFourOnACircleV3_3_ArithmeticPrimitiveQuadrilateral

/-! # The omitted common factor is exactly the gcd of the raw areas -/
namespace NoFourCircle.Arithmetic
noncomputable section

namespace SideParameters

private def triangleFactors : Fin 3 → Fin 4 → Fin 11 :=
  ![![1,5,7,10],![2,7,8,9],![3,6,8,10]]

private theorem triangle_factor_prime (v : SideParameters) (p : ℕ) (pp : p.Prime)
    (i : Fin 3) (dvd : p∣area v ⟨i.val+1,by omega⟩) :
    ∃ j : Fin 4,p∣v (triangleFactors i j) := by
  have split (a b c d : ℕ) (h : p∣a*b*c*d) : ∃ j : Fin 4,p∣(![a,b,c,d] j) := by
    rcases pp.dvd_mul.mp h with h | h
    · rcases pp.dvd_mul.mp h with h | h
      · rcases pp.dvd_mul.mp h with h | h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  fin_cases i
  · obtain ⟨j,hj⟩ := split (v 1) (v 5) (v 7) (v 10) dvd
    refine ⟨j,?_⟩
    fin_cases j <;> exact hj
  · obtain ⟨j,hj⟩ := split (v 2) (v 7) (v 8) (v 9) dvd
    refine ⟨j,?_⟩
    fin_cases j <;> exact hj
  · obtain ⟨j,hj⟩ := split (v 3) (v 6) (v 8) (v 10) dvd
    refine ⟨j,?_⟩
    fin_cases j <;> exact hj

/-- Omitting the common factor leaves relatively prime area minors. -/
theorem normalized_area_gcd (v : SideParameters) (cop : Coprime v) :
    Nat.gcd (area v 3) (Nat.gcd (area v 2) (area v 1))=1 := by
  apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
  intro p pp dvd
  have p3 := dvd.trans (Nat.gcd_dvd_left (area v 3) _)
  have p2 := (dvd.trans (Nat.gcd_dvd_right (area v 3) _)).trans (Nat.gcd_dvd_left _ _)
  have p1 := (dvd.trans (Nat.gcd_dvd_right (area v 3) _)).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨i,pi⟩ := triangle_factor_prime v p pp 0 p1
  obtain ⟨j,pj⟩ := triangle_factor_prime v p pp 1 p2
  obtain ⟨k,pk⟩ := triangle_factor_prime v p pp 2 p3
  have combinations : ∀ i j k : Fin 4,
      (¬labels (triangleFactors 0 i)⊆labels (triangleFactors 1 j) ∧
        ¬labels (triangleFactors 1 j)⊆labels (triangleFactors 0 i)) ∨
      (¬labels (triangleFactors 0 i)⊆labels (triangleFactors 2 k) ∧
        ¬labels (triangleFactors 2 k)⊆labels (triangleFactors 0 i)) ∨
      (¬labels (triangleFactors 1 j)⊆labels (triangleFactors 2 k) ∧
        ¬labels (triangleFactors 2 k)⊆labels (triangleFactors 1 j)) := by decide
  rcases combinations i j k with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact pp.ne_one (Nat.eq_one_of_dvd_coprimes (cop _ _ h1 h2) pi pj)
  · exact pp.ne_one (Nat.eq_one_of_dvd_coprimes (cop _ _ h1 h2) pi pk)
  · exact pp.ne_one (Nat.eq_one_of_dvd_coprimes (cop _ _ h1 h2) pj pk)

end SideParameters

/-- The common factor in the simultaneous decomposition is exactly the
gcd of the three raw oriented-area minors. -/
theorem common_factor_eq_rawAreaGcd (p q r : GaussianInt) (e : Finset (Fin 5) → ℕ)
    (reconstruct : ∀ j,cyclicAreaData p q r j=
      ∏ s∈Finset.univ.filter (fun s : Finset (Fin 5) => j∈s),e s)
    (coprime : ∀ s t,¬s⊆t→¬t⊆s→Nat.Coprime (e s) (e t))
    (support : ∀ s,s∉quadrilateralFactorSets→e s=1) :
    e Finset.univ=rawAreaGcd p q r := by
  have cop : SideParameters.Coprime (SideParameters.ofFactors e) := fun i j => coprime _ _
  have normalized := SideParameters.normalized_area_gcd (SideParameters.ofFactors e) cop
  have h1 := SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 1
  have h2 := SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 2
  have h3 := SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 3
  symm
  change Nat.gcd (cyclicAreaData p q r 3)
    (Nat.gcd (cyclicAreaData p q r 2) (cyclicAreaData p q r 1))=_
  rw [h1,h2,h3,Nat.gcd_mul_right,Nat.gcd_mul_right,normalized,one_mul]

/-- Dividing actual areas by their gcd gives precisely the eleven-factor
normalized areas used in the parameter sums. -/
theorem normalized_area_of_factors (p q r : GaussianInt) (e : Finset (Fin 5) → ℕ)
    (ep : ∀ s,0<e s)
    (reconstruct : ∀ j,cyclicAreaData p q r j=
      ∏ s∈Finset.univ.filter (fun s : Finset (Fin 5) => j∈s),e s)
    (coprime : ∀ s t,¬s⊆t→¬t⊆s→Nat.Coprime (e s) (e t))
    (support : ∀ s,s∉quadrilateralFactorSets→e s=1) (i : Fin 5) :
    cyclicAreaData p q r i/rawAreaGcd p q r=SideParameters.area (SideParameters.ofFactors e) i := by
  rw [← common_factor_eq_rawAreaGcd p q r e reconstruct coprime support,
    SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support i]
  exact Nat.mul_div_cancel _ (ep _)

end
end NoFourCircle.Arithmetic
