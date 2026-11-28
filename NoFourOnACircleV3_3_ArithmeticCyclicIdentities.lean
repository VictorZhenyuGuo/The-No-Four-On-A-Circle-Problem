import NoFourOnACircleV3_3_ArithmeticLargeQuadruples

/-! # Oriented area identities for normalized cyclic quadrilaterals -/
namespace NoFourCircle.Arithmetic
noncomputable section

/-- The linear dependence between the three vectors and their area minors. -/
theorem cyclic_area_linear (p q r : GaussianInt) :
    (gaussianArea q r:GaussianInt)*p-(gaussianArea p r:GaussianInt)*q+
      (gaussianArea p q:GaussianInt)*r=0 := by
  apply Zsqrtd.ext
  all_goals simp [gaussianArea]
  all_goals ring

/-- Concyclicity gives the matching relation between squared norms. -/
theorem cyclic_area_norm (p q r : GaussianInt) (cyclic : GaussianCyclic p q r) :
    gaussianArea q r*p.norm-gaussianArea p r*q.norm+gaussianArea p q*r.norm=0 := by
  have h := circle_integral_equation (gaussianPoint p) (gaussianPoint q) (gaussianPoint r) cyclic
  dsimp [gaussianPoint,triangleQ,triangleA,triangleB] at h
  dsimp [gaussianArea,Zsqrtd.norm]
  linear_combination h

def fourthTriangleArea (p q r : GaussianInt) : ℤ := gaussianArea (q-p) (r-p)

theorem fourthTriangleArea_eq (p q r : GaussianInt) :
    fourthTriangleArea p q r=gaussianArea q r-gaussianArea p r+gaussianArea p q := by
  simp [fourthTriangleArea,gaussianArea]
  ring

/-- The norm relation underlying the Gaussian factorization of a cyclic
quadrilateral (HK's equation (4.21)). -/
theorem cyclic_area_norm_factor (p q r : GaussianInt) (cyclic : GaussianCyclic p q r) :
    gaussianArea p q*gaussianArea q r*(p-r).norm=
      fourthTriangleArea p q r*gaussianArea p r*q.norm := by
  have h := cyclic_area_norm p q r cyclic
  rw [fourthTriangleArea_eq]
  dsimp [gaussianArea,Zsqrtd.norm] at h ⊢
  linear_combination (p.re*q.im-q.re*p.im+q.re*r.im-r.re*q.im)*h

/-- With the three rays in increasing angular order, the fourth triangle
also has positive oriented area. -/
theorem fourthTriangleArea_pos (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r) (pr : 0<gaussianArea p r) :
    0<fourthTriangleArea p q r := by
  have diff : p-r≠0 := by
    intro eq
    have same := sub_eq_zero.mp eq
    rw [same] at pr
    simp [gaussianArea] at pr
  have qn : q≠0 := by intro eq;rw [eq] at pq;simp [gaussianArea] at pq
  have dp : 0<(p-r).norm := GaussianInt.norm_pos.mpr diff
  have qp : 0<q.norm := GaussianInt.norm_pos.mpr qn
  have pos := mul_pos (mul_pos pq qr) dp
  rw [cyclic_area_norm_factor p q r cyclic] at pos
  rw [mul_assoc] at pos
  exact pos_of_mul_pos_left pos (mul_nonneg pr.le qp.le)

/-- A cyclic triple cannot form an orientation cycle. This gives the
transitivity needed to choose an ordering of the three nonzero vertices. -/
theorem cyclic_area_transitive (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r) : 0<gaussianArea p r := by
  have pn : p≠0 := by intro eq;rw [eq] at pq;simp [gaussianArea] at pq
  have qn : q≠0 := by intro eq;rw [eq] at pq;simp [gaussianArea] at pq
  have rn : r≠0 := by intro eq;rw [eq] at qr;simp [gaussianArea] at qr
  have pp := GaussianInt.norm_pos.mpr pn
  have qp := GaussianInt.norm_pos.mpr qn
  have rp := GaussianInt.norm_pos.mpr rn
  have h := cyclic_area_norm p q r cyclic
  have positive : 0<gaussianArea q r*p.norm+gaussianArea p q*r.norm :=
    add_pos (mul_pos qr pp) (mul_pos pq rp)
  have prod : 0<gaussianArea p r*q.norm := by linarith only [h,positive]
  exact pos_of_mul_pos_left prod qp.le

end
end NoFourCircle.Arithmetic
