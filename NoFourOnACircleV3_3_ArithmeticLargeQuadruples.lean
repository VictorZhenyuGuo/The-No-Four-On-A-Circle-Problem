import NoFourOnACircleV3_3_ArithmeticLargeTriangles

/-! # The large-common-factor part of normalized cyclic quadruple counting -/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

def gaussianPoint (z : GaussianInt) : GridPoint := ⟨z.re,z.im⟩

def GaussianCyclic (p q r : GaussianInt) : Prop :=
  EuclideanSemantics.RealConcyclic origin (gaussianPoint p) (gaussianPoint q) (gaussianPoint r)

theorem gaussianPoint_injective : Function.Injective gaussianPoint := by
  intro p q eq
  exact Zsqrtd.ext (congrArg GridPoint.x eq) (congrArg GridPoint.y eq)

theorem gaussianNorm_real (z : GaussianInt) :
    (z.re:ℝ)^2+(z.im:ℝ)^2=(gaussianNorm z:ℝ) := by
  have eq : (gaussianNorm z:ℤ)=z.re^2+z.im^2 := by
    change (z.norm.natAbs:ℤ)=_
    rw [GaussianInt.abs_natCast_norm]
    simp [Zsqrtd.norm,pow_two]
  exact_mod_cast eq.symm

/-- Uniform circle multiplicity in Gaussian coordinates. -/
theorem gaussian_circle_card_subpower (η : ℝ) (hp : 0<η) :
    ∃ A : ℝ,0<A ∧ ∀ R : ℕ,1≤R → ∀ p q : GaussianInt,
      gaussianArea p q≠0 →
      gaussianNorm p≤R^2 → gaussianNorm q≤R^2 → gaussianNorm (q-p)≤R^2 →
      ∀ T : Finset GaussianInt,(∀ r∈T,GaussianCyclic p q r) →
      (T.card:ℝ)≤A*(R:ℝ)^η := by
  classical
  obtain ⟨A,ap,bound⟩ := circle_card_subpower η hp
  refine ⟨A,ap,fun R rp p q area pn qn dn T cyclic => ?_⟩
  have rpos : (0:ℝ)<R := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one rp)
  have pq : triangleQ (gaussianPoint p) (gaussianPoint q)≠0 := area
  have pr : ((gaussianPoint p).x:ℝ)^2+((gaussianPoint p).y:ℝ)^2≤(R:ℝ)^2 := by
    change (p.re:ℝ)^2+(p.im:ℝ)^2≤_
    rw [gaussianNorm_real]
    exact_mod_cast pn
  have qr : ((gaussianPoint q).x:ℝ)^2+((gaussianPoint q).y:ℝ)^2≤(R:ℝ)^2 := by
    change (q.re:ℝ)^2+(q.im:ℝ)^2≤_
    rw [gaussianNorm_real]
    exact_mod_cast qn
  have diff : (((gaussianPoint p).x:ℝ)-(gaussianPoint q).x)^2+
      (((gaussianPoint p).y:ℝ)-(gaussianPoint q).y)^2≤(R:ℝ)^2 := by
    have eq := gaussianNorm_real (q-p)
    have bd : (gaussianNorm (q-p):ℝ)≤(R:ℝ)^2 := by exact_mod_cast dn
    apply le_trans _ bd
    apply le_of_eq
    rw [← eq]
    simp [gaussianPoint]
    ring
  have h := bound R rpos (gaussianPoint p) (gaussianPoint q) pq pr qr diff (T.image gaussianPoint) (by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
    exact cyclic r hr)
  rwa [Finset.card_image_of_injective T gaussianPoint_injective] at h

abbrev GaussianTriple := GaussianInt×GaussianInt×GaussianInt

def triangleProjection (w : GaussianTriple) : GaussianPair := (w.1,w.2.1)
def thirdProjection (w : GaussianTriple) : GaussianInt := w.2.2

/-- The large-common-factor contribution to cyclic quadruples has a uniform
power-decaying tail, using only bounds on chord lengths. -/
theorem large_common_factor_cyclic_quadruples {ε η : ℝ} (ep : 0<ε) (e1 : ε<1) (hp : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ (R : ℕ),1≤R → ∀ D : ℝ,1≤D → ∀ S : Finset GaussianTriple,
      (∀ w∈S,GaussianCyclic w.1 w.2.1 w.2.2) →
      (∀ w∈S,gaussianArea w.1 w.2.1≠0) →
      (∀ w∈S,gaussianNorm w.1≤R^2 ∧ gaussianNorm w.2.1≤R^2 ∧ gaussianNorm (w.2.1-w.1)≤R^2) →
      (∀ w∈S,D≤(gaussianTriangleCommon w.1 w.2.1:ℝ)) →
      (S.card:ℝ)≤C*(R:ℝ)^(4+η)*D^(-1+ε) := by
  classical
  obtain ⟨A,ap,circle⟩ := gaussian_circle_card_subpower η hp
  obtain ⟨B,bp,triangles⟩ := large_common_factor_triangles ep e1
  refine ⟨A*B,mul_pos ap bp,fun R rp D dp S cyclic area bounds large => ?_⟩
  let P := S.image triangleProjection
  have properties (t : GaussianPair) (ht : t∈P) :
      gaussianArea t.1 t.2≠0 ∧
      (gaussianNorm t.1≤R^2 ∧ gaussianNorm t.2≤R^2 ∧ gaussianNorm (t.2-t.1)≤R^2) ∧
      D≤(gaussianTriangleCommon t.1 t.2:ℝ) := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨area w hw,bounds w hw,large w hw⟩
  have projectionBound := triangles R D dp P (fun t ht => (properties t ht).1)
    (fun t ht => ⟨(properties t ht).2.1.1,(properties t ht).2.1.2.2⟩)
    (fun t ht => (properties t ht).2.2)
  have fiberBound (t : GaussianPair) (ht : t∈P) :
      ((S.filter (fun w => triangleProjection w=t)).card:ℝ)≤A*(R:ℝ)^η := by
    let F := S.filter (fun w => triangleProjection w=t)
    have inj : Set.InjOn thirdProjection F := by
      intro w hw z hz eq
      have key := (Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hz).2.symm
      have pe := congrArg Prod.fst key
      have qe := congrArg Prod.snd key
      exact Prod.ext pe (Prod.ext qe eq)
    have h := circle R rp t.1 t.2 (properties t ht).1 (properties t ht).2.1.1
      (properties t ht).2.1.2.1 (properties t ht).2.1.2.2 (F.image thirdProjection) (by
        intro r hr
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hs,key⟩ := Finset.mem_filter.mp hw
        have hh := cyclic w hs
        change GaussianCyclic (triangleProjection w).1 (triangleProjection w).2 (thirdProjection w) at hh
        rwa [key] at hh)
    rwa [Finset.card_image_of_injOn inj] at h
  have partition : (S.card:ℝ)=∑ t∈P,((S.filter (fun w => triangleProjection w=t)).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (s:=S) (t:=P) (f:=triangleProjection)
      (fun w hw => Finset.mem_image_of_mem _ hw)
  have rpos : (0:ℝ)<R := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one rp)
  have powers : (R:ℝ)^4*(R:ℝ)^η=(R:ℝ)^(4+η) := by
    rw [Real.rpow_add rpos]
    norm_num
  calc
    (S.card:ℝ)=∑ t∈P,((S.filter (fun w => triangleProjection w=t)).card:ℝ) := partition
    _ ≤ ∑ _t∈P,A*(R:ℝ)^η := Finset.sum_le_sum fiberBound
    _ = (P.card:ℝ)*(A*(R:ℝ)^η) := by simp
    _ ≤ (B*(R:ℝ)^4*D^(-1+ε))*(A*(R:ℝ)^η) :=
      mul_le_mul_of_nonneg_right projectionBound (by positivity)
    _ = (A*B)*((R:ℝ)^4*(R:ℝ)^η)*D^(-1+ε) := by ring
    _ = _ := by rw [powers]

end
end NoFourCircle.Arithmetic
