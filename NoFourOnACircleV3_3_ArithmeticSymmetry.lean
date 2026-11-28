import NoFourOnACircleV3_3_ArithmeticSideNormalization
import NoFourOnACircleV3_2_DiameterCounting

/-! # Equal opposite triangle areas give the actual excluded trapezoid -/
namespace NoFourCircle.Arithmetic
open ThirdLayer
noncomputable section

def gaussianSite (z : GaussianInt) : ℤ×ℤ := (z.re,z.im)

def translatedGaussianSites (o p q r : GaussianInt) : Finset (ℤ×ℤ) :=
  {gaussianSite o,gaussianSite (o+p),gaussianSite (o+q),gaussianSite (o+r)}

theorem cyclic_equal_area_midpoint (p q r : GaussianInt) (cyclic : GaussianCyclic p q r)
    (pq : gaussianArea p q≠0) (same : gaussianArea p r=gaussianArea q r) :
    r.re*(p.re+q.re-r.re)+r.im*(p.im+q.im-r.im)=0 := by
  have linear := cyclic_area_linear p q r
  have norm := cyclic_area_norm p q r cyclic
  rw [same] at linear norm
  have lx:=congrArg Zsqrtd.re linear
  have ly:=congrArg Zsqrtd.im linear
  simp only [Zsqrtd.re_sub,Zsqrtd.re_add,Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
    Zsqrtd.re_zero,Zsqrtd.im_zero,mul_zero,zero_mul,
    Zsqrtd.im_sub,Zsqrtd.im_add,Zsqrtd.im_mul] at lx ly
  have prod : gaussianArea p q*(r.re*(p.re+q.re-r.re)+r.im*(p.im+q.im-r.im))=0 := by
    dsimp [Zsqrtd.norm] at norm
    linear_combination (p.re+q.re)*lx+(p.im+q.im)*ly-norm
  exact (mul_eq_zero.mp prod).resolve_left pq

/-- Equal adjacent area minors in a genuine cyclic quadrilateral give
parallel chords with distinct midpoints and a common perpendicular
bisector, exactly as required by the project's isosceles predicate. -/
theorem isosceles_of_equal_area_first (o p q r : GaussianInt)
    (cyclic : GaussianCyclic p q r) (pq : gaussianArea p q≠0) (rn : r≠0)
    (same : gaussianArea p r=gaussianArea q r) :
    SquareDeletion.isosceles (translatedGaussianSites o p q r) := by
  let f : LightTrapezoid.Shape :=
    ⟨gaussianSite (o+r),gaussianSite (o+p),gaussianSite (o+q)⟩
  have nz : r.re≠0 ∨ r.im≠0 := by
    by_contra h
    push_neg at h
    exact rn (Zsqrtd.ext h.1 h.2)
  have midpoint := cyclic_equal_area_midpoint p q r cyclic pq same
  have center : p.re+q.re-r.re≠0 ∨ p.im+q.im-r.im≠0 := by
    by_contra h
    push_neg at h
    apply pq
    have rx : r.re=p.re+q.re := by linarith only [h.1]
    have ry : r.im=p.im+q.im := by linarith only [h.2]
    dsimp [gaussianArea] at same ⊢
    rw [rx,ry] at same
    linarith only [same]
  refine ⟨gaussianSite o,f,?_,?_,?_,?_,?_⟩
  · ext z
    simp only [SquareDeletion.shapeKey,translatedGaussianSites,Finset.mem_insert,Finset.mem_singleton,f]
    tauto
  · simpa [f,gaussianSite] using nz
  · dsimp [f,gaussianSite]
    dsimp [gaussianArea] at same
    linear_combination same
  · dsimp [f,gaussianSite,LightTrapezoid.centerX,LightTrapezoid.centerY]
    linear_combination midpoint
  · dsimp [f,gaussianSite,LightTrapezoid.centerX,LightTrapezoid.centerY]
    rcases center with hx | hy
    · left;intro eq;apply hx;linear_combination eq
    · right;intro eq;apply hy;linear_combination eq

theorem isosceles_of_equal_area_second (o p q r : GaussianInt)
    (cyclic : GaussianCyclic p q r) (qr : gaussianArea q r≠0) (pn : p≠0)
    (same : gaussianArea p r=gaussianArea p q) :
    SquareDeletion.isosceles (translatedGaussianSites o p q r) := by
  have anti (a b : GaussianInt) : gaussianArea a b= -gaussianArea b a := by
    dsimp [gaussianArea];ring
  have cyc : GaussianCyclic r q p := cyclic.swap_right.rotate
  have rq : gaussianArea r q≠0 := by rw [anti];exact neg_ne_zero.mpr qr
  have eq : gaussianArea r p=gaussianArea q p := by rw [anti r p,anti q p,same]
  have h:=isosceles_of_equal_area_first o r q p cyc rq pn eq
  have sets : translatedGaussianSites o r q p=translatedGaussianSites o p q r := by
    ext z
    simp only [translatedGaussianSites,Finset.mem_insert,Finset.mem_singleton]
    tauto
  simpa only [sets] using h

/-- An actual asymmetric four-set supplies both non-equality hypotheses
in the HK parameter sums. -/
theorem asymmetric_area_conditions (o p q r : GaussianInt)
    (cyclic : GaussianCyclic p q r) (pq : 0<gaussianArea p q) (qr : 0<gaussianArea q r)
    (asymmetric : ¬SquareDeletion.isosceles (translatedGaussianSites o p q r))
    (e : Finset (Fin 5) → ℕ)
    (reconstruct : ∀ j,cyclicAreaData p q r j=
      ∏ s∈Finset.univ.filter (fun s : Finset (Fin 5) => j∈s),e s)
    (support : ∀ s,s∉quadrilateralFactorSets→e s=1) :
    SideParameters.area (SideParameters.ofFactors e) 2≠SideParameters.area (SideParameters.ofFactors e) 1 ∧
    SideParameters.area (SideParameters.ofFactors e) 2≠SideParameters.area (SideParameters.ofFactors e) 3 := by
  have pr:=cyclic_area_transitive p q r cyclic pq qr
  have pn : p≠0 := by intro eq;rw [eq] at pq;simp [gaussianArea] at pq
  have rn : r≠0 := by intro eq;rw [eq] at qr;simp [gaussianArea] at qr
  have h1 := SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 1
  have h2 := SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 2
  have h3 := SideParameters.area_ofFactors (cyclicAreaData p q r) e reconstruct support 3
  constructor
  · intro eq
    have same : (gaussianArea p r).natAbs=(gaussianArea q r).natAbs := h2.trans (by rw [eq,←h1];rfl)
    have cast:=congrArg (Nat.cast : ℕ → ℤ) same
    simp only [Int.natCast_natAbs,abs_of_pos pr,abs_of_pos qr] at cast
    exact asymmetric (isosceles_of_equal_area_first o p q r cyclic pq.ne' rn cast)
  · intro eq
    have same : (gaussianArea p r).natAbs=(gaussianArea p q).natAbs := h2.trans (by rw [eq,←h3];rfl)
    have cast:=congrArg (Nat.cast : ℕ → ℤ) same
    simp only [Int.natCast_natAbs,abs_of_pos pr,abs_of_pos pq] at cast
    exact asymmetric (isosceles_of_equal_area_second o p q r cyclic qr.ne' pn cast)

end
end NoFourCircle.Arithmetic
