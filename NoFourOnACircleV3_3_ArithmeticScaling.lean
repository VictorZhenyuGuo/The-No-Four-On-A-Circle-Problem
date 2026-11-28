import NoFourOnACircleV3_3_ArithmeticLargeArea
import NoFourOnACircleV3_3_ArithmeticScaleBounds

/-! # Similarity and primitive normalization for actual cyclic triples -/
namespace NoFourCircle.Arithmetic
noncomputable section
open EuclideanSemantics

theorem gaussianCyclic_iff_linear_norm (p q r : GaussianInt) :
    GaussianCyclic p q r ↔ ∃ A B : ℝ,∀ z∈[p,q,r],
      (z.re:ℝ)^2+(z.im:ℝ)^2=A*z.re+B*z.im := by
  constructor
  · rintro ⟨a,b,rad,points⟩
    have base:=points origin (by simp)
    dsimp [OnRealCircle,origin] at base
    refine ⟨2*a,2*b,?_⟩
    intro z hz
    have h:=points (gaussianPoint z) (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
      rcases hz with rfl|rfl|rfl <;> simp)
    dsimp [OnRealCircle,gaussianPoint] at h
    linear_combination h-base
  · rintro ⟨A,B,h⟩
    refine ⟨A/2,B/2,(A/2)^2+(B/2)^2,?_⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    have step (w : GaussianInt) (hw : w∈[p,q,r]) :
        OnRealCircle (A/2) (B/2) ((A/2)^2+(B/2)^2) (gaussianPoint w) := by
      have eq:=h w hw
      dsimp [OnRealCircle,gaussianPoint]
      linear_combination eq
    rcases hz with rfl|rfl|rfl|rfl
    · simp [OnRealCircle,origin]
    · exact step p (by simp)
    · exact step q (by simp)
    · exact step r (by simp)

theorem GaussianCyclic.of_mul (δ p q r : GaussianInt) (dn : δ≠0)
    (cyclic : GaussianCyclic (δ*p) (δ*q) (δ*r)) : GaussianCyclic p q r := by
  obtain ⟨A,B,h⟩ := (gaussianCyclic_iff_linear_norm _ _ _).mp cyclic
  have normp : 0<δ.norm := GaussianInt.norm_pos.mpr dn
  have np : (δ.re:ℝ)^2+(δ.im:ℝ)^2≠0 := by
    have hp : (0:ℝ)<(δ.re:ℝ)^2+(δ.im:ℝ)^2 := by
      have : (0:ℤ)<δ.re^2+δ.im^2 := by
        simpa only [Zsqrtd.norm,Int.reduceNeg,neg_mul,sub_neg_eq_add,pow_two,one_mul] using normp
      exact_mod_cast this
    exact hp.ne'
  apply (gaussianCyclic_iff_linear_norm p q r).mpr
  refine ⟨(A*δ.re+B*δ.im)/((δ.re:ℝ)^2+(δ.im:ℝ)^2),
    (B*δ.re-A*δ.im)/((δ.re:ℝ)^2+(δ.im:ℝ)^2),?_⟩
  intro z hz
  have eq:=h (δ*z) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    rcases hz with rfl|rfl|rfl <;> simp)
  dsimp at eq
  push_cast at eq
  field_simp
  linear_combination eq

def scaleTriple (δ : GaussianInt) (t : GaussianTriple) : GaussianTriple :=
  (δ*t.1,δ*t.2.1,δ*t.2.2)

theorem scaleTriple_injective (δ : GaussianInt) (dn : δ≠0) :
    Function.Injective (scaleTriple δ) := by
  intro t u eq
  have p:=congrArg (fun t : GaussianTriple => t.1) eq
  have q:=congrArg (fun t : GaussianTriple => t.2.1) eq
  have r:=congrArg (fun t : GaussianTriple => t.2.2) eq
  exact Prod.ext (mul_left_cancel₀ dn p)
    (Prod.ext (mul_left_cancel₀ dn q) (mul_left_cancel₀ dn r))

structure OrderedAsymmetric (t : GaussianTriple) : Prop where
  cyclic : GaussianCyclic t.1 t.2.1 t.2.2
  pq : 0<gaussianArea t.1 t.2.1
  qr : 0<gaussianArea t.2.1 t.2.2
  nonsym1 : gaussianArea t.1 t.2.2≠gaussianArea t.2.1 t.2.2
  nonsym2 : gaussianArea t.1 t.2.2≠gaussianArea t.1 t.2.1

theorem OrderedAsymmetric.of_scale (δ : GaussianInt) (dn : δ≠0) (t : GaussianTriple)
    (geometry : OrderedAsymmetric (scaleTriple δ t)) : OrderedAsymmetric t := by
  have np : 0<δ.norm := GaussianInt.norm_pos.mpr dn
  have pq : 0<δ.norm*gaussianArea t.1 t.2.1 := by
    simpa only [scaleTriple,gaussianArea_mul_left] using geometry.pq
  have qr : 0<δ.norm*gaussianArea t.2.1 t.2.2 := by
    simpa only [scaleTriple,gaussianArea_mul_left] using geometry.qr
  refine ⟨GaussianCyclic.of_mul δ _ _ _ dn geometry.cyclic,
    (mul_pos_iff_of_pos_left np).mp pq,(mul_pos_iff_of_pos_left np).mp qr,?_,?_⟩
  · intro eq
    apply geometry.nonsym1
    change gaussianArea (δ*t.1) (δ*t.2.2)=gaussianArea (δ*t.2.1) (δ*t.2.2)
    rw [gaussianArea_mul_left,gaussianArea_mul_left,eq]
  · intro eq
    apply geometry.nonsym2
    change gaussianArea (δ*t.1) (δ*t.2.2)=gaussianArea (δ*t.1) (δ*t.2.1)
    rw [gaussianArea_mul_left,gaussianArea_mul_left,eq]

theorem GaussianChordBounds.of_scale (R : ℕ) (δ : GaussianInt) (dn : δ≠0)
    (t : GaussianTriple) (bounds : GaussianChordBounds R (scaleTriple δ t)) :
    GaussianChordBounds (quotientRadius R (gaussianNorm δ)) t := by
  have np : 0<gaussianNorm δ := Nat.pos_of_ne_zero ((gaussianNorm_eq_zero δ).not.mpr dn)
  have bound (z : GaussianInt) (h : gaussianNorm (δ*z)≤R^2) :
      gaussianNorm z≤(quotientRadius R (gaussianNorm δ))^2 :=
    quotientRadius_covers _ _ _ np (by simpa only [map_mul] using h)
  refine ⟨bound _ bounds.p,bound _ bounds.q,bound _ bounds.r,?_,?_,?_⟩
  · apply bound
    simpa only [scaleTriple,mul_sub] using bounds.pq
  · apply bound
    simpa only [scaleTriple,mul_sub] using bounds.qr
  · apply bound
    simpa only [scaleTriple,mul_sub] using bounds.pr

structure PrimitiveScaleData (t : GaussianTriple) where
  factor : GaussianInt
  triple : GaussianTriple
  nonzero : factor≠0
  reconstruct : scaleTriple factor triple=t
  primitive : PrimitiveGaussianTriple triple.1 triple.2.1 triple.2.2

theorem nonempty_primitiveScaleData (t : GaussianTriple) (pn : t.1≠0) :
    Nonempty (PrimitiveScaleData t) := by
  obtain ⟨δ,a,b,c,dn,pe,qe,re,primitive⟩ := exists_primitive_gaussian_triple t.1 t.2.1 t.2.2 pn
  exact ⟨⟨δ,(a,b,c),dn,Prod.ext pe.symm (Prod.ext qe.symm re.symm),primitive⟩⟩

def primitiveScaleData (t : GaussianTriple) (pn : t.1≠0) : PrimitiveScaleData t :=
  Classical.choice (nonempty_primitiveScaleData t pn)

namespace PrimitiveScaleData

theorem geometry {t : GaussianTriple} (d : PrimitiveScaleData t)
    (g : OrderedAsymmetric t) : OrderedPrimitiveAsymmetric d.triple := by
  have h:=OrderedAsymmetric.of_scale d.factor d.nonzero d.triple (d.reconstruct.symm ▸ g)
  exact ⟨h.cyclic,h.pq,h.qr,d.primitive,h.nonsym1,h.nonsym2⟩

theorem bounds {t : GaussianTriple} (d : PrimitiveScaleData t) (R : ℕ)
    (b : GaussianChordBounds R t) :
    GaussianChordBounds (quotientRadius R (gaussianNorm d.factor)) d.triple :=
  GaussianChordBounds.of_scale R d.factor d.nonzero d.triple (d.reconstruct.symm ▸ b)

theorem factor_bound {t : GaussianTriple} (d : PrimitiveScaleData t)
    (g : OrderedAsymmetric t) (R : ℕ) (b : GaussianChordBounds R t) :
    gaussianNorm d.factor≤R^2 := by
  have pn : d.triple.1≠0 := by
    intro eq
    have h:=(d.geometry g).pq
    rw [eq] at h
    simp [gaussianArea] at h
  have np : 1≤gaussianNorm d.triple.1 :=
    Nat.pos_of_ne_zero ((gaussianNorm_eq_zero _).not.mpr pn)
  have h:=b.p
  rw [←d.reconstruct] at h
  change gaussianNorm (d.factor*d.triple.1)≤R^2 at h
  rw [map_mul] at h
  nlinarith only [h,Nat.mul_le_mul_left (gaussianNorm d.factor) np]

theorem radius_ge_two {t : GaussianTriple} (d : PrimitiveScaleData t)
    (g : OrderedAsymmetric t) (R : ℕ) (b : GaussianChordBounds R t) :
    2≤quotientRadius R (gaussianNorm d.factor) := by
  have np : 0<gaussianNorm d.factor :=
    Nat.pos_of_ne_zero ((gaussianNorm_eq_zero _).not.mpr d.nonzero)
  have q1 : 1≤R^2/gaussianNorm d.factor :=
    (Nat.le_div_iff_mul_le np).mpr (by simpa using d.factor_bound g R b)
  have s1 : 1≤Nat.sqrt (R^2/gaussianNorm d.factor) :=
    (Nat.le_sqrt').mpr (by simpa using q1)
  dsimp only [quotientRadius]
  omega

end PrimitiveScaleData

end
end NoFourCircle.Arithmetic
