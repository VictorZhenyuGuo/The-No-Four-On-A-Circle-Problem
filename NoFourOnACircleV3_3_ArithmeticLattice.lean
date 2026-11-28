import NoFourOnACircleV3_3_ArithmeticGaussian
import Mathlib.Data.Nat.Sqrt

/-! # Primitive Gaussian pairs: the rank-one counting case -/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

def gaussianUnits : Finset GaussianInt :=
  (gaussianBox 1).filter fun z => gaussianNorm z=1

theorem gaussianUnits_card : gaussianUnits.card=4 := by decide

theorem mem_gaussianUnits (z : GaussianInt) : z∈gaussianUnits ↔ IsUnit z := by
  classical
  simp only [gaussianUnits,Finset.mem_filter]
  constructor
  · exact fun h => Zsqrtd.norm_eq_one_iff.mp h.2
  · intro h
    have hn : gaussianNorm z=1 := Zsqrtd.norm_eq_one_iff.mpr h
    exact ⟨mem_gaussianBox_of_norm_le z 1 hn.le,hn⟩

/-- A parallel integral vector is an integral multiple of a primitive vector. -/
theorem primitive_parallel_multiple {R : Type*} [CommRing R] (a b x y : R)
    (primitive : IsCoprime a b) (parallel : a*y=b*x) :
    ∃ c : R,x=c*a ∧ y=c*b := by
  obtain ⟨u,v,bez⟩ := primitive
  refine ⟨u*x+v*y,?_,?_⟩
  · linear_combination -x*bez-v*parallel
  · linear_combination -y*bez+u*parallel

/-- If the multiple is primitive too, the scalar is a unit. -/
theorem primitive_parallel_unit (a b x y : GaussianInt)
    (ab : IsCoprime a b) (xy : IsCoprime x y) (parallel : a*y=b*x) :
    ∃ c : GaussianInt,IsUnit c ∧ x=c*a ∧ y=c*b := by
  obtain ⟨c,cx,cy⟩ := primitive_parallel_multiple a b x y ab parallel
  exact ⟨c,xy.isUnit_of_dvd' ⟨a,cx⟩ ⟨b,cy⟩,cx,cy⟩

/-- The exceptional rank-one case in primitive Gaussian lattice counting
contains at most the four unit multiples of a single vector. -/
theorem primitive_parallel_card_le_four (S : Finset (GaussianInt×GaussianInt))
    (primitive : ∀ z∈S,IsCoprime z.1 z.2)
    (parallel : ∀ z∈S,∀ w∈S,z.1*w.2=z.2*w.1) : S.card≤4 := by
  classical
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha⟩ := ne
    have sub : S⊆gaussianUnits.image (fun c => (c*a.1,c*a.2)) := by
      intro w hw
      obtain ⟨c,cu,cx,cy⟩ := primitive_parallel_unit a.1 a.2 w.1 w.2
        (primitive a ha) (primitive w hw) (parallel a ha w hw)
      exact Finset.mem_image.mpr ⟨c,(mem_gaussianUnits c).mpr cu,Prod.ext cx.symm cy.symm⟩
    calc
      S.card≤(gaussianUnits.image (fun c => (c*a.1,c*a.2))).card := Finset.card_le_card sub
      _ ≤ gaussianUnits.card := Finset.card_image_le
      _ = 4 := gaussianUnits_card
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/-- Integer points with Gaussian norm at most `N`. -/
def gaussianDisc (N : ℕ) : Finset GaussianInt :=
  (gaussianBox N).filter fun z => gaussianNorm z≤N

theorem mem_gaussianDisc (z : GaussianInt) (N : ℕ) :
    z∈gaussianDisc N ↔ gaussianNorm z≤N := by
  classical
  simp only [gaussianDisc,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨mem_gaussianBox_of_norm_le z N h,h⟩⟩

theorem gaussianBox_card (N : ℕ) : (gaussianBox N).card=(2*N+1)^2 := by
  classical
  have fi : Function.Injective (fun z : ℤ×ℤ => (⟨z.1,z.2⟩ : GaussianInt)) := by
    intro z w eq
    exact Prod.ext (congrArg Zsqrtd.re eq) (congrArg Zsqrtd.im eq)
  rw [gaussianBox,Finset.card_image_of_injective _ fi,Finset.card_product,Int.card_Icc]
  have eq : ((N:ℤ)+1-(-(N:ℤ))).toNat=2*N+1 := by omega
  rw [eq]
  ring

/-- An elementary area-order bound for Gaussian integers in a disc. -/
theorem gaussianDisc_card_le (N : ℕ) (hN : 1≤N) : (gaussianDisc N).card≤9*N := by
  classical
  have sub : gaussianDisc N⊆gaussianBox N.sqrt := by
    intro z hz
    have norm := (mem_gaussianDisc z N).mp hz
    have sq : z.re.natAbs*z.re.natAbs+z.im.natAbs*z.im.natAbs≤N := by
      simpa only [gaussianNorm,MonoidHom.coe_mk,OneHom.coe_mk,GaussianInt.natAbs_norm_eq] using norm
    have xr : z.re.natAbs≤N.sqrt := Nat.le_sqrt.mpr (by omega)
    have yi : z.im.natAbs≤N.sqrt := Nat.le_sqrt.mpr (by omega)
    apply Finset.mem_image.mpr
    refine ⟨(z.re,z.im),?_,rfl⟩
    rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    have xx : |z.re|≤(N.sqrt:ℤ) := by
      have h : (z.re.natAbs:ℤ)≤N.sqrt := by exact_mod_cast xr
      simpa only [Int.natCast_natAbs] using h
    have yy : |z.im|≤(N.sqrt:ℤ) := by
      have h : (z.im.natAbs:ℤ)≤N.sqrt := by exact_mod_cast yi
      simpa only [Int.natCast_natAbs] using h
    exact ⟨abs_le.mp xx,abs_le.mp yy⟩
  calc
    (gaussianDisc N).card≤(gaussianBox N.sqrt).card := Finset.card_le_card sub
    _ = (2*N.sqrt+1)^2 := gaussianBox_card _
    _ ≤ 9*N := by nlinarith [Nat.sqrt_le N,Nat.sqrt_le_self N]

/-- Euclidean remainders occupy only linearly many residue representatives
in the norm of the modulus. -/
theorem gaussian_remainder_image_card_le (m : GaussianInt) (hm : m≠0)
    (S : Finset GaussianInt) :
    (S.image (fun z => z%m)).card≤9*gaussianNorm m := by
  classical
  have sub : S.image (fun z => z%m)⊆gaussianDisc (gaussianNorm m) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    exact (mem_gaussianDisc _ _).mpr (GaussianInt.natAbs_norm_mod_lt w hm).le
  have mp : 1≤gaussianNorm m := Nat.one_le_iff_ne_zero.mpr ((gaussianNorm_eq_zero m).not.mpr hm)
  exact (Finset.card_le_card sub).trans (gaussianDisc_card_le _ mp)

end
end NoFourCircle.Arithmetic
