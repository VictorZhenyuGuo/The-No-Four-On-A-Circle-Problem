import NoFourOnACircleV3_3_ArithmeticTriangleFibers
import NoFourOnACircleV3_3_ArithmeticRankin
import Mathlib.Data.Fin.VecNotation

/-! # Reducing Gaussian normalization parameters to five positive integers -/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

def gaussianPrimitivePart (z : GaussianInt) : GaussianInt :=
  ⟨z.re/(gaussianContent z:ℤ),z.im/(gaussianContent z:ℤ)⟩

theorem gaussian_content_part (z : GaussianInt) :
    z=(gaussianContent z:GaussianInt)*gaussianPrimitivePart z := by
  apply Zsqrtd.ext
  · simpa [gaussianPrimitivePart] using (Int.mul_ediv_cancel' (Int.gcd_dvd_left z.re z.im)).symm
  · simpa [gaussianPrimitivePart] using (Int.mul_ediv_cancel' (Int.gcd_dvd_right z.re z.im)).symm

theorem gaussianNorm_content_part (z : GaussianInt) :
    gaussianNorm z=(gaussianContent z)^2*gaussianNorm (gaussianPrimitivePart z) := by
  have eq := congrArg gaussianNorm (gaussian_content_part z)
  simpa [gaussianNorm,Zsqrtd.norm_mul,Zsqrtd.norm_natCast,Int.natAbs_mul,pow_two] using eq

theorem gaussianPrimitivePart_ne (z : GaussianInt) (hz : z≠0) : gaussianPrimitivePart z≠0 := by
  intro eq
  have h := gaussian_content_part z
  rw [eq,mul_zero] at h
  exact hz h

def TriangleKey.coordinates (k : TriangleKey) : Fin 5 → ℕ :=
  ![k.c₁,k.c₂,k.c₃,gaussianContent k.δ,gaussianNorm (gaussianPrimitivePart k.δ)]

theorem TriangleKey.coordinates_weight (k : TriangleKey) :
    k.weight=(k.coordinates 0*k.coordinates 1*k.coordinates 2)^2*
      (k.coordinates 3)^4*(k.coordinates 4)^2 := by
  dsimp [TriangleKey.weight,TriangleKey.coordinates]
  rw [gaussianNorm_content_part]
  ring

theorem TriangleKey.coordinates_size (k : TriangleKey) :
    8*k.c₁*k.c₂*k.c₃*gaussianContent k.δ*gaussianNorm k.δ=
      8*(k.coordinates 0*k.coordinates 1*k.coordinates 2)*(k.coordinates 3)^3*k.coordinates 4 := by
  dsimp [TriangleKey.coordinates]
  rw [gaussianNorm_content_part]
  ring

theorem TriangleData.coordinates_pos {p q : GaussianInt} (d : TriangleData p q) :
    ∀ i : Fin 5,0<d.key.coordinates i := by
  have e := gaussianContent_pos d.δ d.δ_ne
  have n := Nat.pos_of_ne_zero ((gaussianNorm_eq_zero _).not.mpr (gaussianPrimitivePart_ne d.δ d.δ_ne))
  intro i
  fin_cases i <;> simp [TriangleKey.coordinates,TriangleData.key]
  · exact d.c₁_pos
  · exact d.c₂_pos
  · exact d.c₃_pos
  · exact e
  · exact n

/-- The Gaussian parameter over a fixed five-integer coordinate tuple has
at most the sum-of-two-squares multiplicity of its primitive norm. -/
theorem triangle_coordinates_fiber_card (K : Finset TriangleKey) (v : Fin 5 → ℕ) :
    (K.filter (fun k => k.coordinates=v)).card≤(sumTwoSquares (v 4)).card := by
  classical
  let encode : TriangleKey → ℤ×ℤ :=
    fun k => ((gaussianPrimitivePart k.δ).re,(gaussianPrimitivePart k.δ).im)
  apply Finset.card_le_card_of_injOn encode
  · intro k hk
    have key := (Finset.mem_filter.mp hk).2
    have n := congrFun key 4
    change gaussianNorm (gaussianPrimitivePart k.δ)=v 4 at n
    apply (mem_sumTwoSquares _ _).mpr
    dsimp [encode]
    rw [← n]
    change (gaussianPrimitivePart k.δ).re^2+(gaussianPrimitivePart k.δ).im^2=
      ((gaussianPrimitivePart k.δ).norm.natAbs:ℤ)
    rw [GaussianInt.abs_natCast_norm]
    simp [Zsqrtd.norm,pow_two]
  · intro k hk l hl eq
    have key := (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
    have c₁ := congrFun key 0
    have c₂ := congrFun key 1
    have c₃ := congrFun key 2
    have e := congrFun key 3
    change k.c₁=l.c₁ at c₁
    change k.c₂=l.c₂ at c₂
    change k.c₃=l.c₃ at c₃
    change gaussianContent k.δ=gaussianContent l.δ at e
    have parts : gaussianPrimitivePart k.δ=gaussianPrimitivePart l.δ :=
      Zsqrtd.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    have δeq : k.δ=l.δ := by
      calc
        k.δ=(gaussianContent k.δ:GaussianInt)*gaussianPrimitivePart k.δ := gaussian_content_part _
        _ = (gaussianContent l.δ:GaussianInt)*gaussianPrimitivePart l.δ := by rw [e,parts]
        _ = l.δ := (gaussian_content_part _).symm
    cases k;cases l;cases δeq;cases c₁;cases c₂;cases c₃;rfl

end
end NoFourCircle.Arithmetic
