import NoFourOnACircleV3_3_ArithmeticGaussian
import NoFourOnACircleV3_2_DiameterCounting

/-! # The diameter circle-multiplicity estimate in the project geometry -/
namespace NoFourCircle.SquareDeletion
open ThirdLayer FirstSource
noncomputable section

/-- Every positive power bounds the number of lattice points on a real
circle in a set of bounded diameter. This statement has no arithmetic
counting hypothesis. -/
theorem circle_multiplicity_diameter (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ D : ℝ,1≤D → ∀ A : Finset Site,
      euclideanCyclic A → diameterAtMost A D → (A.card:ℝ)≤C*D^ε := by
  classical
  obtain ⟨C,cp,bound⟩ := Arithmetic.real_circle_card_subpower ε hε
  refine ⟨C,cp,fun D d1 A circle diameter => ?_⟩
  have pi : Function.Injective point := by
    intro x y eq
    exact Prod.ext (congrArg GridPoint.x eq) (congrArg GridPoint.y eq)
  have hc : ∃ a b r : ℝ,∀ z∈A.image point,EuclideanSemantics.OnRealCircle a b r z := by
    obtain ⟨a,b,r,h⟩ := circle
    refine ⟨a,b,r,fun z hz => ?_⟩
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact h w hw
  have hd : ∀ p∈A.image point,∀ q∈A.image point,
      ((p.x:ℝ)-q.x)^2+((p.y:ℝ)-q.y)^2≤D^2 := by
    intro p hp q hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    exact diameter u hu v hv
  have h := bound D d1 (A.image point) hc hd
  rwa [Finset.card_image_of_injective A pi] at h

end
end NoFourCircle.SquareDeletion
