import NoFourOnACircleV3_3_ArithmeticAnchors

/-! # The number of possible anchors in a lattice set of bounded diameter -/
namespace NoFourCircle.Arithmetic
noncomputable section
open ThirdLayer SquareDeletion

theorem lattice_diameter_card (A : Finset Site) (R : ℕ) (rp : 1≤R)
    (diameter : diameterAtMost A R) : A.card≤9*R^2 := by
  classical
  by_cases ne : A.Nonempty
  · obtain ⟨o,ho⟩ := ne
    let f (p : Site):=siteGaussian p-siteGaussian o
    have inj : Function.Injective f := by
      intro p q h
      exact siteGaussian_injective (sub_left_inj.mp h)
    have sub : A.image f⊆gaussianDisc (R^2) := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      apply (mem_gaussianDisc _ _).mpr
      have h:=diameter p hp o ho
      have norm : (gaussianNorm (f p):ℝ)≤(R:ℝ)^2 := by
        rw [←gaussianNorm_real]
        simpa only [f,siteGaussian,Zsqrtd.re_sub,Zsqrtd.im_sub,Int.cast_sub] using h
      exact_mod_cast norm
    calc
      A.card=(A.image f).card := (Finset.card_image_of_injective A inj).symm
      _≤(gaussianDisc (R^2)).card := Finset.card_le_card sub
      _≤9*R^2 := gaussianDisc_card_le _ (by nlinarith only [rp])
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]
    omega

end
end NoFourCircle.Arithmetic
