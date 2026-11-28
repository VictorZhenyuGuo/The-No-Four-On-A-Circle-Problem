import NoFourOnACircleV3_3_ArithmeticAnchors
import NoFourOnACircleV3_3_ArithmeticSharpAsymmetricCount

/-! # Counting actual asymmetric lattice four-sets -/
namespace NoFourCircle.Arithmetic
noncomputable section
open ThirdLayer SquareDeletion
open scoped BigOperators

theorem asymmetric_four_set_sharp_bound (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ R : ℕ,∀ A : Finset Site,
      diameterAtMost A R →
      ((asymmetricFour A).card:ℝ)≤C*A.card*(R:ℝ)^(76/29+ε) := by
  classical
  obtain ⟨C,cp,cb⟩ := anchored_asymmetric_sharp_count ε ep
  refine ⟨C,cp,?_⟩
  intro R A diameter
  let S:=asymmetricFour A
  let ι:={Z : Finset Site // Z∈S}
  have members (Z : ι) : Z.val⊆A ∧ Z.val.card=4 ∧
      euclideanCyclic Z.val ∧ ¬isosceles Z.val := by
    obtain ⟨h,c,s⟩ := Finset.mem_filter.mp Z.property
    obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp h
    exact ⟨sub,card,c,s⟩
  let d (Z : ι):=fourSetData Z.val (members Z).2.1
  let T:Finset ι:=Finset.univ
  let G:=T.image (fun Z => (d Z).anchor)
  have ga : G⊆A := by
    intro o ho
    obtain ⟨Z,_,rfl⟩ := Finset.mem_image.mp ho
    exact (members Z).1 (d Z).anchor_mem
  have each (o : Site) (_ho : o∈G) :
      ((T.filter (fun Z => (d Z).anchor=o)).card:ℝ)≤C*(R:ℝ)^(76/29+ε) := by
    let U:=T.filter (fun Z => (d Z).anchor=o)
    let V:=U.image (fun Z => (d Z).triple)
    have vc : V.card=U.card := Finset.card_image_iff.mpr (by
      intro Z hZ W hW eq
      change (d Z).triple=(d W).triple at eq
      have za:=(Finset.mem_filter.mp hZ).2
      have wa:=(Finset.mem_filter.mp hW).2
      apply Subtype.ext
      calc
        Z.val=translatedGaussianSites (siteGaussian (d Z).anchor)
          (d Z).triple.1 (d Z).triple.2.1 (d Z).triple.2.2 := (d Z).reconstruct.symm
        _=translatedGaussianSites (siteGaussian (d W).anchor)
          (d W).triple.1 (d W).triple.2.1 (d W).triple.2.2 := by rw [za,wa,eq]
        _=W.val := (d W).reconstruct)
    have raw:=cb R (siteGaussian o) V
      (by
        intro t ht
        obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp ht
        have eq:=(Finset.mem_filter.mp hZ).2
        rw [←eq]
        exact (d Z).geometry (members Z).2.2.1 (members Z).2.2.2)
      (by
        intro t ht
        obtain ⟨Z,_,rfl⟩ := Finset.mem_image.mp ht
        exact (d Z).bounds R (fun p hp q hq =>
          diameter p ((members Z).1 hp) q ((members Z).1 hq)))
    rwa [vc] at raw
  have cards : S.card=∑ o∈G,(T.filter (fun Z => (d Z).anchor=o)).card := by
    have h:=Finset.card_eq_sum_card_image (fun Z : ι => (d Z).anchor) T
    have tc : T.card=S.card := by simp [T,ι]
    exact tc.symm.trans h
  have gc : (G.card:ℝ)≤A.card := by exact_mod_cast Finset.card_le_card ga
  calc
    (S.card:ℝ)=∑ o∈G,((T.filter (fun Z => (d Z).anchor=o)).card:ℝ) := by
      exact_mod_cast cards
    _≤∑ _o∈G,C*(R:ℝ)^(76/29+ε) := Finset.sum_le_sum each
    _=(G.card:ℝ)*(C*(R:ℝ)^(76/29+ε)) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _≤(A.card:ℝ)*(C*(R:ℝ)^(76/29+ε)) := mul_le_mul_of_nonneg_right gc (by positivity)
    _=C*A.card*(R:ℝ)^(76/29+ε) := by ring

end
end NoFourCircle.Arithmetic
