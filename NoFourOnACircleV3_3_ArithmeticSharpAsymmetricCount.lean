import NoFourOnACircleV3_3_ArithmeticSharpOrderedCount
import NoFourOnACircleV3_3_ArithmeticOrientation

/-! # Uniform counting for actual anchored asymmetric cyclic quadruples -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

theorem anchored_asymmetric_sharp_count (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ R : ℕ,∀ o : GaussianInt,∀ S : Finset GaussianTriple,
      (∀ t∈S,GeometricAsymmetric o t)→
      (∀ t∈S,GaussianChordBounds R t)→
      (S.card:ℝ)≤C*(R:ℝ)^(76/29+ε) := by
  classical
  obtain ⟨A,ap,ab⟩ := ordered_quadrilateral_sharp_count ε ep
  refine ⟨6*A,by positivity,?_⟩
  intro R o S geometry bounds
  let ι := {t : GaussianTriple // t∈S}
  let order (t : ι) := positiveOrder o t.val (geometry t.val t.property)
  let T : Finset ι := Finset.univ
  let G := T.image order
  have each (i : Fin 6) (hi : i∈G) :
      ((T.filter (fun t => order t=i)).card:ℝ)≤A*(R:ℝ)^(76/29+ε) := by
    let U := T.filter (fun t => order t=i)
    let V := U.image (fun t => gaussianOrder i t.val)
    have vc : V.card=U.card := Finset.card_image_iff.mpr (by
      intro t _ u _ eq
      exact Subtype.ext (gaussianOrder_injective i eq))
    have raw:=ab R V
      (by
        intro t ht
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
        have eq:=(Finset.mem_filter.mp hu).2
        rw [←eq]
        exact positiveOrder_spec o u.val (geometry u.val u.property))
      (by
        intro t ht
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
        exact (bounds u.val u.property).order R u.val i)
    rwa [vc] at raw
  have cards : S.card=∑ i∈G,(T.filter (fun t => order t=i)).card := by
    have h:=Finset.card_eq_sum_card_image order T
    have tc : T.card=S.card := by simp [T,ι]
    exact tc.symm.trans h
  have gc : (G.card:ℝ)≤6 := by
    have h:=Finset.card_le_univ G
    norm_num only [Fintype.card_fin] at h
    exact_mod_cast h
  calc
    (S.card:ℝ)=∑ i∈G,((T.filter (fun t => order t=i)).card:ℝ) := by
      exact_mod_cast cards
    _≤∑ _i∈G,A*(R:ℝ)^(76/29+ε) := Finset.sum_le_sum each
    _=(G.card:ℝ)*(A*(R:ℝ)^(76/29+ε)) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _≤6*(A*(R:ℝ)^(76/29+ε)) := mul_le_mul_of_nonneg_right gc (by positivity)
    _=(6*A)*(R:ℝ)^(76/29+ε) := by ring

end
end NoFourCircle.Arithmetic
