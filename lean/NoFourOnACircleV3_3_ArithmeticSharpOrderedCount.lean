import NoFourOnACircleV3_3_ArithmeticSharpPrimitive
import NoFourOnACircleV3_3_ArithmeticScaling

/-! # Counting actual ordered cyclic triples after removing common factors -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

theorem ordered_quadrilateral_sharp_count (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ R : ℕ,∀ S : Finset GaussianTriple,
      (∀ t∈S,OrderedAsymmetric t)→
      (∀ t∈S,GaussianChordBounds R t)→
      (S.card:ℝ)≤C*(R:ℝ)^(76/29+ε) := by
  classical
  obtain ⟨A,ap,ab⟩ := primitive_quadrilateral_sharp_count ε ep
  obtain ⟨B,bp,bb⟩ := gaussian_quotient_radius_sum (76/29+ε) (by linarith)
  refine ⟨A*B,mul_pos ap bp,?_⟩
  intro R S geometry bounds
  let ι := {t : GaussianTriple // t∈S}
  have pn (t : ι) : t.val.1≠0 := by
    intro eq
    have h:=(geometry t.val t.property).pq
    rw [eq] at h
    simp [gaussianArea] at h
  let d (t : ι) := primitiveScaleData t.val (pn t)
  let T : Finset ι := Finset.univ
  let G := T.image (fun t => (d t).factor)
  have each (δ : GaussianInt) (hd : δ∈G) :
      ((T.filter (fun t => (d t).factor=δ)).card:ℝ)≤
      A*(quotientRadius R (gaussianNorm δ):ℝ)^(76/29+ε) := by
    let U := T.filter (fun t => (d t).factor=δ)
    let V := U.image (fun t => (d t).triple)
    have vc : V.card=U.card := Finset.card_image_iff.mpr (by
      intro t ht u hu eq
      have dt:=(Finset.mem_filter.mp ht).2
      have du:=(Finset.mem_filter.mp hu).2
      change (d t).triple=(d u).triple at eq
      apply Subtype.ext
      calc
        t.val=scaleTriple (d t).factor (d t).triple := (d t).reconstruct.symm
        _=scaleTriple (d u).factor (d u).triple := by rw [dt,du,eq]
        _=u.val := (d u).reconstruct)
    obtain ⟨w,_,we⟩ := Finset.mem_image.mp hd
    have rad : 2≤quotientRadius R (gaussianNorm δ) := by
      rw [←we]
      exact (d w).radius_ge_two (geometry w.val w.property) R (bounds w.val w.property)
    have raw:=ab (quotientRadius R (gaussianNorm δ)) rad V
      (by
        intro t ht
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
        exact (d u).geometry (geometry u.val u.property))
      (by
        intro t ht
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
        have eq:=(Finset.mem_filter.mp hu).2
        rw [←eq]
        exact (d u).bounds R (bounds u.val u.property))
    rwa [vc] at raw
  have series:=bb R G (by
    intro δ hd
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨(d t).nonzero,(d t).factor_bound (geometry t.val t.property) R (bounds t.val t.property)⟩)
  have cards : S.card=∑ δ∈G,(T.filter (fun t => (d t).factor=δ)).card := by
    have h:=Finset.card_eq_sum_card_image (fun t : ι => (d t).factor) T
    have tc : T.card=S.card := by simp [T,ι]
    exact tc.symm.trans h
  calc
    (S.card:ℝ)=∑ δ∈G,((T.filter (fun t => (d t).factor=δ)).card:ℝ) := by
      exact_mod_cast cards
    _≤∑ δ∈G,A*(quotientRadius R (gaussianNorm δ):ℝ)^(76/29+ε) :=
      Finset.sum_le_sum each
    _=A*(∑ δ∈G,(quotientRadius R (gaussianNorm δ):ℝ)^(76/29+ε)) := (Finset.mul_sum ..).symm
    _≤A*(B*(R:ℝ)^(76/29+ε)) := mul_le_mul_of_nonneg_left series ap.le
    _=(A*B)*(R:ℝ)^(76/29+ε) := by ring

end
end NoFourCircle.Arithmetic
