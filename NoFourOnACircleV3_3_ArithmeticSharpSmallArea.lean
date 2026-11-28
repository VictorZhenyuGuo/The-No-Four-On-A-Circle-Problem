import NoFourOnACircleV3_3_ArithmeticSmallArea
import NoFourOnACircleV3_3_ArithmeticSharpMainDyadic

/-! # The optimized actual primitive small-area count with two free thresholds -/
namespace NoFourCircle.Arithmetic
noncomputable section

/-- Both parameter counts now apply to actual cyclic triples. The only
remaining hypotheses describe their geometry, primitivity, and size. -/
theorem primitive_sharp_small_area_count (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ H R B E : ℕ,1≤H→1≤E→1≤B→R≤B→H*R≤E*B→∀ S : Finset GaussianTriple,
      (∀ t∈S,OrderedPrimitiveAsymmetric t)→
      (∀ t∈S,gaussianNorm t.2.1≤R)→
      (∀ t∈S,normalizedTotalArea t.1 t.2.1 t.2.2≤H)→
      (S.card:ℝ)≤C*((H.log2+1:ℝ)*B*(H:ℝ)^(2/5+ε)+
        (E:ℝ)^ε*(R.log2+1:ℝ)*((R:ℝ)+(E:ℝ)^2)) := by
  classical
  obtain ⟨C,cp,main⟩ := sharp_main_parameter_count_bounded_area ε ep
  obtain ⟨K,kp,small⟩ := small_tau_parameter_count ε ep
  refine ⟨C+K,add_pos cp kp,?_⟩
  intro H R B E hp ee bp rb balance S geometry norm area
  let ι := {t : GaussianTriple // t∈S}
  let d (t : ι) := primitiveQuadrilateralData t.val.1 t.val.2.1 t.val.2.2
    (geometry t.val t.property).cyclic (geometry t.val t.property).pq
    (geometry t.val t.property).qr (geometry t.val t.property).primitive
  let T : Finset ι := Finset.univ
  let Tm := T.filter (fun t => mainWeight (d t).parameters≤B)
  let Ts := T.filter (fun t => ¬mainWeight (d t).parameters≤B)
  let M := Tm.image (fun t => (d t).mainPoint)
  let Q := Ts.image (fun t => (d t).smallPoint)
  have im : Function.Injective (fun t : ι => (d t).mainPoint) := by
    intro t u eq
    apply Subtype.ext
    exact (d t).main_vertices.symm.trans ((congrArg mainVertices eq).trans (d u).main_vertices)
  have iq : Function.Injective (fun t : ι => (d t).smallPoint) := by
    intro t u eq
    apply Subtype.ext
    exact (d t).small_vertices.symm.trans ((congrArg smallTauVertices eq).trans (d u).small_vertices)
  have maincount := main H B hp M
    (by
      intro q hq
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
      exact (d t).main_model)
    (by
      intro q hq
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
      change SideParameters.area (d t).parameters 4≤H
      rw [(d t).parameter_total]
      exact area t.val t.property)
    (by
      intro q hq
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
      exact (d t).parameter_nonsymmetric_of_raw
        (geometry t.val t.property).nonsym1 (geometry t.val t.property).nonsym2)
    (by
      intro q hq
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
      rw [(d t).main_middle]
      exact (norm t.val t.property).trans rb)
    (by
      intro q hq
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp ht).2)
  have smallcount := small E 1 R ee (by norm_num) Q
    (by
      intro q hq
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
      exact (d t).small_model)
    (by
      intro q hq
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hq
      exact (d t).small_budget 1 R (by simpa only [one_mul] using norm t.val t.property))
    (by
      intro q hq
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
      have large : B≤mainWeight (d t).parameters := Nat.le_of_lt
        (Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2)
      have eq:=(d t).middle_norm_identity
      have total : SideParameters.area (d t).parameters 4≤H := by
        rw [(d t).parameter_total]
        exact area t.val t.property
      have ub : tauFactorWeight ((d t).smallPoint.1 1)*B≤E*B := by
        calc
          _≤tauFactorWeight ((d t).smallPoint.1 1)*mainWeight (d t).parameters := Nat.mul_le_mul_left _ large
          _=SideParameters.area (d t).parameters 4*gaussianNorm t.val.2.1 := eq
          _≤H*R := Nat.mul_le_mul total (norm t.val t.property)
          _≤E*B := balance
      exact Nat.le_of_mul_le_mul_right ub (by omega))
  simp only [Nat.cast_one,mul_one] at smallcount
  have cards : M.card+Q.card=S.card := by
    have split := Finset.filter_card_add_filter_neg_card_eq_card (s:=T)
      (fun t => mainWeight (d t).parameters≤B)
    have mc : M.card=Tm.card := Finset.card_image_of_injective _ im
    have qc : Q.card=Ts.card := Finset.card_image_of_injective _ iq
    have tc : T.card=S.card := by simp [T,ι]
    rw [mc,qc]
    exact split.trans tc
  have realcards : (M.card:ℝ)+(Q.card:ℝ)=(S.card:ℝ) := by exact_mod_cast cards
  have mp : 0≤(H.log2+1:ℝ)*B*(H:ℝ)^(2/5+ε) := by positivity
  have sp : 0≤(E:ℝ)^ε*(R.log2+1:ℝ)*((R:ℝ)+(E:ℝ)^2) := by positivity
  nlinarith only [maincount,smallcount,realcards,mul_nonneg cp.le sp,mul_nonneg kp.le mp]

end
end NoFourCircle.Arithmetic
