import NoFourOnACircleV3_3_ArithmeticQuadrilateralData
import NoFourOnACircleV3_3_ArithmeticMainDyadic
import NoFourOnACircleV3_3_ArithmeticSmallTauCount

/-! # Counting actual primitive cyclic triples with bounded normalized area -/
namespace NoFourCircle.Arithmetic
noncomputable section

structure OrderedPrimitiveAsymmetric (t : GaussianTriple) : Prop where
  cyclic : GaussianCyclic t.1 t.2.1 t.2.2
  pq : 0<gaussianArea t.1 t.2.1
  qr : 0<gaussianArea t.2.1 t.2.2
  primitive : PrimitiveGaussianTriple t.1 t.2.1 t.2.2
  nonsym1 : gaussianArea t.1 t.2.2≠gaussianArea t.2.1 t.2.2
  nonsym2 : gaussianArea t.1 t.2.2≠gaussianArea t.1 t.2.1

/-- Both parameter counts now apply to actual cyclic triples. The only
remaining hypotheses describe their geometry, primitivity, and size. -/
theorem primitive_small_area_count (ε : ℝ) (ep : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ H R : ℕ,1≤H→∀ S : Finset GaussianTriple,
      (∀ t∈S,OrderedPrimitiveAsymmetric t)→
      (∀ t∈S,gaussianNorm t.2.1≤R)→
      (∀ t∈S,normalizedTotalArea t.1 t.2.1 t.2.2≤H)→
      (S.card:ℝ)≤C*((H.log2+1:ℝ)*R*(H:ℝ)^(1/2+ε)+
        (H:ℝ)^ε*(R.log2+1:ℝ)*((R:ℝ)+(H:ℝ)^2)) := by
  classical
  obtain ⟨C,cp,main⟩ := main_parameter_count_bounded_area ε ep
  obtain ⟨K,kp,small⟩ := small_tau_parameter_count ε ep
  refine ⟨C+K,add_pos cp kp,?_⟩
  intro H R hp S geometry norm area
  let ι := {t : GaussianTriple // t∈S}
  let d (t : ι) := primitiveQuadrilateralData t.val.1 t.val.2.1 t.val.2.2
    (geometry t.val t.property).cyclic (geometry t.val t.property).pq
    (geometry t.val t.property).qr (geometry t.val t.property).primitive
  let T : Finset ι := Finset.univ
  let Tm := T.filter (fun t => mainWeight (d t).parameters≤R)
  let Ts := T.filter (fun t => ¬mainWeight (d t).parameters≤R)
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
  have maincount := main H R hp M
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
      exact norm t.val t.property)
    (by
      intro q hq
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp ht).2)
  have smallcount := small H 1 R hp (by norm_num) Q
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
      have large : R≤mainWeight (d t).parameters := Nat.le_of_lt
        (Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2)
      exact ((d t).small_of_large_weight R (norm t.val t.property) large).trans
        ((d t).parameter_total ▸ area t.val t.property))
  simp only [Nat.cast_one,mul_one] at smallcount
  have cards : M.card+Q.card=S.card := by
    have split := Finset.filter_card_add_filter_neg_card_eq_card (s:=T)
      (fun t => mainWeight (d t).parameters≤R)
    have mc : M.card=Tm.card := Finset.card_image_of_injective _ im
    have qc : Q.card=Ts.card := Finset.card_image_of_injective _ iq
    have tc : T.card=S.card := by simp [T,ι]
    rw [mc,qc]
    exact split.trans tc
  have realcards : (M.card:ℝ)+(Q.card:ℝ)=(S.card:ℝ) := by exact_mod_cast cards
  have mp : 0≤(H.log2+1:ℝ)*R*(H:ℝ)^(1/2+ε) := by positivity
  have sp : 0≤(H:ℝ)^ε*(R.log2+1:ℝ)*((R:ℝ)+(H:ℝ)^2) := by positivity
  nlinarith only [maincount,smallcount,realcards,mul_nonneg cp.le sp,mul_nonneg kp.le mp]

end
end NoFourCircle.Arithmetic
