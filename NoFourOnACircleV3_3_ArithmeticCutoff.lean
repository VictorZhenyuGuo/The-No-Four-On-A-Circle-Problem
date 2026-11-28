import NoFourOnACircleV3_3_ArithmeticLargeArea

/-! # Splitting actual primitive triples at a normalized-area cutoff -/
namespace NoFourCircle.Arithmetic
noncomputable section

theorem primitive_cutoff_count {ε η : ℝ} (ep : 0<ε) (e1 : ε<1) (hp : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ R H : ℕ,1≤R→2≤H→∀ S : Finset GaussianTriple,
      (∀ t∈S,OrderedPrimitiveAsymmetric t)→
      (∀ t∈S,GaussianChordBounds R t)→
      (S.card:ℝ)≤C*((H.log2+1:ℝ)*(R:ℝ)^2*(H:ℝ)^(1/2+ε)+
        (H:ℝ)^ε*((R^2).log2+1:ℝ)*((R:ℝ)^2+(H:ℝ)^2)+
        (R:ℝ)^(4+η)*((H:ℝ)/2)^(-1+ε)) := by
  classical
  obtain ⟨A,ap,small⟩ := primitive_small_area_count ε ep
  obtain ⟨B,bp,large⟩ := large_normalized_area_count ep e1 hp
  refine ⟨A+B,add_pos ap bp,?_⟩
  intro R H rp hp S geometry bounds
  let L := S.filter (fun t => normalizedTotalArea t.1 t.2.1 t.2.2≤H)
  let U := S.filter (fun t => ¬normalizedTotalArea t.1 t.2.1 t.2.2≤H)
  have lh:=small H (R^2) (by omega) L
    (fun t ht => geometry t (Finset.mem_filter.mp ht).1)
    (fun t ht => (bounds t (Finset.mem_filter.mp ht).1).q)
    (fun t ht => (Finset.mem_filter.mp ht).2)
  have uh:=large R rp H (by exact_mod_cast hp) U
    (fun t ht => geometry t (Finset.mem_filter.mp ht).1)
    (fun t ht => bounds t (Finset.mem_filter.mp ht).1)
    (fun t ht => by exact_mod_cast (Nat.le_of_lt
      (Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2)))
  push_cast at lh
  have cards : L.card+U.card=S.card := Finset.filter_card_add_filter_neg_card_eq_card _
  have realcards : (L.card:ℝ)+(U.card:ℝ)=(S.card:ℝ) := by exact_mod_cast cards
  have a : 0≤(H.log2+1:ℝ)*(R:ℝ)^2*(H:ℝ)^(1/2+ε)+
        (H:ℝ)^ε*((R^2).log2+1:ℝ)*((R:ℝ)^2+(H:ℝ)^2) := by positivity
  have b : 0≤(R:ℝ)^(4+η)*((H:ℝ)/2)^(-1+ε) := by positivity
  nlinarith only [lh,uh,realcards,mul_nonneg ap.le b,mul_nonneg bp.le a]

end
end NoFourCircle.Arithmetic
