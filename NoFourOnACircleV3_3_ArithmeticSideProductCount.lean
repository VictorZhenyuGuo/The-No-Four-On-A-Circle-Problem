import NoFourOnACircleV3_3_ArithmeticSideSum

/-! # Positive tuples with bounded product -/
namespace NoFourCircle.Arithmetic
noncomputable section
open scoped BigOperators

/-- The number of positive ordered factorizations with product at most
`L` is `O(L^(1+epsilon))` in every fixed dimension. -/
theorem positive_tuple_product_count (k : ℕ) (ε : ℝ) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ S : Finset (Fin k → ℕ),
      (∀ v ∈ S, ∀ i, 0 < v i) → (∀ v ∈ S, ((∏ i,v i:ℕ):ℝ) ≤ L) →
      (S.card:ℝ) ≤ C*L^(1+ε) := by
  obtain ⟨C,cp,count⟩ := factorizations_card_subpower k ε ep
  refine ⟨C,cp,fun L l1 S positive product => ?_⟩
  classical
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one l1
  let key := fun v : Fin k → ℕ => ∏ i,v i
  let J := S.image key
  have info (n) (hn : n ∈ J) : 0 < n ∧ (n:ℝ) ≤ L := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    exact ⟨Finset.prod_pos (fun i _ => positive v hv i),product v hv⟩
  have jsub : J ⊆ Finset.Icc 1 ⌊L⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(info n hn).1,(Nat.le_floor_iff lp.le).mpr (info n hn).2⟩
  have jcard : (J.card:ℝ) ≤ L := by
    have h : J.card ≤ ⌊L⌋₊ := by simpa using Finset.card_le_card jsub
    exact (show (J.card:ℝ) ≤ ⌊L⌋₊ by exact_mod_cast h).trans (Nat.floor_le lp.le)
  have each (n) (hn : n ∈ J) : ((S.filter (fun v => key v=n)).card:ℝ) ≤ C*L^ε := by
    have nz := (info n hn).1.ne'
    have sub : S.filter (fun v => key v=n) ⊆ factorizations k n := by
      intro v hv
      exact (mem_factorizations nz v).mpr (Finset.mem_filter.mp hv).2
    have h : ((S.filter (fun v => key v=n)).card:ℝ) ≤ (factorizations k n).card := by
      exact_mod_cast Finset.card_le_card sub
    exact h.trans ((count n nz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (info n hn).2 ep.le) cp.le))
  have cards : (S.card:ℝ) = ∑ n∈J,((S.filter (fun v => key v=n)).card:ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image key S
  calc
    (S.card:ℝ) = _ := cards
    _ ≤ ∑ _n∈J,C*L^ε := Finset.sum_le_sum each
    _ = (J.card:ℝ)*(C*L^ε) := by simp
    _ ≤ L*(C*L^ε) := mul_le_mul_of_nonneg_right jcard (by positivity)
    _ = C*L^(1+ε) := by rw [Real.rpow_add lp,Real.rpow_one]; ring

end
end NoFourCircle.Arithmetic
