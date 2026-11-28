import NoFourOnACircleV3_2_OrdinaryTail

namespace NoFourCircle.ThirdLayer.OrdinaryTail
open FirstDirections FirstLineGraph
noncomputable section

def slots (n r : ℕ) : List ℚ :=
  let l:=(heavy r).toList.map (fun d=>slot n (height d))
  l++l++l++l

private theorem sub_sum {x y : List ℚ} (h : x.Sublist y) (pos : ∀v∈y,0≤v) :
    x.sum≤y.sum := by
  induction h with
  | slnil => exact le_rfl
  | @cons x y a h ih =>
    have z:=ih (fun v hv=>pos v (List.mem_cons_of_mem a hv))
    simp only [List.sum_cons]
    linarith only [z,pos a List.mem_cons_self]
  | @cons₂ x y a h ih =>
    simpa only [List.sum_cons] using add_le_add_right (ih (fun v hv=>pos v (List.mem_cons_of_mem a hv))) a

/-- The constant is uniform over n and R, both roots, all choices of the
shared or special direction to omit, and all truncation orders k. -/
theorem factorial_slots {n r : ℕ} (pos : 0<n) (bound : r≤n) (xs : List ℚ)
    (covered : xs.Sublist (slots n r)) (k : ℕ) :
    (k.factorial:ℚ)*Bonferroni.elementary xs k≤(256:ℚ)^k := by
  have base (v) (h : v∈slots n r) : 0≤v := by
    have h' : v∈(heavy r).toList.map (fun d=>slot n (height d)) := by
      simpa only [slots,List.mem_append,or_self] using h
    obtain ⟨d,_,rfl⟩:=List.mem_map.mp h'
    unfold slot;positivity
  have small : (slots n r).sum≤256 := by
    simp only [slots,List.sum_append,Finset.sum_map_toList]
    linarith only [four_slot_sum pos bound]
  have up:=(sub_sum covered base).trans small
  have df : ∀j,Bonferroni.factorial j=Nat.factorial j := by
    intro j;induction j with
    | zero => rfl
    | succ j ih => simp only [Bonferroni.factorial,Nat.factorial_succ,ih,mul_comm]
  rw [←df k]
  exact (Bonferroni.elementary_factorial_bound xs (fun v hv=>base v (covered.subset hv)) k).trans
    (pow_le_pow_left₀ (List.sum_nonneg (fun v hv=>base v (covered.subset hv))) up k)

end
end NoFourCircle.ThirdLayer.OrdinaryTail
