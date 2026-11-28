import NoFourOnACircleV3_3_HostTableMarginals

/-! # Exact product table probabilities with varying host-line occupancies -/
namespace NoFourCircle.HostFrozenLine
open FirstSource RootTestGeometry RootTestVariance
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Table {ι : Type*} {n host} (r : ι → Demand n host) := ∀ i, Entry (r i)

def tableLaw {ι : Type*} [Fintype ι] {n host} (r : ι → Demand n host)
    (α β H : ℚ) (F : Table r) : ℚ :=
  ∏ i, independent (atLine (r i).d (r i).p (F i).1 (F i).2) α β H

def pinsHold {ι : Type*} {n host} (r : ι → Demand n host) (D F : Table r) :=
  ∀ i, slotConstraint (D i).1 (D i).2 (F i).1 (F i).2

/-- Each line has its own surviving length; all complete independent
assignments still have total mass exactly one. -/
theorem independent_table_total {ι : Type*} [Fintype ι] {n host} (r : ι → Demand n host)
    (α β H : ℚ) (hp : 2 < H) : (∑ F : Table r, tableLaw r α β H F) = 1 := by
  unfold tableLaw
  rw [←Fintype.prod_sum (f := fun i (v : Entry (r i)) => independent (atLine (r i).d (r i).p v.1 v.2) α β H)]
  have localTotal (i : ι) : (∑ v : Entry (r i), independent (atLine (r i).d (r i).p v.1 v.2) α β H) = 1 := by
    rw [Fintype.sum_prod_type]
    exact table_norm (r i).d (r i).p α β H hp
  simp_rw [localTotal]
  simp

/-- Formal first/second label constraints factor exactly, even if two
formal slots prescribe the same physical site. -/
theorem rectangle_mass {ι : Type*} [Fintype ι] {n host} (r : ι → Demand n host)
    (α β H : ℚ) (hp : 2 < H) (D : Table r) :
    (∑ F : Table r, if pinsHold r D F then tableLaw r α β H F else 0) =
      ∏ i, atom α β H (D i).1 (D i).2 := by
  let w (i : ι) (u : Entry (r i)) :=
    if slotConstraint (D i).1 (D i).2 u.1 u.2 then independent (atLine (r i).d (r i).p u.1 u.2) α β H else 0
  have mask (F : Table r) : (if pinsHold r D F then tableLaw r α β H F else 0) = ∏ i, w i (F i) := by
    by_cases h : pinsHold r D F
    · rw [if_pos h]
      apply Finset.prod_congr rfl
      intro i _
      exact (if_pos (h i)).symm
    · rw [if_neg h]
      apply Eq.symm
      unfold pinsHold at h
      push_neg at h
      obtain ⟨i,h⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg h)
  simp_rw [mask,←Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  exact positive_rectangle (r i).d (r i).p α β H hp (D i).1 (D i).2

end
end NoFourCircle.HostFrozenLine
