import NoFourOnACircleV3_2_TableMarginals

/-! # Exact formal mass of arbitrary sets of positive labels across the merged root lines -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open FirstDirections FirstSource RootTestGeometry TwoAxisRoots PopulationTransfer AxisVacancy
open PaperScale FrozenLine TwoColourPopulation MomentVacancy RootTestVariance FixedOrder SquareReference
noncomputable section
attribute [local instance] Classical.propDecidable

def tableLaw {c n} (E : Construction c n) {p q U V} (F : @Table (R n) n p q U V) : ℚ :=
  ∏k,independent (demands n p q U V F k) E.α E.β E.H

def pinsHold {r n p q U V} (D F : @Table r n p q U V) :=
  ∀k,slotConstraint (D k).1 (D k).2 (F k).1 (F k).2

theorem rectangle_mass {c n} (E : Construction c n) {p q U V} (D : @Table (R n) n p q U V) :
    (∑F : Table n p q U V,if pinsHold D F then tableLaw E F else 0)=∏k,FrozenLine.atom E.α E.β E.H (D k).1 (D k).2 := by
  let w (k : Slots p q U V) (u : Option (carrier n p q U k.val)×Option (carrier n p q U k.val)) :=
    if slotConstraint (D k).1 (D k).2 u.1 u.2 then independent (atLine (direction (R n) k.val.1) (pivot p q U k.val) u.1 u.2) E.α E.β E.H else 0
  have mask (F) : (if pinsHold D F then tableLaw E F else 0)=∏k,w k (F k) := by
    by_cases h:pinsHold D F
    · rw [if_pos h];apply Finset.prod_congr rfl;intro k _;exact (if_pos (h k)).symm
    · rw [if_neg h];apply Eq.symm;unfold pinsHold at h;push_neg at h;obtain ⟨k,h⟩:=h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg h)
  simp_rw [mask,←Fintype.prod_sum]
  apply Finset.prod_congr rfl;intro k _;rw [Fintype.sum_prod_type]
  exact positive_rectangle _ _ E.α E.β E.H E.width (D k).1 (D k).2

theorem formal_entry_upper {c n} (E : Construction c n) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1) (i : Index (R n))
    (p : Site) (x y : Option (line n (point (direction (R n) i)) (point p))) :
    0≤FrozenLine.atom E.α E.β E.H x y ∧ FrozenLine.atom E.α E.β E.H x y≤(E.H/(n:ℚ))^(size x y) := by
  have np : 0<(n:ℚ):=by exact_mod_cast E.positive
  have H1 : 1≤E.H:=by linarith only [E.width]
  have K' (u v : line n (point (direction (R n) i)) (point p)) : 0≤K n E.H (point (direction (R n) i)) u v ∧ K n E.H (point (direction (R n) i)) u v≤E.H := by
    rw [←ref_kernel E i p u v]
    unfold Model.K;split
    · exact AxisAssignments.AllLine.grid_kernel_bounds n E.width _ _ _
    · exact ⟨zero_le_one,H1⟩
  cases x with
  | none=>cases y with
    | none=>simp [FrozenLine.atom,size]
    | some v=>simpa only [FrozenLine.atom,size,Option.toList_some,Option.toList_none,List.length_nil,List.length_cons,Nat.zero_add,pow_one] using
        And.intro (div_nonneg b.1 np.le) (div_le_div_of_nonneg_right (b.2.trans H1) np.le)
  | some u=>cases y with
    | none=>simpa only [FrozenLine.atom,size,Option.toList_some,Option.toList_none,List.length_nil,List.length_cons,Nat.zero_add,Nat.add_zero,pow_one] using
        And.intro (div_nonneg a.1 np.le) (div_le_div_of_nonneg_right (a.2.trans H1) np.le)
    | some v=>
      change 0≤(E.α/n)*(E.β/n)*K n E.H (point (direction (R n) i)) u v ∧ _≤(E.H/n)^2
      constructor
      · exact mul_nonneg (mul_nonneg (div_nonneg a.1 np.le) (div_nonneg b.1 np.le)) (K' u v).1
      · change (E.α/n)*(E.β/n)*K n E.H (point (direction (R n) i)) u v≤(E.H/n)^2
        rw [div_mul_div_comm,div_mul_eq_mul_div,pow_two,div_mul_div_comm]
        apply div_le_div_of_nonneg_right _ (mul_nonneg np.le np.le)
        calc E.α*E.β*K n E.H (point (direction (R n) i)) u v≤(1:ℚ)*1*E.H:=mul_le_mul (mul_le_mul a.2 b.2 b.1 zero_le_one) (K' u v).2 (K' u v).1 (by norm_num)
             _≤E.H*E.H:=by nlinarith [H1]

/-- Every extra formal mark costs an additional power of n, even if the
two slots prescribe the same physical site. -/
theorem rectangle_upper {c n} (E : Construction c n) (a : 0≤E.α ∧ E.α≤1) (b : 0≤E.β ∧ E.β≤1)
    {p q U V} (D : @Table (R n) n p q U V) :
    (∑F : Table n p q U V,if pinsHold D F then tableLaw E F else 0)≤(E.H/(n:ℚ))^(∑k,size (D k).1 (D k).2) := by
  rw [rectangle_mass,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun k _=>(formal_entry_upper E a b k.val.1 (pivot p q U k.val) (D k).1 (D k).2).1)
    (fun k _=>(formal_entry_upper E a b k.val.1 (pivot p q U k.val) (D k).1 (D k).2).2)

end
end NoFourCircle.ThirdLayer.MergedRootLines
