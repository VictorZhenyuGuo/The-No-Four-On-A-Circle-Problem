import NoFourOnACircleV3_3_ArithmeticFactorizations
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Simultaneous gcd decomposition

Positive integers indexed by a finite set admit factors indexed by subsets.
Every prime occurs only along a chain of subsets.  The construction strips
one prime simultaneously from all coordinates it divides, and inducts on
the sum of the coordinates.  This is the decomposition of Huxley–Konyagin,
Lemma 4, without imposing any additive relations on the input integers.
-/
namespace NoFourCircle.Arithmetic
open scoped BigOperators
noncomputable section

/-- Factors belonging to incomparable index sets are relatively prime. -/
theorem simultaneous_gcd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (positive : ∀ j, 0 < d j) :
    ∃ e : Finset ι → ℕ, e ∅ = 1 ∧ (∀ a, 0 < e a) ∧
      (∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset ι => j ∈ a), e a) ∧
      (∀ a b, ¬ a ⊆ b → ¬ b ⊆ a → Nat.Coprime (e a) (e b)) := by
  classical
  generalize sum_eq : ∑ j, d j = N
  induction N using Nat.strong_induction_on generalizing d with
  | h N ih =>
    by_cases units : ∀ j, d j = 1
    · refine ⟨fun _ => 1, rfl, fun _ => by norm_num, ?_, ?_⟩
      · intro j; simp [units]
      · intro a b _ _; exact Nat.coprime_one_left _
    · push_neg at units
      obtain ⟨j, hj⟩ := units
      obtain ⟨p, prime, divides⟩ := Nat.exists_prime_and_dvd hj
      let A := Finset.univ.filter (fun i => p ∣ d i)
      let f := fun i => if p ∣ d i then d i / p else d i
      have memA (i : ι) : i ∈ A ↔ p ∣ d i := by simp [A]
      have jm : j ∈ A := (memA j).mpr divides
      have nonempty : A ≠ ∅ := Finset.ne_empty_of_mem jm
      have fp (i : ι) : 0 < f i := by
        dsimp only [f]
        split
        · next hd => exact Nat.div_pos (Nat.le_of_dvd (positive i) hd) prime.pos
        · exact positive i
      have fl (i : ι) : f i ≤ d i := by
        dsimp only [f]; split
        · exact Nat.div_le_self _ _
        · exact le_rfl
      have fj : f j < d j := by
        dsimp only [f]; rw [if_pos divides]
        exact Nat.div_lt_self (positive j) prime.one_lt
      have small : ∑ i, f i < N := by
        rw [←sum_eq]
        exact Finset.sum_lt_sum (fun i _ => fl i) ⟨j,Finset.mem_univ j,fj⟩
      obtain ⟨e, empty, ep, reconstruct, coprime⟩ := ih (∑ i, f i) small f fp rfl
      let E := fun a => (if a = A then p else 1) * e a
      have support (b : Finset ι) (hb : p ∣ e b) : b ⊆ A := by
        intro i hi
        apply (memA i).mpr
        have factor : e b ∣ f i := by
          rw [reconstruct i]
          exact Finset.dvd_prod_of_mem e (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hi⟩)
        have fd : f i ∣ d i := by
          dsimp only [f]; split
          · next hd => exact Nat.div_dvd_of_dvd hd
          · exact dvd_refl _
        exact hb.trans (factor.trans fd)
      refine ⟨E, ?_, ?_, ?_, ?_⟩
      · simp [E, Ne.symm nonempty, empty]
      · intro a
        dsimp only [E]
        exact Nat.mul_pos (by split; exact prime.pos; decide) (ep a)
      · intro i
        dsimp only [E]
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ←reconstruct i]
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,memA]
        by_cases hd : p ∣ d i
        · simp only [hd,if_true,f]
          exact (Nat.mul_div_cancel' hd).symm
        · simp [hd,f]
      · intro a b ab ba
        have a_ne : a ≠ b := by intro h; exact ab (h ▸ Finset.Subset.refl a)
        by_cases ha : a = A
        · subst a
          have pb : Nat.Coprime p (e b) := prime.coprime_iff_not_dvd.mpr (fun hb => ba (support b hb))
          simpa [E,Ne.symm a_ne] using pb.mul_left (coprime A b ab ba)
        · by_cases hb : b = A
          · subst b
            have pa : Nat.Coprime (e a) p := (prime.coprime_iff_not_dvd.mpr (fun ha => ab (support a ha))).symm
            simpa [E,ha] using pa.mul_right (coprime a A ab ba)
          · simpa [E,ha,hb] using coprime a b ab ba

/-- An additive relation excludes a factor whose index set contains
exactly the two summands but not their sum.  Applying this also to the
rearranged relation excludes every two-out-of-three pattern. -/
theorem simultaneous_factor_eq_one_of_sum_or_diff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (e : Finset ι → ℕ) (ep : ∀ a, 0 < e a)
    (reconstruct : ∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset ι => j ∈ a), e a)
    (coprime : ∀ a b, ¬ a ⊆ b → ¬ b ⊆ a → Nat.Coprime (e a) (e b))
    {i j k : ι} (add : d i + d j = d k ∨ d i + d k = d j) (a : Finset ι) (hi : i ∈ a) (hj : j ∈ a)
    (hk : k ∉ a) : e a = 1 := by
  classical
  let P := fun b : Finset ι => a ⊆ b ∧ k ∈ b
  let C := ∏ b ∈ Finset.univ.filter P, e b
  let rest := fun l => ∏ b ∈ Finset.univ.filter (fun b : Finset ι => l ∈ b ∧ ¬ P b), e b
  have cp : 0 < C := Finset.prod_pos (fun b _ => ep b)
  have split (l : ι) (covered : l ∈ a ∨ l = k) : d l = C * rest l := by
    rw [reconstruct l, ←Finset.prod_filter_mul_prod_filter_not
      (Finset.univ.filter (fun b : Finset ι => l ∈ b)) P e]
    congr 1
    · congr 1
      ext b
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_,h⟩
        rcases covered with hla | rfl
        · exact h.1 hla
        · exact h.2
    · simp only [rest,Finset.filter_filter]
  have addRest : rest i + rest j = rest k ∨ rest i + rest k = rest j := by
    rcases add with eq | eq
    · rw [split i (Or.inl hi),split j (Or.inl hj),split k (Or.inr rfl),←Nat.mul_add] at eq
      exact Or.inl (Nat.eq_of_mul_eq_mul_left cp eq)
    · rw [split i (Or.inl hi),split j (Or.inl hj),split k (Or.inr rfl),←Nat.mul_add] at eq
      exact Or.inr (Nat.eq_of_mul_eq_mul_left cp eq)
  have divides (l : ι) (hl : l ∈ a) : e a ∣ rest l := by
    apply Finset.dvd_prod_of_mem e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,hl,fun h => hk h.2⟩
  have divides_sum : e a ∣ rest k := by
    rcases addRest with eq | eq
    · exact eq ▸ dvd_add (divides i hi) (divides j hj)
    · exact (Nat.dvd_add_iff_right (divides i hi)).mpr (by rw [eq]; exact divides j hj)
  have co : Nat.Coprime (e a) (rest k) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro b hb
    obtain ⟨_,kb,notP⟩ := Finset.mem_filter.mp hb
    exact coprime a b (fun ab => notP ⟨ab,kb⟩) (fun ba => hk (ba kb))
  exact Nat.eq_one_of_dvd_coprimes co (dvd_refl _) divides_sum

/-- The twelve possible nontrivial factors after the two area relations. -/
def quadrilateralFactorSets : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {2}, {3}, {4}, {0,1}, {0,3}, {1,2}, {2,3}, {0,2,4}, {1,3,4}, Finset.univ}

set_option synthInstance.maxSize 1000 in
private theorem quadrilateralFactorSets_complete : ∀ a : Finset (Fin 5), a ≠ ∅ →
    (0 ∈ a → 2 ∈ a → 4 ∈ a) → (0 ∈ a → 4 ∈ a → 2 ∈ a) →
    (2 ∈ a → 4 ∈ a → 0 ∈ a) → (1 ∈ a → 3 ∈ a → 4 ∈ a) →
    (1 ∈ a → 4 ∈ a → 3 ∈ a) → (3 ∈ a → 4 ∈ a → 1 ∈ a) →
    a ∈ quadrilateralFactorSets := by decide

/-- The additive area relations force all nineteen other nonempty
subset factors to be one. -/
theorem simultaneous_gcd_quadrilateral_support (d : Fin 5 → ℕ) (e : Finset (Fin 5) → ℕ)
    (empty : e ∅ = 1) (ep : ∀ a, 0 < e a)
    (reconstruct : ∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset (Fin 5) => j ∈ a), e a)
    (coprime : ∀ a b, ¬ a ⊆ b → ¬ b ⊆ a → Nat.Coprime (e a) (e b))
    (even : d 0 + d 2 = d 4) (odd : d 1 + d 3 = d 4)
    (a : Finset (Fin 5)) (outside : a ∉ quadrilateralFactorSets) : e a = 1 := by
  by_contra ne
  have nonempty : a ≠ ∅ := fun h => ne (h ▸ empty)
  apply outside
  apply quadrilateralFactorSets_complete a nonempty
  · intro h0 h2; by_contra h4
    exact ne (simultaneous_factor_eq_one_of_sum_or_diff d e ep reconstruct coprime (Or.inl even) a h0 h2 h4)
  · intro h0 h4; by_contra h2
    exact ne (simultaneous_factor_eq_one_of_sum_or_diff d e ep reconstruct coprime (Or.inr even) a h0 h4 h2)
  · intro h2 h4; by_contra h0
    exact ne (simultaneous_factor_eq_one_of_sum_or_diff d e ep reconstruct coprime
      (Or.inr (by simpa only [Nat.add_comm] using even)) a h2 h4 h0)
  · intro h1 h3; by_contra h4
    exact ne (simultaneous_factor_eq_one_of_sum_or_diff d e ep reconstruct coprime (Or.inl odd) a h1 h3 h4)
  · intro h1 h4; by_contra h3
    exact ne (simultaneous_factor_eq_one_of_sum_or_diff d e ep reconstruct coprime (Or.inr odd) a h1 h4 h3)
  · intro h3 h4; by_contra h1
    exact ne (simultaneous_factor_eq_one_of_sum_or_diff d e ep reconstruct coprime
      (Or.inr (by simpa only [Nat.add_comm] using odd)) a h3 h4 h1)

/-- Huxley–Konyagin Lemma 4, including its additive support restriction. -/
theorem simultaneous_gcd_quadrilateral (d : Fin 5 → ℕ) (positive : ∀ j, 0 < d j)
    (even : d 0 + d 2 = d 4) (odd : d 1 + d 3 = d 4) :
    ∃ e : Finset (Fin 5) → ℕ, e ∅ = 1 ∧ (∀ a, 0 < e a) ∧
      (∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset (Fin 5) => j ∈ a), e a) ∧
      (∀ a b, ¬ a ⊆ b → ¬ b ⊆ a → Nat.Coprime (e a) (e b)) ∧
      (∀ a, a ∉ quadrilateralFactorSets → e a = 1) := by
  obtain ⟨e,empty,ep,reconstruct,coprime⟩ := simultaneous_gcd d positive
  exact ⟨e,empty,ep,reconstruct,coprime,
    simultaneous_gcd_quadrilateral_support d e empty ep reconstruct coprime even odd⟩

/-- Expanding the twelve allowed factors gives the five identities
(4.4)–(4.6) of Huxley–Konyagin. -/
theorem quadrilateral_factor_products (d : Fin 5 → ℕ) (e : Finset (Fin 5) → ℕ)
    (reconstruct : ∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset (Fin 5) => j ∈ a), e a)
    (support : ∀ a, a ∉ quadrilateralFactorSets → e a = 1) :
    d 0 = e {0} * e {0,1} * e {0,3} * e {0,2,4} * e Finset.univ ∧
    d 1 = e {1} * e {0,1} * e {1,2} * e {1,3,4} * e Finset.univ ∧
    d 2 = e {2} * e {1,2} * e {2,3} * e {0,2,4} * e Finset.univ ∧
    d 3 = e {3} * e {0,3} * e {2,3} * e {1,3,4} * e Finset.univ ∧
    d 4 = e {4} * e {0,2,4} * e {1,3,4} * e Finset.univ := by
  classical
  have restricted (j : Fin 5) : d j = ∏ a ∈ quadrilateralFactorSets.filter (fun a => j ∈ a), e a := by
    rw [reconstruct j]
    symm
    apply Finset.prod_subset
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,(Finset.mem_filter.mp ha).2⟩
    · intro a ha outside
      apply support a
      intro h
      exact outside (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp ha).2⟩)
  rw [restricted 0, restricted 1, restricted 2, restricted 3, restricted 4]
  have k0 : quadrilateralFactorSets.filter (fun a => (0 : Fin 5) ∈ a) =
      {{0},{0,1},{0,3},{0,2,4},Finset.univ} := by decide
  have k1 : quadrilateralFactorSets.filter (fun a => (1 : Fin 5) ∈ a) =
      {{1},{0,1},{1,2},{1,3,4},Finset.univ} := by decide
  have k2 : quadrilateralFactorSets.filter (fun a => (2 : Fin 5) ∈ a) =
      {{2},{1,2},{2,3},{0,2,4},Finset.univ} := by decide
  have k3 : quadrilateralFactorSets.filter (fun a => (3 : Fin 5) ∈ a) =
      {{3},{0,3},{2,3},{1,3,4},Finset.univ} := by decide
  have k4 : quadrilateralFactorSets.filter (fun a => (4 : Fin 5) ∈ a) =
      {{4},{0,2,4},{1,3,4},Finset.univ} := by decide
  rw [k0,k1,k2,k3,k4]
  repeat' rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton,mul_assoc,and_self]

/-- Cancelling the common positive factors gives the two reduced area
relations (4.7)–(4.8). -/
theorem quadrilateral_factor_relations (d : Fin 5 → ℕ) (e : Finset (Fin 5) → ℕ)
    (ep : ∀ a, 0 < e a)
    (reconstruct : ∀ j, d j = ∏ a ∈ Finset.univ.filter (fun a : Finset (Fin 5) => j ∈ a), e a)
    (support : ∀ a, a ∉ quadrilateralFactorSets → e a = 1)
    (even : d 0 + d 2 = d 4) (odd : d 1 + d 3 = d 4) :
    e {0} * e {0,1} * e {0,3} + e {2} * e {1,2} * e {2,3} = e {4} * e {1,3,4} ∧
    e {1} * e {0,1} * e {1,2} + e {3} * e {0,3} * e {2,3} = e {4} * e {0,2,4} := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := quadrilateral_factor_products d e reconstruct support
  constructor
  · apply Nat.mul_right_cancel (Nat.mul_pos (ep {0,2,4}) (ep Finset.univ))
    calc
      _ = d 0 + d 2 := by rw [h0,h2]; ring
      _ = d 4 := even
      _ = _ := by rw [h4]; ring
  · apply Nat.mul_right_cancel (Nat.mul_pos (ep {1,3,4}) (ep Finset.univ))
    calc
      _ = d 1 + d 3 := by rw [h1,h3]; ring
      _ = d 4 := odd
      _ = _ := by rw [h4]; ring

end
end NoFourCircle.Arithmetic
