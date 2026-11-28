import NoFourOnACircleV3_3_HostThirdNoWrap

/-! # Wrapped rank pairs in an arbitrary host

Every ordered rank pair has one physical reflection label, even if the
host has holes.  Summing over geometric labels therefore costs no extra
factor.  The number of wrapped pairs for displacement z is at most |z|.
-/
namespace NoFourCircle.HostThird
open CyclicProjection FractionalClipping
noncomputable section
open scoped BigOperators

/-- Wrapped pairs, still indexed by the surviving ranks. -/
def wrappedPairs (N : ℕ) (z : ℤ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter (fun ij =>
    (ij.1 : ℤ) - ij.2 = wrapShift N z)

private theorem wrapped_boundary {N : ℕ} {z : ℤ} {i j : ℕ}
    (_hi : i < N) (hj : j < N) (eq : (i : ℤ)-j=wrapShift N z) :
    (i : ℤ) + (-z) < 0 ∨ (N : ℤ) ≤ (i : ℤ) + (-z) := by
  unfold wrapShift at eq
  split at eq <;> omega

/-- At most one second endpoint occurs for each boundary rank. -/
theorem wrapped_pairs_bound (N : ℕ) (z : ℤ) (small : z.natAbs ≤ N) :
    (wrappedPairs N z).card ≤ z.natAbs := by
  let boundary := (Finset.range N).filter (fun (i : ℕ) =>
    (i : ℤ) + (-z) < 0 ∨ (N : ℤ) ≤ (i : ℤ) + (-z))
  have maps (ij : ℕ × ℕ) (h : ij ∈ wrappedPairs N z) : ij.1 ∈ boundary := by
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
    exact Finset.mem_filter.mpr ⟨hi, wrapped_boundary (Finset.mem_range.mp hi)
      (Finset.mem_range.mp hj) (Finset.mem_filter.mp h).2⟩
  have injective : Set.InjOn Prod.fst (↑(wrappedPairs N z) : Set (ℕ × ℕ)) := by
    intro ij hij kl hkl same
    have a := (Finset.mem_filter.mp hij).2
    have b := (Finset.mem_filter.mp hkl).2
    apply Prod.ext same
    omega
  have card := Finset.card_le_card_of_injOn (s := wrappedPairs N z) (t := boundary) Prod.fst (by
    intro ij hij; exact maps ij hij) injective
  have size : boundary.card = wrapCount N (-z) := by
    simp only [boundary, wrapCount, List.countP_eq_length_filter]
    rw [←List.toFinset_card_of_nodup ((List.nodup_range (n:=N)).filter _)]
    congr 1
    ext i
    simp
  rw [size, wrap_count N (-z) (by simpa using small), Int.natAbs_neg] at card
  exact card

/-- The physical labels may be completely irregular.  Each pair is
counted once across the full label inventory. -/
theorem wrapped_label_sum (N : ℕ) (z : ℤ) (pos : ℕ → ℤ) (labels : Finset ℤ)
    (covers : ∀ ij ∈ wrappedPairs N z, pos ij.1 + pos ij.2 ∈ labels) :
    ∑ s ∈ labels, ((wrappedPairs N z).filter (fun ij => pos ij.1 + pos ij.2 = s)).card =
      (wrappedPairs N z).card := by
  exact Finset.card_eq_sum_card_fiberwise covers |>.symm

def wrappedMass {Ω : Type} (N : ℕ) (xs : Finset Ω) (w : Ω → ℚ) (shift : Ω → ℤ)
    (pos : ℕ → ℤ) (s : ℤ) : ℚ :=
  (N : ℚ) * ∑ o ∈ xs, w o *
    (((wrappedPairs N (shift o)).filter (fun ij => pos ij.1 + pos ij.2 = s)).card : ℚ)

/-- The total wrapped mass is bounded by N times the expected absolute
displacement, independently of the geometric spacing of the host. -/
theorem wrapped_mass_sum {Ω : Type} (N : ℕ) (xs : Finset Ω) (w : Ω → ℚ)
    (shift : Ω → ℤ) (pos : ℕ → ℤ) (labels : Finset ℤ)
    (nonnegative : ∀ o ∈ xs, 0 ≤ w o)
    (small : ∀ o ∈ xs, (shift o).natAbs ≤ N)
    (covers : ∀ o ∈ xs, ∀ ij ∈ wrappedPairs N (shift o), pos ij.1 + pos ij.2 ∈ labels) :
    (∑ s ∈ labels, wrappedMass N xs w shift pos s) ≤
      (N : ℚ) * ∑ o ∈ xs, w o * ((shift o).natAbs : ℚ) := by
  simp only [wrappedMass, ←Finset.mul_sum]
  rw [Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  apply Finset.sum_le_sum
  intro o ho
  rw [←Finset.mul_sum, ←Nat.cast_sum, wrapped_label_sum N (shift o) pos labels (covers o ho)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wrapped_pairs_bound N (shift o) (small o ho)))
    (nonnegative o ho)

/-- A bounded displacement law gives a coarse total wrap bound. -/
theorem wrapped_mass_coarse {Ω : Type} (N M : ℕ) (xs : Finset Ω) (w : Ω → ℚ)
    (shift : Ω → ℤ) (pos : ℕ → ℤ) (labels : Finset ℤ)
    (nonnegative : ∀ o ∈ xs, 0 ≤ w o) (mass : ∑ o ∈ xs, w o = 1)
    (small : ∀ o ∈ xs, (shift o).natAbs ≤ M) (within : M ≤ N)
    (covers : ∀ o ∈ xs, ∀ ij ∈ wrappedPairs N (shift o), pos ij.1 + pos ij.2 ∈ labels) :
    (∑ s ∈ labels, wrappedMass N xs w shift pos s) ≤ (N:ℚ)*M := by
  have bound := wrapped_mass_sum N xs w shift pos labels nonnegative
    (fun o ho => (small o ho).trans within) covers
  have mean := Finset.sum_le_sum (fun o ho =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (small o ho) : ((shift o).natAbs:ℚ) ≤ M)
      (nonnegative o ho))
  rw [←Finset.sum_mul, mass, one_mul] at mean
  exact bound.trans (mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg N))

def bandWeight (l : ℕ) (_i : ℕ) : ℚ := 1 / width l
def bandShift (l i : ℕ) : ℤ := (i:ℤ)-l

theorem band_mass (l : ℕ) : ∑ i ∈ Finset.range (2*l+1), bandWeight l i = 1 := by
  simp only [bandWeight, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  change width l * (1/width l) = 1
  have hp : width l ≠ 0 := by unfold width; positivity
  field_simp

theorem band_shift_bound (l : ℕ) {i : ℕ} (hi : i ∈ Finset.range (2*l+1)) :
    (bandShift l i).natAbs ≤ l := by
  have h := Finset.mem_range.mp hi
  unfold bandShift
  omega

def singleWrapped (N : ℕ) (H : ℚ) (pos : ℕ → ℤ) (s : ℤ) : ℚ :=
  let l := halfBand N H
  wrappedMass N (Finset.range (2*l+1)) (bandWeight l) (bandShift l) pos s

def doubleWrapped (N : ℕ) (H : ℚ) (pos : ℕ → ℤ) (s : ℤ) : ℚ :=
  let l := halfBand N H
  wrappedMass N (Finset.range (2*l+1) ×ˢ Finset.range (2*l+1))
    (fun ij => bandWeight l ij.1 * bandWeight l ij.2)
    (fun ij => bandShift l ij.1 + bandShift l ij.2) pos s

theorem single_wrapped_sum (N : ℕ) {H : ℚ} (hh : 2 < H) (pos : ℕ → ℤ)
    (labels : Finset ℤ)
    (covers : ∀ i < N, ∀ j < N, pos i + pos j ∈ labels) :
    (∑ s ∈ labels, singleWrapped N H pos s) ≤ (N:ℚ)^2/H := by
  let l := halfBand N H
  have bound := wrapped_mass_coarse N l (Finset.range (2*l+1)) (bandWeight l)
    (bandShift l) pos labels (by intros; unfold bandWeight width; positivity)
    (band_mass l) (fun _ h => band_shift_bound l h)
    (by have := (halfBand_spec N H hh.le).1; dsimp [l]; omega) (by
      intro o _ ij hij
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
      exact covers ij.1 (Finset.mem_range.mp hi) ij.2 (Finset.mem_range.mp hj))
  apply bound.trans
  apply (le_div_iff₀ (by linarith : 0 < H)).mpr
  have spec := mul_le_mul_of_nonneg_left (halfBand_spec N H hh.le).2.1
    (Nat.cast_nonneg N : (0:ℚ) ≤ N)
  dsimp [l] at *
  nlinarith

theorem double_wrapped_sum (N : ℕ) {H : ℚ} (hh : 2 < H) (pos : ℕ → ℤ)
    (labels : Finset ℤ)
    (covers : ∀ i < N, ∀ j < N, pos i + pos j ∈ labels) :
    (∑ s ∈ labels, doubleWrapped N H pos s) ≤ 2*(N:ℚ)^2/H := by
  let l := halfBand N H
  let xs := Finset.range (2*l+1) ×ˢ Finset.range (2*l+1)
  have mass : ∑ ij ∈ xs, bandWeight l ij.1 * bandWeight l ij.2 = 1 := by
    rw [Finset.sum_product]
    simp_rw [←Finset.mul_sum, band_mass, mul_one]
    exact band_mass l
  have small : ∀ ij ∈ xs, (bandShift l ij.1 + bandShift l ij.2).natAbs ≤ 2*l := by
    intro ij hij
    have hi := band_shift_bound l (Finset.mem_product.mp hij).1
    have hj := band_shift_bound l (Finset.mem_product.mp hij).2
    omega
  have bound := wrapped_mass_coarse N (2*l) xs
    (fun ij => bandWeight l ij.1 * bandWeight l ij.2)
    (fun ij => bandShift l ij.1 + bandShift l ij.2) pos labels
    (by intros; unfold bandWeight width; positivity) mass small
    (halfBand_spec N H hh.le).1 (by
      intro o _ ij hij
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
      exact covers ij.1 (Finset.mem_range.mp hi) ij.2 (Finset.mem_range.mp hj))
  apply bound.trans
  apply (le_div_iff₀ (by linarith : 0 < H)).mpr
  have spec := mul_le_mul_of_nonneg_left (halfBand_spec N H hh.le).2.1
    (Nat.cast_nonneg N : (0:ℚ) ≤ N)
  dsimp [l] at *
  push_cast
  nlinarith

end
end NoFourCircle.HostThird
