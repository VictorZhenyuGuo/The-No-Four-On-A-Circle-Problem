import NoFourOnACircleV3_3_ArithmeticSideParameters
import Mathlib.Data.Nat.ModEq

/-! # The positive linear-solution count for HK Lemma 8 -/
namespace NoFourCircle.Arithmetic
noncomputable section

/-- Solutions of a coprime positive linear equation occupy at most one
point per modulus-wide interval in the first coordinate. -/
theorem positive_linear_pair_count (S : Finset (ℕ × ℕ)) (A B N U : ℕ)
    (bp : 0 < B) (cop : A.Coprime B) (equation : ∀ p ∈ S,A*p.1+B*p.2=N)
    (bound : ∀ p ∈ S,p.1≤U) : S.card*B≤U+B := by
  have injective : Set.InjOn (fun p : ℕ × ℕ => p.1/B) (S : Set (ℕ × ℕ)) := by
    intro p hp q hq eq
    have pe := congrArg (Nat.cast : ℕ → ℤ) (equation p hp)
    have qe := congrArg (Nat.cast : ℕ → ℤ) (equation q hq)
    push_cast at pe qe
    have dv : (B:ℤ) ∣ (q.1:ℤ)-p.1 := by
      apply (show IsCoprime (B:ℤ) (A:ℤ) from cop.symm.isCoprime).dvd_of_dvd_mul_left
      refine ⟨(p.2:ℤ)-q.2,?_⟩
      linear_combination qe-pe
    have rem : p.1%B=q.1%B := Nat.modEq_iff_dvd.mpr dv
    dsimp only at eq
    have first : p.1=q.1 := by
      have h := Nat.mod_add_div p.1 B
      rw [rem,eq] at h
      exact h.symm.trans (Nat.mod_add_div q.1 B)
    have second : p.2=q.2 := by
      apply Nat.eq_of_mul_eq_mul_left bp
      have h := equation p hp
      rw [first] at h
      omega
    exact Prod.ext first second
  have count := Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1/B)
    (t:=Finset.range (U/B+1))
    (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bound p hp)))) injective
  rw [Finset.card_range] at count
  have h := Nat.mul_le_mul_right B count
  have r := Nat.div_mul_le_self U B
  nlinarith only [h,r]

end
end NoFourCircle.Arithmetic
