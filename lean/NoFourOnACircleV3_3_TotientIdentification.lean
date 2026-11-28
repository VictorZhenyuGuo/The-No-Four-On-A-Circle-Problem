import NoFourOnACircleV3_3_PaperConstants
import Mathlib.Data.Nat.Totient

namespace NoFourCircle.TotientQuantitative
open Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem internal_totient (n : ℕ) : TotientTail.totient n=Nat.totient n := by
  by_cases hn : n=1
  · subst n; rfl
  have nd : (CollinearShell.reduced n).Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : (CollinearShell.reduced n).toFinset=(Finset.range n).filter (fun k=>n.Coprime k) := by
    ext k
    simp only [List.mem_toFinset,CollinearShell.reduced,List.mem_filter,List.mem_range',
      beq_iff_eq,Finset.mem_filter,Finset.mem_range,Nat.Coprime,Nat.gcd_comm k n]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩; exact ⟨by omega,c⟩
    · rintro ⟨a,b⟩
      have kp : 0<k := by
        by_contra h
        have z:k=0:=by omega
        rw [z,Nat.gcd_zero_right] at b
        exact hn b
      have np : 0<n := by omega
      exact ⟨⟨k-1,by omega,by omega⟩,b⟩
  rw [TotientTail.totient,if_neg hn,←List.toFinset_card_of_nodup nd,eq]
  rfl

/-- The sum is over positive integers at most n, including phi(1)=1. -/
def summatory (n : ℕ) : ℝ := ∑k∈Finset.Icc 1 n,(Nat.totient k:ℝ)

theorem summatory_cast (n : ℕ) :
    (TotientTail.summatory (fun k=>(TotientTail.totient k:ℚ)) n:ℝ)=summatory n := by
  induction n with
  | zero => simp [summatory,TotientTail.summatory,CollinearShell.overHeights]
  | succ n ih =>
    rw [summatory,Finset.sum_Icc_succ_top (by omega)]
    simp only [TotientTail.summatory,CollinearShell.overHeights,Rat.cast_add,Nat.zero_add]
    change (TotientTail.summatory (fun k=>(TotientTail.totient k:ℚ)) n:ℝ)+_= _
    rw [ih]
    simp [internal_totient,summatory]

/-- Identification with the already checked coprime-pair density. -/
theorem summatory_density :
    Tendsto (fun n : ℕ=>summatory n/(n:ℝ)^2) atTop (𝓝 (3/Real.pi^2)) := by
  have diff : Tendsto (fun n : ℕ=>summatory n/(n:ℝ)^2-(TotientTail.coefficient n:ℝ)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨δ,dp,small⟩ := exists_rat_btwn ep
    have dq : (0:ℚ)<δ := by exact_mod_cast dp
    obtain ⟨N,bound⟩ := GcdDensity.summatory_of_basel ClassicalConstants.classical_basel δ dq
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have nn : N≤n := (le_max_left _ _).trans hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have :=(le_max_right N 1).trans hn;omega)
    have sqp := pow_pos np 2
    obtain ⟨lo,hi⟩ := bound n nn n nn
    have lo' := (Rat.cast_le (K:=ℝ)).mpr lo
    have hi' := (Rat.cast_le (K:=ℝ)).mpr hi
    push_cast at lo' hi'
    rw [summatory_cast] at lo' hi'
    have eq : summatory n/(n:ℝ)^2-(TotientTail.coefficient n:ℝ)=
        (summatory n-(TotientTail.coefficient n:ℝ)*(n:ℝ)^2)/(n:ℝ)^2 := by field_simp
    have estimate : |summatory n/(n:ℝ)^2-(TotientTail.coefficient n:ℝ)|≤δ := by
      rw [eq,abs_div,abs_of_pos sqp]
      apply (div_le_iff₀ sqp).mpr
      rw [abs_le]
      exact ⟨by linarith only [lo'],hi'⟩
    simpa only [Real.dist_eq,sub_zero] using estimate.trans_lt small
  have coefficient : Tendsto (fun n=>(TotientTail.coefficient n:ℝ)) atTop (𝓝 (3/Real.pi^2)) := by
    simpa [TotientTail.coefficient] using
      (tendsto_const_nhds (x:=(3:ℝ))).div (PaperConstants.piPartial_tendsto.pow 2)
        (pow_ne_zero 2 Real.pi_ne_zero)
  have result := diff.add coefficient
  simpa only [sub_add_cancel,zero_add] using result

end
end NoFourCircle.TotientQuantitative
