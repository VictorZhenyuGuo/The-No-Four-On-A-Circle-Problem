import NoFourOnACircleV3_3_HostThreeLayerTheorem
import NoFourOnACircleV3_3_HostFiniteDeletion
import NoFourOnACircleV3_3_HostLeadingTerm

/-! # The unconditional arbitrary-host theorem

All moment, sampler, fine spread and arithmetic estimates are proved for the
same actual host population before the finite alteration is applied.
-/
namespace NoFourCircle.HostTheorem
open Filter PaperScale ThirdLayer.HostMergedRootLines
noncomputable section

def lossCoefficient : ℚ:=30001+HostDeletion.deleteCap

theorem lossCoefficient_nonnegative : 0≤lossCoefficient := by
  unfold lossCoefficient
  linarith only [HostDeletion.scalar_caps.2.2]

theorem host_rank_rate : ∀ᶠ n : ℕ in atTop,∀B : List GridPoint,B.Sublist (squarePoints n)→
    (denseNumerator n B.length:ℝ)/(2*n)-(lossCoefficient:ℝ)*n/(R n:ℝ)≤(hostMaximum B:ℝ) := by
  obtain ⟨c,cp,all⟩:=HostThird.paper_predeletion_rank
  filter_upwards [all,HostDeletion.eventual_deletion cp,eventual_omissions cp,
    HostThird.paper_power_room cp,SquareDeletion.rank_twenty] with n source deletion omissions room rank
  intro B sub
  by_cases empty : B.length=0
  · have k0 : (0:ℝ)≤lossCoefficient:=by exact_mod_cast lossCoefficient_nonnegative
    have num : denseNumerator n B.length=0:=by simp [denseNumerator,empty]
    rw [num,Nat.cast_zero,zero_div,zero_sub]
    exact (neg_nonpos.mpr (by positivity)).trans (Nat.cast_nonneg _)
  have inside : ∀p∈B.toFinset,p∈squarePoints n:=fun p hp=>sub.subset (List.mem_toFinset.mp hp)
  have nd : B.Nodup:=(gridRows_nodup n 0 n).sublist sub
  have allowed : 0<(HostAxisMass.allowed n B.toFinset).length:=by
    rw [HostAxisMass.allowed_length n B.toFinset inside,List.toFinset_card_of_nodup nd]
    omega
  obtain ⟨E,mw,w,ds,_,law,_,_,_,_,size⟩:=source B.toFinset inside allowed
  have cost:=deletion E mw w ds law rank (omissions B.toFinset E mw.width) (room B.toFinset E)
  have score:=HostDeletion.actual_host_score E w ds B sub rfl
  rw [←dense_leading_term B sub E w.density] at size
  have total : (denseNumerator n B.length:ℚ)/(2*n)-lossCoefficient*n/(R n:ℚ)≤(hostMaximum B:ℚ):=by
    calc
      _ = ((denseNumerator n B.length:ℚ)/(2*n)-30000*n/(R n:ℚ))-
          (HostDeletion.deleteCap+1)*n/(R n:ℚ):=by unfold lossCoefficient;ring
      _ ≤ _ := (sub_le_sub size cost).trans score
  have lifted:=(Rat.cast_le (K:=ℝ)).mpr total
  push_cast at lifted
  exact lifted

/-- The previously external arbitrary-host input is now a closed theorem. -/
theorem dense_host_input : DenseHostInput :=
  dense_input_of_rank_rate (by exact_mod_cast lossCoefficient_nonnegative) host_rank_rate

/-- Proposition 8.1, with the literal density and natural logarithm. -/
theorem host_rate : ∃C : ℝ,0<C ∧ ∃N : ℕ,∀n≥N,∀B : List GridPoint,B.Sublist (squarePoints n)→
    let ρ:=(B.length:ℝ)/(n:ℝ)^2
    min (3*ρ) (1+3*ρ/2)*(n:ℝ)-C*n/Real.log n≤(hostMaximum B:ℝ) := by
  obtain ⟨C,cp,N,rate⟩:=real_rate_of_rank_rate (by exact_mod_cast lossCoefficient_nonnegative) host_rank_rate
  refine ⟨C,cp,max N 1,?_⟩
  intro n hn B sub
  have np : 0<n:=by have h:1≤n:=(le_max_right N 1).trans hn;omega
  have h:=rate n ((le_max_left N 1).trans hn) B sub
  rw [denseNumerator_real_leading n B.length np] at h
  exact h

end
end NoFourCircle.HostTheorem
