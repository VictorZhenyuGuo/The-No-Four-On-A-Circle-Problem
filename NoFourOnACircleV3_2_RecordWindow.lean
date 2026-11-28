import NoFourOnACircleV3_2_GrowingOrder
import NoFourOnACircleV3_2_VacancyBudget

/-! # Complete-record and vacancy errors at the increasing cutoff -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open Filter TwoColourPopulation PaperScale BandwidthImplementation
noncomputable section

/-- The regular line choices and the entire inclusion-exclusion over
vacant axes can be summed at the original square-root cutoff. -/
theorem record_window : ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop,
    68+3*truncationOrder n≤R n ∧
    ∀(H : ℝ) (t m q : ℕ),100≤H → H≤realWidth c n →
      t≤68+3*truncationOrder n → 2*m+q≤68+3*truncationOrder n →
      3*(2:ℝ)^q*4^m*envelope n H t≤(realWidth c n)^(-20:ℝ) := by
  obtain ⟨c,cp,rate⟩:=ExponentialBandwidth.paper_bandwidth 9200 0 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c,cp,?_⟩
  filter_upwards [rate 68] with n decay
  let k:=truncationOrder n
  let H₀:=realWidth c n
  change 1≤k ∧ 68+3*k≤R n ∧ _+_≤H₀^(-20:ℝ) at decay
  refine ⟨decay.2.1,?_⟩
  intro H t m q hh lift dim budget
  change t≤68+3*k at dim
  change 2*m+q≤68+3*k at budget
  let V:=(H₀+2)*((k:ℝ)+2)
  have k0:=Nat.cast_nonneg (α:=ℝ) k
  have dr : (t:ℝ)≤68+3*(k:ℝ) := by exact_mod_cast dim
  have vlarge : (t:ℝ)+2≤V := by
    dsimp [V];nlinarith only [dr,hh,lift,k0,mul_nonneg (by linarith only [lift,hh] : 0≤H₀-100) k0]
  have v2 : 2≤V := by linarith only [vlarge,Nat.cast_nonneg (α:=ℝ) t]
  have vp : 0<V := by linarith only [v2]
  have v1 : 1≤V := by linarith only [v2]
  have hv : H+2≤V := by
    dsimp only [V];nlinarith only [lift,hh,k0,mul_nonneg (by linarith only [lift,hh] : 0≤H₀) k0]
  have logs:=Real.log_le_log (by positivity : 0<(H+2)*((t:ℝ)+2))
    (mul_le_mul hv vlarge (by positivity) vp.le)
  rw [Real.log_mul vp.ne' vp.ne'] at logs
  have logn:=Real.log_nonneg v1
  have z:=(le_add_of_nonneg_right (by rw [Real.rpow_zero];positivity :
    0≤(9200:ℝ)*H₀^(0:ℝ)*1^k/(k.factorial:ℝ))).trans decay.2.2
  have ec:=mul_le_mul_of_nonneg_left logs (show 0≤66*((t:ℝ)+1) by positivity)
  have er:=mul_le_mul_of_nonneg_right (show 2*(66*((t:ℝ)+1))+75*((k:ℝ)+1)≤9200*((k:ℝ)+1) by
    linarith only [dr,k0]) logn
  have pay : 3*(2:ℝ)^q*4^m≤V^(75*(k+1)) := by
    calc
      _ ≤ (2:ℝ)^(2+q+2*m) := by
        rw [pow_add,pow_add,pow_mul]
        norm_num
      _ ≤ V^(2+q+2*m) := pow_le_pow_left₀ (by norm_num) v2 _
      _ ≤ _ := pow_le_pow_right₀ v1 (by omega)
  have exactPow : V^(75*(k+1))=Real.exp (75*((k:ℝ)+1)*Real.log V) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Real.exp_log vp] using
      (Real.exp_nat_mul (Real.log V) (75*(k+1))).symm
  rw [exactPow] at pay
  have joint := mul_le_mul pay (le_refl (Real.exp (66*((t:ℝ)+1)*Real.log ((H+2)*((t:ℝ)+2)))))
    (Real.exp_pos _).le (Real.exp_pos _).le
  rw [←Real.exp_add] at joint
  have total:= joint.trans (Real.exp_le_exp.mpr (show _≤9200*((k:ℝ)+1)*Real.log V by linarith only [ec,er]))
  unfold envelope
  apply le_trans _ z
  calc
    _ = (n:ℝ)^(-(2/5):ℝ)*(3*(2:ℝ)^q*4^m*Real.exp (66*((t:ℝ)+1)*Real.log ((H+2)*((t:ℝ)+2)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left total (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end
end NoFourCircle.ThirdLayer.PopulationTransfer
