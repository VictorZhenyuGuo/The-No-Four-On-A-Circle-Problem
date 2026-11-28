import NoFourOnACircleV3_3_HostThirdTrials
import NoFourOnACircleV3_3_HostTwoLayerTheorem

/-! # Simultaneous actual host sources and valid third-layer vacancy trials -/
namespace NoFourCircle.HostThird
open Filter FirstSource FirstDirections RootTestGeometry RootTestVariance
open PaperScale BandwidthImplementation HostTransfer
noncomputable section

theorem width_power {c : ℝ} (cp : 0<c) (k : ℕ) (kp : 0<k) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (host : Finset GridPoint) (E : HostPopulation.Construction c n host),(E.H:ℝ)^k≤(n:ℝ)^(1/1000:ℝ) := by
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  filter_upwards [width_range (mul_pos kr cp)] with n w
  intro host E
  have h : (0:ℝ)≤E.H := by exact_mod_cast (show 0≤E.H by linarith only [E.width])
  apply (pow_le_pow_left₀ h E.bandwidth.2 k).trans
  apply le_trans _ w.2
  unfold realWidth
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [mul_assoc]

def NearUnit {c n host} (E : HostPopulation.Construction c n host) : Prop :=
  (1-12*(n:ℝ)^(-(1/100000):ℝ)≤(E.α:ℝ) ∧ (E.α:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ)) ∧
  (1-16*(n:ℝ)^(-(1/100000):ℝ)≤(E.β:ℝ) ∧ (E.β:ℝ)≤1-2*(n:ℝ)^(-(1/100000):ℝ))

theorem paper_host_trials {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∀host : Finset GridPoint, ∃ E : HostPopulation.Construction c n host,
      NearUnit E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧
      (0≤E.α ∧ E.α≤1) ∧ (0≤E.β ∧ E.β≤1) ∧
      (∀a,0≤(modelData E).occupancy a ∧ (modelData E).occupancy a≤1) := by
  have grow {a : ℝ} (ha : 0<a) (b : ℝ) := ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop b
  filter_upwards [HostPopulation.host_two_layer_theorem cp,width_power cp 1 (by decide),
    grow (by norm_num : 0<(1/100000:ℝ)) 32,grow (by norm_num : 0<(9/10:ℝ)) 4] with n data H1 big four
  intro host
  obtain ⟨E,aw,bw,_,_,law⟩:=data host
  have np : (1:ℝ)≤n:=by exact_mod_cast E.positive
  have nn:=zero_lt_one.trans_le np
  let u:=(n:ℝ)^(-(1/100000):ℝ)
  have u0 : 0≤u:=Real.rpow_nonneg nn.le _
  have upper : u≤1/32 := by
    dsimp [u];rw [Real.rpow_neg nn.le];simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<32) big
  have ai : 0≤E.α ∧ E.α≤1 := by
    have a : 0≤(E.α:ℝ) ∧ (E.α:ℝ)≤1:=by constructor <;> linarith only [aw.1,aw.2,upper,u0]
    exact_mod_cast a
  have bi : 0≤E.β ∧ E.β≤1 := by
    have b : 0≤(E.β:ℝ) ∧ (E.β:ℝ)≤1:=by constructor <;> linarith only [bw.1,bw.2,upper,u0]
    exact_mod_cast b
  have ht : 0≤(E.H:ℝ):=by exact_mod_cast (show 0≤E.H by linarith only [E.width])
  have low : 4*(E.H:ℝ)≤(n:ℝ)*u := by
    have a : (E.H:ℝ)≤(n:ℝ)^(1/1000:ℝ) :=by simpa only [pow_one] using H1 host E
    calc
      _ ≤ (n:ℝ)^(9/10:ℝ)*(n:ℝ)^(1/1000:ℝ) := mul_le_mul four a ht (Real.rpow_nonneg nn.le _)
      _ = (n:ℝ)^((9/10:ℝ)+1/1000) := (Real.rpow_add nn ..).symm
      _ ≤ (n:ℝ)^((1:ℝ)+ -(1/100000:ℝ)) :=Real.rpow_le_rpow_of_exponent_le np (by norm_num)
      _ = (n:ℝ)*u :=by rw [Real.rpow_add nn,Real.rpow_one]
  have apos : (0:ℝ)<(E.α:ℝ) := by linarith only [aw.1,upper]
  have mpos : 0<E.μ := by
    have z : (0:ℚ)<(n:ℚ)*E.μ := by exact_mod_cast apos
    exact pos_of_mul_pos_right z (Nat.cast_nonneg _)
  exact ⟨E,⟨aw,bw⟩,law,mpos,ai,bi,
    table_probability (modelData E) E.window E.positive E.width ai bi u0 aw.2 low⟩

end
end NoFourCircle.HostThird
