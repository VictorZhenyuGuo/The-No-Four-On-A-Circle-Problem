import NoFourOnACircleV3_3_HostThirdExperiment
import NoFourOnACircleV3_3_HostThirdPaperTrials
import NoFourOnACircleV3_2_ThirdDegreeScale

namespace NoFourCircle.HostThird
open ThirdGraph PaperScale Filter FirstSource RootTestGeometry BandwidthImplementation
noncomputable section
set_option exponentiation.threshold 2048

theorem degree_scales {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,∀(host : Finset GridPoint)(E : HostPopulation.Construction c n host),
    (n:ℝ)^(98/100:ℝ)≤(D₃ n (weightBound E.H) E.σ:ℝ) ∧ (D₃ n (weightBound E.H) E.σ:ℝ)≤2*n := by
  let K:ℝ:=2^513*9^4
  have grow : ∀ᶠ n:ℕ in atTop,K≤(n:ℝ)^(1/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num : 0<(1/100:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  filter_upwards [grow,HostThird.width_power cp 4 (by decide)] with n g w
  intro host E
  let N:ℝ:=n
  have np : 0<N:=by dsimp [N];exact_mod_cast (show 0<n from E.positive)
  have n1 : 1≤N:=by dsimp [N];exact_mod_cast E.positive
  have hp : (2:ℝ)<E.H:=by exact_mod_cast E.width
  have sp : 0≤(E.σ:ℝ):=(Real.rpow_nonneg np.le _).trans E.slack.1
  have su : (E.σ:ℝ)≤1:=by exact_mod_cast E.slack.2.2
  let V:ℝ:=weightBound E.H
  have eq : V=K*(E.H:ℝ)^4:=by dsimp [V,weightBound,K];push_cast;ring
  have low : 1≤V:=by
    rw [eq];apply one_le_mul_of_one_le_of_one_le
    · dsimp [K];norm_num
    · exact one_le_pow₀ (by linarith only [hp])
  have dp : (D₃ n (weightBound E.H) E.σ:ℝ)=(1+(E.σ:ℝ))*N/V:=by
    dsimp [D₃,N,V];push_cast;rfl
  have wbig : V≤N^(11/1000:ℝ):=by
    rw [eq,show (11/1000:ℝ)=1/100+1/1000 by norm_num,Real.rpow_add np]
    exact mul_le_mul g (w host E) (pow_nonneg (le_trans (by norm_num) hp.le) _) (Real.rpow_nonneg np.le _)
  rw [dp]
  constructor
  · apply (le_div_iff₀ (zero_lt_one.trans_le low)).mpr
    calc
      _≤N^(98/100:ℝ)*N^(11/1000:ℝ):=mul_le_mul_of_nonneg_left wbig (Real.rpow_nonneg np.le _)
      _≤N:=by rw [←Real.rpow_add np];apply Real.rpow_le_self_of_one_le n1;norm_num
      _≤_:=by nlinarith only [mul_nonneg sp np.le]
  · apply (div_le_iff₀ (zero_lt_one.trans_le low)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr su) np.le,mul_nonneg (sub_nonneg.mpr low) np.le]

end
end NoFourCircle.HostThird
