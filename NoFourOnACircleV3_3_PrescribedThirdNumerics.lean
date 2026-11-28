import NoFourOnACircleV3_3_PrescribedBandwidthAsymptotics
import NoFourOnACircleV3_3_HostThirdDegreeScale
import NoFourOnACircleV3_3_HostThirdRates
import NoFourOnACircleV3_3_HostRealZeroRate
import NoFourOnACircleV3_3_HostAsymmetricBudget

/-! Scalar degree, clipping, and deletion windows for any prescribed admissible bandwidth. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter Real PaperScale BandwidthImplementation ThirdGraph RootTestGeometry
open ThirdLayer.HostMergedRootLines TwoColourPopulation FirstSource
noncomputable section
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

theorem actual_power {H : ℕ→ℝ} (ad : Admissible H) (d : ℕ) (a : ℝ) (ap : 0<a) :
    ∀ᶠ n : ℕ in atTop, ∀{c host} (E : HostPopulation.Construction c n host),
    realWidth c n=H n → (E.H:ℝ)^d≤(n:ℝ)^a := by
  filter_upwards [ad.power_bound d a ap] with n cap
  intro c host E eq
  have hp : (0:ℝ)≤E.H := by exact_mod_cast (show (0:ℚ)≤E.H by linarith only [E.width])
  exact (pow_le_pow_left₀ hp (E.bandwidth.2.trans_eq eq) d).trans cap

theorem third_degree_scales {H : ℕ→ℝ} (ad : Admissible H) : ∀ᶠ n : ℕ in atTop,∀{c host} (E : HostPopulation.Construction c n host), realWidth c n=H n →
    (n:ℝ)^(98/100:ℝ)≤(D₃ n (HostThird.weightBound E.H) E.σ:ℝ) ∧ (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)≤2*n := by
  let K:ℝ:=2^513*9^4
  have grow : ∀ᶠ n:ℕ in atTop,K≤(n:ℝ)^(1/100:ℝ):=
    ((tendsto_rpow_atTop (by norm_num : 0<(1/100:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  filter_upwards [grow,actual_power ad 4 (1/1000) (by norm_num)] with n g w
  intro c host E eqH
  let N:ℝ:=n
  have np : 0<N:=by dsimp [N];exact_mod_cast (show 0<n from E.positive)
  have n1 : 1≤N:=by dsimp [N];exact_mod_cast E.positive
  have hp : (2:ℝ)<E.H:=by exact_mod_cast E.width
  have sp : 0≤(E.σ:ℝ):=(Real.rpow_nonneg np.le _).trans E.slack.1
  have su : (E.σ:ℝ)≤1:=by exact_mod_cast E.slack.2.2
  let V:ℝ:=HostThird.weightBound E.H
  have eq : V=K*(E.H:ℝ)^4:=by dsimp [V,HostThird.weightBound,K];push_cast;ring
  have low : 1≤V:=by
    rw [eq];apply one_le_mul_of_one_le_of_one_le
    · dsimp [K];norm_num
    · exact one_le_pow₀ (by linarith only [hp])
  have dp : (D₃ n (HostThird.weightBound E.H) E.σ:ℝ)=(1+(E.σ:ℝ))*N/V:=by
    dsimp [D₃,N,V];push_cast;rfl
  have wbig : V≤N^(11/1000:ℝ):=by
    rw [eq,show (11/1000:ℝ)=1/100+1/1000 by norm_num,Real.rpow_add np]
    exact mul_le_mul g (w E eqH) (pow_nonneg (le_trans (by norm_num) hp.le) _) (Real.rpow_nonneg np.le _)
  rw [dp]
  constructor
  · apply (le_div_iff₀ (zero_lt_one.trans_le low)).mpr
    calc
      _≤N^(98/100:ℝ)*N^(11/1000:ℝ):=mul_le_mul_of_nonneg_left wbig (Real.rpow_nonneg np.le _)
      _≤N:=by rw [←Real.rpow_add np];apply Real.rpow_le_self_of_one_le n1;norm_num
      _≤_:=by nlinarith only [mul_nonneg sp np.le]
  · apply (div_le_iff₀ (zero_lt_one.trans_le low)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr su) np.le,mul_nonneg (sub_nonneg.mpr low) np.le]


theorem power_room {H : ℕ→ℝ} (ad : Admissible H) : ∀ᶠ n : ℕ in atTop,
    ∀{c host} (E : HostPopulation.Construction c n host), realWidth c n=H n →E.H^2600≤(n:ℚ) := by
  filter_upwards [actual_power ad 2600 (1/1000) (by norm_num)] with n bound
  intro c host E eqH
  have n1 : (1:ℝ)≤n:=by exact_mod_cast E.positive
  have h:=(bound E eqH).trans (Real.rpow_le_self_of_one_le n1 (by norm_num : (1/1000:ℝ)≤1))
  exact_mod_cast h

theorem seventh {H : ℕ→ℝ} (ad : Admissible H) : ∀ᶠ n : ℕ in atTop,
    ∀{c host} (E : HostPopulation.Construction c n host), realWidth c n=H n →E.H^7≤(B n:ℚ) := by
  have grow := (tendsto_rpow_atTop (show (0:ℝ)<1/200000 by norm_num)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [actual_power ad 1400 (1/1000) (by norm_num),grow.eventually_ge_atTop 2] with n bound large
  intro c host E eqH
  have hn : (0:ℝ)≤n:=Nat.cast_nonneg n
  let t:=(n:ℝ)^(1/200000:ℝ)
  have t0 : 0≤t:=Real.rpow_nonneg hn _
  have hp : 0≤(E.H:ℝ):=by exact_mod_cast (show 0≤E.H by linarith only [E.width])
  have power : ((E.H:ℝ)^7)^200≤t^200 := by
    rw [←pow_mul]
    have eq : t^200=(n:ℝ)^(1/1000:ℝ) := by
      dsimp only [t]
      rw [←Real.rpow_natCast,←Real.rpow_mul hn]
      norm_num
    rw [eq]
    exact bound E eqH
  have leH : (E.H:ℝ)^7≤t := (pow_le_pow_iff_left₀ (pow_nonneg hp _) t0 (by decide : 200≠0)).mp power
  have tt : t^2=x n := by
    dsimp only [t,x]
    rw [←Real.rpow_natCast,←Real.rpow_mul hn]
    norm_num
  change 2≤t at large
  have b:=E.window.upper
  rw [←tt] at b
  have le:t≤(B n:ℝ):=by nlinarith only [b,mul_nonneg t0 (sub_nonneg.mpr large)]
  exact_mod_cast leH.trans le


theorem omissions {H : ℕ→ℝ} (ad : Admissible H) : ∀ᶠ n : ℕ in atTop,∀{c host} (E : HostPopulation.Construction c n host), realWidth c n=H n →
    (100:ℝ)≤E.H → 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ):=by
  have grow:=((tendsto_rpow_atTop (by norm_num : 0<(999/1000:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 10
  filter_upwards [ad.power_bound 2621 (1/1000) (by norm_num),grow] with n wid large
  intro c host E eqH hh
  let G:=realWidth c n
  have n0 : (0:ℝ)<n:=by exact_mod_cast E.positive
  have g0 : 0<G:=by have h:=hh.trans E.bandwidth.2;dsimp [G];linarith only [h]
  have all : G^2621≤(n:ℝ)^(1/1000:ℝ) := by simpa only [G,eqH] using wid
  have price:=(mul_le_mul large all (pow_nonneg g0.le 2621) (Real.rpow_nonneg n0.le _))
  change 10*G^2621≤(n:ℝ)^(999/1000:ℝ)*(n:ℝ)^(1/1000:ℝ) at price
  rw [←Real.rpow_add n0] at price
  norm_num at price
  rw [show (-21:ℝ)=-(21:ℕ) by norm_num,Real.rpow_neg g0.le,Real.rpow_natCast]
  apply (div_le_iff₀ n0).mpr
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ (pow_pos g0 21)).mpr
  calc
    10*(E.H:ℝ)^2600*G^21≤10*G^2600*G^21:=by gcongr;exact E.bandwidth.2
    _ = 10*G^2621:=by rw [mul_assoc,←pow_add]
    _ ≤ _:=price


end
end NoFourCircle.PrescribedBandwidth
