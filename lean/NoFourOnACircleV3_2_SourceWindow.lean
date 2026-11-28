import NoFourOnACircleV3_2_GrowingOrder
import NoFourOnACircleV3_2_SquareSourceBudget
import NoFourOnACircleV3_2_CompensationBound

/-! # Absorption of the complete two-root coefficient budget -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter TwoColourPopulation PaperScale PopulationTransfer BandwidthImplementation
open FirstDirections FirstLineGraph
noncomputable section

theorem absorb_source (n k m : ℕ) {H G D : ℝ} (h : 100≤H) (up : H≤G)
    (size : (m:ℝ)≤100*H^2) (dp : 0≤D) (bound : D≤H^520) :
    envelope n H (68+3*k)*
      (18*((k:ℝ)+1)*((4*(m:ℝ)+1)*((68+3*(k:ℝ)+2)^2))^k*(10^9*D)^16) ≤
      (n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log ((G+2)*((k:ℝ)+2))) := by
  let V:=(G+2)*((k:ℝ)+2)
  let t:ℝ:=68+3*(k:ℝ)
  have k0:=Nat.cast_nonneg (α:=ℝ) k
  have hp : 0≤H:=by linarith only [h]
  have Vh : H+2≤V := by dsimp only [V];nlinarith only [up,h,k0,mul_nonneg (by linarith only [h,up] : 0≤G) k0]
  have vh : H≤V:=by linarith only [Vh]
  have vt : t+2≤V := by dsimp [t,V];nlinarith only [h,up,k0,mul_nonneg (by linarith only [h,up] : 0≤G-100) k0]
  have v100:=h.trans vh
  have v1 : 1≤V:=by linarith only [v100]
  have vp := zero_lt_one.trans_le v1
  have vm : (m:ℝ)≤V^3 := size.trans ((mul_le_mul v100 (pow_le_pow_left₀ hp vh 2) (sq_nonneg _) vp.le).trans_eq (pow_succ' _ 2).symm)
  have mult : 4*(m:ℝ)+1≤V^4 := by
    have le:=mul_le_mul_of_nonneg_right (by linarith only [v100] : 5≤V) (pow_nonneg vp.le 3)
    rw [←pow_succ'] at le
    apply le_trans _ le
    have v3 : 1≤V^3 := one_le_pow₀ v1
    linarith only [vm,v3]
  have val : ((4*(m:ℝ)+1)*(t+2)^2)^k≤V^(6*k) := by
    have x:=mul_le_mul mult (pow_le_pow_left₀ (by dsimp [t];positivity) vt 2) (sq_nonneg _) (pow_nonneg vp.le 4)
    rw [←pow_add] at x
    exact (pow_le_pow_left₀ (by positivity) x k).trans_eq (pow_mul ..).symm
  have nd : 10^9*D≤V^525 := by
    have ten : (10:ℝ)^9≤V^5 := (by norm_num : (10:ℝ)^9≤100^5).trans (pow_le_pow_left₀ (by norm_num) v100 _)
    exact (mul_le_mul ten (bound.trans (pow_le_pow_left₀ hp vh 520)) dp (pow_nonneg vp.le 5)).trans_eq (pow_add ..).symm
  have dvd:=(pow_le_pow_left₀ (by positivity) nd 16).trans_eq (pow_mul ..).symm
  have small : 18*((k:ℝ)+1)≤V^2 := (mul_le_mul (show (18:ℝ)≤V by linarith only [v100])
    (show (k:ℝ)+1≤V by dsimp only [t] at vt;linarith only [vt,k0]) (by positivity) vp.le).trans_eq (sq _).symm
  have budget : 18*((k:ℝ)+1)*(((4*(m:ℝ)+1)*(t+2)^2)^k)*(10^9*D)^16≤V^(2+6*k+8400) := by
    apply (mul_le_mul (mul_le_mul small val (by positivity) (sq_nonneg _)) dvd (by positivity) (by positivity)).trans_eq
    rw [←pow_add,←pow_add]
  have pay : V^(2+6*k+8400)=Real.exp ((2+6*(k:ℝ)+8400)*Real.log V) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Real.exp_log vp] using
      (Real.exp_nat_mul (Real.log V) (2+6*k+8400)).symm
  rw [pay] at budget
  have logle:=Real.log_le_log (by dsimp [t];positivity : 0<(H+2)*(t+2)) (mul_le_mul Vh vt (by dsimp [t];positivity) vp.le)
  rw [Real.log_mul vp.ne' vp.ne'] at logle
  have c:=mul_le_mul_of_nonneg_left logle (show 0≤66*(t+1) by dsimp [t];positivity)
  have e:=mul_le_mul_of_nonneg_right (show 66*(t+1)*2+(2+6*(k:ℝ)+8400)≤20000*((k:ℝ)+1) by dsimp [t];linarith only [k0]) (Real.log_nonneg v1)
  have cmp:=mul_le_mul_of_nonneg_left budget (Real.exp_pos (66*(t+1)*Real.log ((H+2)*(t+2)))).le
  rw [←Real.exp_add] at cmp
  unfold envelope
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cmp.trans (Real.exp_le_exp.mpr (by linarith only [c,e]))) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- One small fixed bandwidth absorbs the aggregate error of replacing
every physical inclusion probability at the full two-root cutoff. -/
theorem source_window : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    68+3*truncationOrder n≤R n ∧
    ∀(E : Construction c n) (D : ℝ), 0≤D → D≤(E.H:ℝ)^520 →
    let k:=truncationOrder n
    let m:=model E
    envelope n E.H (68+3*k)*(18*((k:ℝ)+1)*(orderFactor m k:ℝ)^k*(10^9*D)^16)≤(realWidth c n)^(-20:ℝ) := by
  obtain ⟨c,cp,rate⟩:=ExponentialBandwidth.paper_bandwidth 20000 0 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c,cp,?_⟩
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rate 68,lg.eventually_ge_atTop 10000000] with n data big
  let k:=truncationOrder n
  let H:=realWidth c n
  change 1≤k ∧ 68+3*k≤R n ∧ _+_≤H^(-20:ℝ) at data
  have b:=(le_add_of_nonneg_right (by rw [Real.rpow_zero];positivity : 0≤(20000:ℝ)*H^(0:ℝ)*1^k/(k.factorial:ℝ))).trans data.2.2
  refine ⟨data.2.1,?_⟩
  intro E D dp cap
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have h100 : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  let m:=(inventory (R n)).length
  have count : m≤100*(R n)^2 := by simpa [m,inventory] using heavy_rank (R n) E.window.positiveR
  have rs : (m:ℝ)≤100*(E.H:ℝ)^2 := (show (m:ℝ)≤100*(R n:ℝ)^2 by exact_mod_cast count).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) E.bandwidth.1 2) (by norm_num))
  have z:=(absorb_source n k m h100 E.bandwidth.2 rs dp cap).trans b
  dsimp only
  unfold orderFactor
  push_cast
  exact z

end
end NoFourCircle.ThirdLayer.SquareReference
