import NoFourOnACircleV3_2_SharedMomentConstruction

/-! # Power saving for the shared-vacancy terms at every fixed bandwidth -/
namespace NoFourCircle.ThirdLayer.PopulationTransfer
open FirstSource FirstDirections FirstLineGraph SecondGraph PaperScale TwoColourPopulation
open BandwidthImplementation
noncomputable section

theorem width_power {c : ℝ} (cp : 0<c) (k : ℕ) (kp : 0<k) : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ E : Construction c n,(E.H:ℝ)^k≤(n:ℝ)^(1/1000:ℝ) := by
  have kr : 0<(k:ℝ) := by exact_mod_cast kp
  filter_upwards [width_range (mul_pos kr cp)] with n w
  intro E
  have h : (0:ℝ)≤E.H := by exact_mod_cast (show 0≤E.H by linarith only [E.width])
  apply (pow_le_pow_left₀ h E.bandwidth.2 k).trans
  apply le_trans _ w.2
  unfold realWidth
  rw [←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [mul_assoc]

private theorem fixed_power {x y : ℝ} (xp : 0<x) (_yp : 0<y) {k : ℕ} (base : x≤y) :
    Real.exp ((k:ℝ)*Real.log x)≤y^k := by
  rw [Real.exp_nat_mul,Real.exp_log xp]
  exact pow_le_pow_left₀ xp.le base _

private theorem combine_cost {x H G e u p : ℝ} (xp : 1≤x) (hp : 100≤H) (gp : 0≤G) (_ep : 0≤e)
    (gw : G≤100*H^2) (ew : e≤x^(-(1/2):ℝ))
    (pw : H^660≤x^(1/1000:ℝ)) (small : 3≤x^(99/1000:ℝ))
    (v : u≤x^(-(2/5):ℝ)*Real.exp (198*Real.log ((H+2)*4)))
    (s : p≤2*max e (x^(-(2/5):ℝ)*Real.exp (330*Real.log ((H+2)*6)))+
       (24+16*G)*(4*(1+H)^4)^4/x) : u≤x^(-(3/10):ℝ) ∧ p≤x^(-(3/10):ℝ) := by
  have x0 : 0<x := by linarith only [xp]
  have h0 : 0<H := by linarith only [hp]
  have h1 : 1≤H := by linarith only [hp]
  have hsq : (H+2)*6≤H^2 := by nlinarith only [hp,sq_nonneg (H-99)]
  have hsq4 : (H+2)*4≤H^2 := by linarith only [hsq,h0]
  have p6:=fixed_power (k:=330) (show 0<(H+2)*6 by positivity) (sq_pos_of_pos h0) hsq
  have p4:=fixed_power (k:=198) (show 0<(H+2)*4 by positivity) (sq_pos_of_pos h0) hsq4
  norm_num only [Nat.cast_ofNat,←pow_mul] at p4 p6
  have unit : x^(-(2/5):ℝ)*H^660≤x^(-(399/1000):ℝ) := by
    apply (mul_le_mul_of_nonneg_left pw (Real.rpow_nonneg x0.le _)).trans_eq
    rw [←Real.rpow_add x0];norm_num
  have M : 4*(1+H)^4≤H^9 := by
    calc
      _ ≤ H*(H^2)^4 := by
        apply mul_le_mul (by linarith only [hp]) (pow_le_pow_left₀ (by positivity) (by linarith only [hsq,h0]) _) (by positivity) h0.le
      _ = H^9 := by ring
  have G5 : 24+16*G≤H^5 := by
    have cube : (100:ℝ)^3≤H^3 := pow_le_pow_left₀ (by norm_num) hp _
    have sq1:=one_le_pow₀ h1 (n:=2)
    have step:=mul_le_mul_of_nonneg_right cube (sq_nonneg H)
    norm_num only [←pow_add,show (3:ℕ)+2=5 by decide,show (100:ℝ)^3=1000000 by norm_num] at step
    linarith only [gw,sq1,step]
  have geom : (24+16*G)*(4*(1+H)^4)^4≤H^660 := by
    apply (mul_le_mul G5 (pow_le_pow_left₀ (by positivity) M 4) (by positivity) (pow_nonneg h0.le _)).trans
    rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ h1 (by decide)
  have reciprocal : 1/x≤x^(-(2/5):ℝ) := (PaperPattern.reciprocal_rate xp).1
  have geo : (24+16*G)*(4*(1+H)^4)^4/x ≤x^(-(399/1000):ℝ) := by
    rw [div_eq_mul_one_div,mul_comm]
    exact (mul_le_mul reciprocal geom (by positivity) (Real.rpow_nonneg x0.le _)).trans unit
  have first : x^(-(2/5):ℝ)*Real.exp (330*Real.log ((H+2)*6))≤x^(-(399/1000):ℝ) :=
    (mul_le_mul_of_nonneg_left p6 (Real.rpow_nonneg x0.le _)).trans unit
  have e1:=ew.trans (Real.rpow_le_rpow_of_exponent_le xp (by norm_num : (-(1/2):ℝ)≤ -(399/1000)))
  have mx:=max_le e1 first
  have cap : 3*x^(-(399/1000):ℝ)≤x^(-(3/10):ℝ) := by
    apply (mul_le_mul_of_nonneg_right small (Real.rpow_nonneg x0.le _)).trans_eq
    rw [←Real.rpow_add x0];norm_num
  constructor
  · refine v.trans ((mul_le_mul_of_nonneg_left (p4.trans (pow_le_pow_right₀ h1 (by decide))) (Real.rpow_nonneg x0.le _)).trans (unit.trans ?_))
    exact Real.rpow_le_rpow_of_exponent_le xp (by norm_num)
  · exact s.trans ((show 2*max e (x^(-(2/5):ℝ)*Real.exp (330*Real.log ((H+2)*6)))+(24+16*G)*(4*(1+H)^4)^4/x
      ≤3*x^(-(399/1000):ℝ) by linarith only [mx,geo]).trans cap)

/-- Both local comparisons on the physical square have a power saving at
every fixed positive bandwidth constant c. In particular the error is
smaller than H⁻²⁰ on the very same joint experiment. -/
theorem shared_power_saving {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in Filter.atTop,
    ∃ E : Construction c n, PatternLaw E ∧ ∀(i : SecondGraph.Dir (R n)) (a : ℤ),
    let d:=point (direction (R n) i)
    let v:=|(E.population.average (MomentVacancy.vacancy (R n) d a):ℝ)-
      (1-(E.α:ℝ)*(E.β:ℝ)*(MomentVacancy.density n E.H d a:ℝ))|
    let p:=(regularGap (asExperiment E) E.α E.β i a:ℝ)
    max v p≤(n:ℝ)^(-(3/10):ℝ) ∧ (n:ℝ)^(-(3/10):ℝ)≤1/(E.H:ℝ)^20 := by
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have high := ((tendsto_rpow_atTop (by norm_num : 0<(99/1000:ℝ))).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3
  filter_upwards [shared_moment_construction cp,width_power cp 660 (by decide),width_power cp 20 (by decide),
    lg.eventually_ge_atTop 10000000,high] with n ex top660 top20 huge big
  obtain ⟨E,law,α,localBound⟩:=ex
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at huge
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [huge]
  have h100 : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  have hp : 0<(E.H:ℝ) := by linarith only [h100]
  have xn : (1:ℝ)≤n := by exact_mod_cast E.positive
  have xp := zero_lt_one.trans_le xn
  let m := (angleSet n).card
  have mc : m≤100*(R n)^2 := by
    change (inventory (R n)).toFinset.card≤_
    simpa only [inventory,Finset.toList_toFinset] using heavy_rank (R n) E.window.positiveR
  have mc' : (m:ℝ)≤100*(E.H:ℝ)^2 := (show (m:ℝ)≤100*(R n:ℝ)^2 by exact_mod_cast mc).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) E.bandwidth.1 2) (by norm_num))
  have ep : 0≤εn n := zpow_nonneg (Nat.cast_nonneg _) _
  have eu : εn n*E.α^2≤εn n := (mul_le_mul_of_nonneg_left (pow_le_one₀ α.1 α.2) ep).trans_eq (mul_one _)
  have ew:=((Rat.cast_le (K:=ℝ)).mpr eu).trans E.window.relative_error
  have en : (0:ℝ)≤(εn n*E.α^2:ℚ) := by exact_mod_cast mul_nonneg ep (sq_nonneg E.α)
  refine ⟨E,law,?_⟩
  intro i a
  obtain ⟨v,s⟩:=localBound i a
  have sr := s
  simp only [gapAtOrder,Nat.cast_ofNat,W,Rat.cast_pow,Rat.cast_add,Rat.cast_one] at sr
  norm_num only [show (4:ℝ)+1=5 by norm_num,show (4:ℝ)+2=6 by norm_num,show (66:ℝ)*5=330 by norm_num] at sr
  have both := combine_cost xn h100 (Nat.cast_nonneg m) en mc' ew (top660 E) big v sr
  refine ⟨max_le both.1 both.2,?_⟩
  rw [Real.rpow_neg xp.le,one_div]
  apply inv_anti₀ (pow_pos hp _)
  exact (top20 E).trans (Real.rpow_le_rpow_of_exponent_le xn (by norm_num))

end
end NoFourCircle.ThirdLayer.PopulationTransfer
