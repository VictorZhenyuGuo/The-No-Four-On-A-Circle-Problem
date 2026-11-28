import NoFourOnACircleV3_3_DiagonalHost
import NoFourOnACircleV3_3_DiagonalCardinality

namespace NoFourCircle.DiagonalOverview
open scoped BigOperators
open Filter Real TwoColourPopulation ThirdLayer.PopulationTransfer
open ThirdLayer.HostGenericTransfer BandwidthImplementation
noncomputable section
set_option maxHeartbeats 1800000

def universalError (n : ℕ) : ℝ :=
  8^198*(n:ℝ)^(-(3/10):ℝ)+(n:ℝ)^(-(1/2):ℝ)+(n:ℝ)^(-(1:ℝ))+
    19*(n:ℝ)^(-(1/100000):ℝ)

theorem universal_error_tends : Tendsto universalError atTop (nhds 0) := by
  have power (a : ℝ) (ap : 0<a) : Tendsto (fun n : ℕ=>(n:ℝ)^(-a)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop ap).comp tendsto_natCast_atTop_atTop
  unfold universalError
  simpa only [mul_zero,add_zero,add_assoc] using
    (((power (3/10) (by norm_num)).const_mul (8^198)).add
      (power (1/2) (by norm_num))).add
        ((power 1 (by norm_num)).add ((power (1/100000) (by norm_num)).const_mul 19))

theorem envelope_two_power (n : ℕ) (H : ℝ) (hh : 2≤H) :
    envelope n H 2≤8^198*(n:ℝ)^(-(2/5):ℝ)*H^198 := by
  have xp : 0<(H+2)*4:=by linarith only [hh]
  have ex : exp (198*log ((H+2)*4))=((H+2)*4)^198:=by
    have h:=Real.rpow_natCast ((H+2)*4) 198
    rw [Real.rpow_def_of_pos xp] at h
    simpa only [mul_comm] using h
  unfold envelope
  norm_num only [Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num,show (2:ℝ)+2=4 by norm_num,
    show (66:ℝ)*3=198 by norm_num]
  rw [ex]
  have bound : (H+2)*4≤8*H:=by linarith only [hh]
  have pw:=pow_le_pow_left₀ xp.le bound 198
  have mul:=mul_le_mul_of_nonneg_left pw (Real.rpow_nonneg (Nat.cast_nonneg n) (-(2/5)))
  simpa only [mul_pow] using (mul.trans_eq (by ring))

theorem near_product (g a b : ℝ) (gp : 0≤g) (small : g≤1/32)
    (ha : 1-12*g≤a ∧ a≤1-2*g) (hb : 1-16*g≤b ∧ b≤1-2*g) :
    (0≤a ∧ a≤1) ∧ (0≤b ∧ b≤1) ∧ (2/3)*(1-a*b)≤19*g := by
  have aa : 0≤a ∧ a≤1:=by constructor <;> linarith only [ha.1,ha.2,gp,small]
  have bb : 0≤b ∧ b≤1:=by constructor <;> linarith only [hb.1,hb.2,gp,small]
  have product:=mul_nonneg (sub_nonneg.mpr aa.2) (sub_nonneg.mpr bb.2)
  exact ⟨aa,bb,by nlinarith only [product,ha.1,hb.1,gp]⟩

theorem error_majorant {n : ℕ} (hn : 1≤n) (X H a b : ℝ)
    (hh : 2≤H) (hx : H≤X) (_xp : 0≤X) (power : X^198≤(n:ℝ)^(1/10:ℝ))
    (half : X≤(n:ℝ)^(1/2:ℝ))
    (near : (2/3)*(1-a*b)≤19*(n:ℝ)^(-(1/100000):ℝ)) :
    envelope n H 2+H/n+1/(3*(n:ℝ)^2)+(2/3)*(1-a*b)≤universalError n := by
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have n1 : (1:ℝ)≤n:=by exact_mod_cast hn
  have bound:=envelope_two_power n H hh
  have one : envelope n H 2≤8^198*(n:ℝ)^(-(3/10):ℝ) := by
    have pw: H^198≤(n:ℝ)^(1/10:ℝ):=(pow_le_pow_left₀ (by linarith only [hh]) hx 198).trans power
    have st:=mul_le_mul_of_nonneg_left pw (show (0:ℝ)≤8^198*(n:ℝ)^(-(2/5):ℝ) by positivity)
    have eq : 8^198*(n:ℝ)^(-(2/5):ℝ)*(n:ℝ)^(1/10:ℝ)=8^198*(n:ℝ)^(-(3/10):ℝ) := by
      rw [mul_assoc,←Real.rpow_add np]
      norm_num
    exact bound.trans (st.trans_eq eq)
  have two : H/n≤(n:ℝ)^(-(1/2):ℝ) := by
    calc
      H/n≤(n:ℝ)^(1/2:ℝ)/n:=div_le_div_of_nonneg_right (hx.trans half) np.le
      _=(n:ℝ)^(1/2:ℝ)/(n:ℝ)^(1:ℝ):=by rw [Real.rpow_one]
      _=(n:ℝ)^(-(1/2):ℝ):=by rw [←Real.rpow_sub np];norm_num
  have three : 1/(3*(n:ℝ)^2)≤(n:ℝ)^(-(1:ℝ)) := by
    rw [Real.rpow_neg np.le,Real.rpow_one,←one_div]
    apply one_div_le_one_div_of_le np
    nlinarith only [n1,sq_nonneg ((n:ℝ)-1)]
  dsimp [universalError]
  linarith only [one,two,three,near]

theorem eventual_geometry {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,1≤n ∧ 2≤PaperScale.R n ∧ 0≤H n ∧
      (H n)^198≤(n:ℝ)^(1/10:ℝ) ∧ H n≤(n:ℝ)^(1/2:ℝ) ∧
      (n:ℝ)^(-(1/100000):ℝ)≤1/32 := by
  have logs : ∀ᶠ n : ℕ in atTop,300000≤log (n:ℝ):=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 300000
  have small : ∀ᶠ n : ℕ in atTop,(n:ℝ)^(-(1/100000):ℝ)≤1/32 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/100000)).comp tendsto_natCast_atTop_atTop).eventually_le_const (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ),logs,allowed.positive,
    allowed.power_bound 198 (1/10) (by norm_num),allowed.subpower (1/2) (by norm_num),small]
    with n hn lg hp pw half sm
  refine ⟨hn,?_,hp.le,pw,half,sm⟩
  unfold PaperScale.R
  apply Nat.le_floor
  linarith only [lg]

/-- Uniformly over the actual square source at every prescribed admissible
bandwidth. All error terms tend to zero, independently of the sampled source. -/
theorem square_diagonal_mean {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H)
    (ε : ℝ) (ep : 0<ε) : ∀ᶠ n : ℕ in atTop,
    ∀c (E : Construction c n),PatternLaw E→ThirdLayer.SquareReference.NearUnit E→
      (E.H:ℝ)≤H n→|(expectedOld E:ℝ)/n-2/3|≤ε := by
  filter_upwards [eventual_geometry allowed,universal_error_tends.eventually_le_const ep]
    with n geo small
  intro c E law near width
  have np:=near_product ((n:ℝ)^(-(1/100000):ℝ)) E.α E.β (by positivity) geo.2.2.2.2.2 near.1 near.2
  have finite:=expected_old_bound E law geo.2.1 (by exact_mod_cast np.1) (by exact_mod_cast np.2.1)
  exact finite.trans ((error_majorant geo.1 (H n) E.H E.α E.β
    (by exact_mod_cast E.width.le) width geo.2.2.1 geo.2.2.2.1 geo.2.2.2.2.1 np.2.2).trans small)

/-- The same conclusion for the distinct full-square host sampler, including
the actual H=log n construction used in the sharp lower bound. -/
theorem host_diagonal_mean {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H)
    (ε : ℝ) (ep : 0<ε) : ∀ᶠ n : ℕ in atTop,
    ∀c (E : HostPopulation.Construction c n (squareHost n)),HostPopulation.PatternLaw E→HostThird.NearUnit E→
      (E.H:ℝ)≤H n→|(hostExpectedOld E:ℝ)/n-2/3|≤ε := by
  filter_upwards [eventual_geometry allowed,universal_error_tends.eventually_le_const ep]
    with n geo small
  intro c E law near width
  have np:=near_product ((n:ℝ)^(-(1/100000):ℝ)) E.α E.β (by positivity) geo.2.2.2.2.2 near.1 near.2
  have finite:=host_expected_old_bound E law geo.2.1 (by exact_mod_cast np.1) (by exact_mod_cast np.2.1)
  exact finite.trans ((error_majorant geo.1 (H n) E.H E.α E.β
    (by exact_mod_cast E.width.le) width geo.2.2.1 geo.2.2.2.1 geo.2.2.2.2.1 np.2.2).trans small)

/-- One actual law is chosen before every tolerance; the finite error tends
to zero and the prescribed real bandwidth is realized by its exact floors. -/
theorem prescribed_diagonal_source {H : ℕ→ℝ} (allowed : PrescribedBandwidth.Admissible H) :
    ∀ᶠ n : ℕ in atTop,∃c : ℝ,0<c ∧ realWidth c n=H n ∧
      ∃E : HostPopulation.Construction c n (squareHost n),
        HostThird.NearUnit E ∧ HostPopulation.PatternLaw E ∧ (E.H:ℝ)≤H n ∧
        (∀N≤n,CyclicProjection.halfBand N E.H=⌊(N:ℝ)/(H n)⌋₊) ∧
        |(hostExpectedOld E:ℝ)/n-2/3|≤universalError n := by
  filter_upwards [PrescribedBandwidth.prescribed_moment_transfer H allowed,eventual_geometry allowed]
    with n src geo
  obtain ⟨c,cp,width,choose⟩:=src
  have positive : 0<(HostAxisMass.allowed n (squareHost n)).length:=by
    rw [square_allowed,show (squarePoints n).length=n*n from length_rectanglePoints n n]
    exact Nat.mul_pos geo.1 geo.1
  obtain ⟨E,near,law,_,_,_,_,wide,floors,_⟩:=choose (squareHost n) positive
  refine ⟨c,cp,width,E,near,law,wide,floors,?_⟩
  have np:=near_product ((n:ℝ)^(-(1/100000):ℝ)) E.α E.β (by positivity) geo.2.2.2.2.2 near.1 near.2
  exact (host_expected_old_bound E law geo.2.1 (by exact_mod_cast np.1) (by exact_mod_cast np.2.1)).trans
    (error_majorant geo.1 (H n) E.H E.α E.β (by exact_mod_cast E.width.le)
      wide geo.2.2.1 geo.2.2.2.1 geo.2.2.2.2.1 np.2.2)

theorem logarithmic_diagonal_source :
    ∀ᶠ n : ℕ in atTop,∃c : ℝ,0<c ∧ realWidth c n=log (n:ℝ) ∧
      ∃E : HostPopulation.Construction c n (squareHost n),
        HostThird.NearUnit E ∧ HostPopulation.PatternLaw E ∧ (E.H:ℝ)≤log (n:ℝ) ∧
        (∀N≤n,CyclicProjection.halfBand N E.H=⌊(N:ℝ)/log (n:ℝ)⌋₊) ∧
        |(hostExpectedOld E:ℝ)/n-2/3|≤universalError n :=
  prescribed_diagonal_source PrescribedBandwidth.logarithmic_admissible

end
end NoFourCircle.DiagonalOverview
