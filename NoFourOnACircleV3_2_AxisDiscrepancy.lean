import NoFourOnACircleV3_2_ReferenceCutoff
import NoFourOnACircleV3_2_AxisMomentWindow

/-! # Square-axis second moment reduced to two finite deterministic discrepancies -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale FixedOrder
open FirstSource FirstDirections FirstLineGraph BandwidthImplementation
open scoped BigOperators
noncomputable section

def pinnedCut {c n} (E : Construction c n) (d : Direction) (a : Axis) (k : ℕ) : ℝ :=
  let m:=model E
  let A:=reflectedSupport E a
  let L:=PopulationTransfer.leading n E.α E.β E.H
  (∑e∈A,∑f∈A,(predicted (cutoffPair m n d k e f) L:ℝ))/(n:ℝ)^2

def pinnedNext {c n} (E : Construction c n) (d : Direction) (a : Axis) (k : ℕ) : ℝ :=
  let m:=model E
  let A:=reflectedSupport E a
  let L:=PopulationTransfer.leading n E.α E.β E.H
  (∑e∈A,∑f∈A,(predicted (nextPair m n d k e f) L:ℝ))/(n:ℝ)^2

def independentCut {c n} (E : Construction c n) (d : Direction) (a : Axis) (k : ℕ) : ℝ :=
  (axisFunctional E d a (fun xs=>Bonferroni.alternate xs k):ℚ)

def independentNext {c n} (E : Construction c n) (d : Direction) (a : Axis) (k : ℕ) : ℝ :=
  (axisFunctional E d a (fun xs=>Bonferroni.elementary xs k):ℚ)

theorem source_error {c n} (E : Construction c n) (hh : (100:ℝ)≤E.H) (k : ℕ) :
    envelope n E.H (68+3*k)*((18*((k:ℚ)+1)*(orderFactor (model E) k)^k*(10^9*sourceCap E.H)^16:ℚ):ℝ)≤
    (n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log ((realWidth c n+2)*((k:ℝ)+2))) := by
  let m:=(inventory (R n)).length
  have count : m≤100*(R n)^2 := by simpa [m,inventory] using heavy_rank (R n) E.window.positiveR
  have rs : (m:ℝ)≤100*(E.H:ℝ)^2 := (show (m:ℝ)≤100*(R n:ℝ)^2 by exact_mod_cast count).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) E.bandwidth.1 2) (by norm_num))
  have dh : ((sourceCap E.H:ℚ):ℝ)≤(E.H:ℝ)^520 := by exact_mod_cast sourceCap_bound (H:=E.H) (by exact_mod_cast hh)
  have dp : 0≤((sourceCap E.H:ℚ):ℝ) := by exact_mod_cast (show 0≤sourceCap E.H by unfold sourceCap;positivity [E.width])
  have z:=absorb_source n k m hh E.bandwidth.2 rs dp dh
  unfold orderFactor
  push_cast
  exact z

private theorem ref_error {c n} (E : Construction c n) (hh : (100:ℝ)≤E.H) (k : ℕ) :
    2*((((2*referenceCap E.H)^2*((256:ℚ)^k/k.factorial):ℚ):ℝ))≤
    20000*(realWidth c n)^(1056:ℝ)*256^k/(k.factorial:ℝ) := by
  have hhq : (100:ℚ)≤E.H := by exact_mod_cast hh
  have cap := referenceCap_power (H:=E.H) (by linarith only [hhq])
  have pos : 0≤2*referenceCap E.H := by unfold referenceCap;positivity [E.width]
  have sqcap := pow_le_pow_left₀ pos cap 2
  rw [←pow_mul] at sqcap
  have sqcast : (((2*referenceCap E.H)^2:ℚ):ℝ)≤(E.H:ℝ)^1056 := by exact_mod_cast sqcap
  have hp : (0:ℝ)≤E.H := by linarith only [hh]
  have bound := sqcast.trans (pow_le_pow_left₀ hp E.bandwidth.2 _)
  have cmp:=mul_le_mul (by norm_num : (2:ℝ)≤20000) bound (by exact_mod_cast sq_nonneg (2*referenceCap E.H)) (by norm_num)
  change _≤20000*(realWidth c n)^(1056:ℝ)*256^k/(k.factorial:ℝ)
  rw [show (1056:ℝ)=(1056:ℕ) by norm_num,Real.rpow_natCast]
  have b:=mul_le_mul_of_nonneg_right cmp (by positivity : 0≤(256:ℝ)^k/(k.factorial:ℝ))
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,mul_assoc,mul_div_assoc] using b

theorem combine_discrepancy {M F C D N T e t h : ℝ}
    (phys : |M-C|≤N+e) (formal : |F-D|≤t) (rem : |T|≤t) (total : e+2*t≤h) :
    |M-F|≤|C-D|+|N-T|+h := by
  rw [abs_le] at phys formal rem ⊢
  have cd:=abs_le.mp (le_refl |C-D|)
  have nd:=le_abs_self (N-T)
  constructor <;> linarith only [phys.1,phys.2,formal.1,formal.2,rem.2,total,cd.1,cd.2,nd]

/-- A comparison for a specified construction and cutoff. The two additive
errors use the same physical bandwidth and include the actual full weights. -/
theorem axis_discrepancy_at {c n} (E : Construction c n) (law : PatternLaw E)
    (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (k : ℕ) (rank : 68+3*k≤R n) (hh : (100:ℝ)≤E.H) (d : Direction) (a : Axis) :
    |(axisMoment E a:ℝ)-(formalMoment E d a:ℝ)|≤
      |pinnedCut E d a k-independentCut E d a k|+|pinnedNext E d a k-independentNext E d a k|+
      ((n:ℝ)^(-(2/5):ℝ)*Real.exp (20000*((k:ℝ)+1)*Real.log ((realWidth c n+2)*((k:ℝ)+2)))+
      20000*(realWidth c n)^(1056:ℝ)*256^k/(k.factorial:ℝ)) := by
  have gates a : |1-(model E).occupancy a|≤1:=by have t:=trial a;rw [abs_le];constructor <;> linarith only [t.1,t.2]
  have p:=square_source_replacement E law α β a d k rank
  change |(axisMoment E a:ℝ)-pinnedCut E d a k|≤pinnedNext E d a k+_ at p
  have phys:=p.trans (add_le_add le_rfl (source_error E hh k))
  let B:ℝ:=(((2*referenceCap E.H)^2*((256:ℚ)^k/k.factorial):ℚ):ℝ)
  have formal : |(formalMoment E d a:ℝ)-independentCut E d a k|≤B := by
    unfold independentCut B
    exact_mod_cast reference_truncation E α β gates d a k
  have rem : |independentNext E d a k|≤B := by
    unfold independentNext B
    exact_mod_cast reference_next E α β gates d a k
  exact combine_discrepancy phys formal rem (add_le_add le_rfl (ref_error E hh k))

/-- All normalized stochastic replacement errors and both independent
Bonferroni errors together are bounded by one H^(-20). The terms left on
the right are explicit deterministic sums; this statement needs no assumed
moment comparison. One bandwidth and one sampler work for every axis. -/
theorem paper_axis_discrepancy : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∃E : Construction c n, PatternLaw E ∧ ∀(d : Direction) (a : Axis),
      let k:=truncationOrder n
      |(axisMoment E a:ℝ)-(formalMoment E d a:ℝ)|≤
        |pinnedCut E d a k-independentCut E d a k|+
        |pinnedNext E d a k-independentNext E d a k|+(realWidth c n)^(-20:ℝ) := by
  obtain ⟨c,cp,rate⟩:=ExponentialBandwidth.paper_bandwidth 20000 2000 256 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨c,cp,?_⟩
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [rate 68,paper_square_trials cp,lg.eventually_ge_atTop 10000000] with n data give big
  let k:=truncationOrder n
  let G:=realWidth c n
  change 1≤k ∧ 68+3*k≤R n ∧ _+_≤G^(-20:ℝ) at data
  obtain ⟨E,law,α,β,trial,_⟩:=give
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  refine ⟨E,law,?_⟩
  intro d a
  apply (axis_discrepancy_at E law α β trial k data.2.1 hh d a).trans
  apply add_le_add le_rfl
  have one : 1≤G:=by have u:=E.bandwidth.2;change (E.H:ℝ)≤G at u;linarith only [hh,u]
  have et:=Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1056:ℝ)≤2000)
  apply le_trans _ data.2.2
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left et (by norm_num : (0:ℝ)≤20000)) (by positivity)) (by positivity)

end
end NoFourCircle.ThirdLayer.SquareReference
