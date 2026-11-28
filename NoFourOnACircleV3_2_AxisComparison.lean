import NoFourOnACircleV3_2_SparseAxis
import NoFourOnACircleV3_2_SquareReferenceWeights

/-! # The two-root comparison after removing both exceptional root families -/
namespace NoFourCircle.ThirdLayer.SquareReference
open Filter AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale SecondGraph
open FirstSource FirstDirections FirstLineGraph BandwidthImplementation
open scoped BigOperators
noncomputable section
set_option exponentiation.threshold 12000
set_option maxRecDepth 8000

def formalMoment {c n} (E : Construction c n) (d : Direction) (a : Axis) :=
  (1-(model E).occupancy a)*((model E).axisReference d a)^2

def formalRetained {c n} (E : Construction c n) (d : Direction) (a : Axis) :=
  let m:=model E
  retained (angleSet n) (reflectedPairs (grid n) (aligned d) a)
    (fun e f=>(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f)/(n:ℚ)^4

private theorem size_pay {c n} (E : Construction c n) (hh : 100≤E.H) : 1+((angleSet n).card:ℚ)≤E.H^530 := by
  have rr : (R n:ℚ)≤E.H:=by exact_mod_cast E.bandwidth.1
  have calcN : (angleSet n).card≤100*(R n)^2:=by simpa [angleSet,inventory] using heavy_rank (R n) E.window.positiveR
  have a:= (show ((angleSet n).card:ℚ)≤100*(R n:ℚ)^2 by exact_mod_cast calcN).trans
    (mul_le_mul hh (pow_le_pow_left₀ (Nat.cast_nonneg _) rr 2) (sq_nonneg _) (by linarith only [hh]))
  have h1 : (1:ℚ)≤E.H:=by linarith
  have b:=mul_le_mul_of_nonneg_right (by linarith : (2:ℚ)≤E.H) (pow_nonneg (zero_le_one.trans h1) 3)
  rw [←pow_succ'] at a b
  change ((angleSet n).card:ℚ)≤E.H^3 at a
  change 2*E.H^3≤E.H^4 at b
  apply (show 1+((angleSet n).card:ℚ)≤E.H^4 by linarith only [a,b,one_le_pow₀ h1 (n:=3)]).trans
  exact pow_le_pow_right₀ h1 (by decide)

theorem formal_exception_loss {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1)
    (β : 0≤E.β ∧ E.β≤1) (trial : ∀a,0≤(model E).occupancy a ∧ (model E).occupancy a≤1)
    (hh : 100≤E.H) (d : Direction) (a : Axis) : |formalMoment E d a-formalRetained E d a|≤5*E.H^1590/(n:ℚ) := by
  let m:=model E
  let A:=reflectedPairs (grid n) (aligned d) a
  let U:=E.H^530
  have gate v : |1-m.occupancy v|≤1:=by have h:=trial v;rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have nz (v) (hv : v∈angleSet n) : v≠(0,0) := by
    have fw:= (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_toFinset.mp hv))).2.1
    rintro rfl;simp [FirstDirections.forward] at fw
  have wcap e (he : e∈A) : |referenceWeight m d e|≤U:=
    (square_referenceWeight E α β gate d e ((mem_pairs ..).mp he).1).trans ((referenceCap_power (by linarith only [hh] : 9≤E.H)).trans (pow_le_pow_right₀ (by linarith only [hh]) (by decide : 528≤530)))
  unfold formalMoment formalRetained
  rw [reference_second (model E) n d a (grid n).nodup_toList (Finset.toList_toFinset _)]
  apply (scaled_omit _ _ _ _ (by positivity)).trans
  exact (reference_losses m d a (angleSet n) nz n E.positive U (size_pay E hh) (gate a) wcap).trans_eq (by dsimp [U];rw [←pow_mul])

theorem strong_size {c n} (E : Construction c n) (nn : 1≤(n:ℝ))
    (pw : (E.H:ℝ)^2600≤(n:ℝ)^(1/1000:ℝ)) (grow : 5≤(n:ℝ)^(99/1000:ℝ)) :
    ((5*E.H^2600/(n:ℚ):ℚ):ℝ)≤(n:ℝ)^(-(9/10):ℝ) := by
  have np:=zero_lt_one.trans_le nn
  push_cast
  apply (div_le_iff₀ np).mpr
  have h0 : 0≤(E.H:ℝ) := by exact_mod_cast (show 0≤E.H by linarith only [E.width])
  have z:=mul_le_mul grow pw (pow_nonneg h0 2600) (Real.rpow_nonneg np.le _)
  rw [←Real.rpow_add np] at z
  convert z using 1
  conv_lhs => rhs;rw [←Real.rpow_one (n:ℝ)]
  rw [←Real.rpow_add np];norm_num

/-- A uniform, unconditional comparison with the discrepancy of regular
root pairs. Both diagonal losses are accounted for on the same physical
population, with the same single shared vacancy in the reference term. -/
theorem paper_regular_reduction {c : ℝ} (cp : 0<c) : ∀ᶠ n : ℕ in atTop,
    ∃E : Construction c n,PatternLaw E ∧ ∀d a,
    ((|(axisMoment E a-formalMoment E d a)-(physicalRetained E a-formalRetained E d a)|:ℚ):ℝ)
    ≤2*(n:ℝ)^(-(9/10):ℝ) := by
  have grow:=((tendsto_rpow_atTop (by norm_num : 0<(99/1000:ℝ))).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 5
  have lg:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [paper_square_trials cp,width_power cp 2600 (by decide),grow,lg.eventually_ge_atTop 10000000] with n data pw gain big
  obtain ⟨E,law,α,β,trial,loss⟩:=data
  have r100 : 100≤R n := by
    apply Nat.le_floor
    change 10000000≤Real.log (n:ℝ) at big
    change (100:ℝ)≤Real.log (n:ℝ)/100000
    linarith only [big]
  have hh : (100:ℝ)≤E.H := (show (100:ℝ)≤R n by exact_mod_cast r100).trans E.bandwidth.1
  have hh' : 100≤E.H:=by exact_mod_cast hh
  have h1 : (1:ℚ)≤E.H:=by linarith only [hh']
  have boost : 5*E.H^1590/(n:ℚ)≤5*E.H^2600/n := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by decide : 1590≤2600)) (by norm_num)) (Nat.cast_nonneg _)
  have cost:=strong_size E (by exact_mod_cast E.positive) (pw E) gain
  refine ⟨E,law,?_⟩
  intro d a
  have f:=((Rat.cast_le (K:=ℝ)).mpr ((formal_exception_loss E α β trial hh' d a).trans boost)).trans cost
  have p:=((Rat.cast_le (K:=ℝ)).mpr (retained_loss E a)).trans (loss a)
  rw [show (axisMoment E a-formalMoment E d a)-(physicalRetained E a-formalRetained E d a)=
    (axisMoment E a-physicalRetained E a)-(formalMoment E d a-formalRetained E d a) by ring]
  have z:= (Rat.cast_le (K:=ℝ)).mpr (abs_sub (axisMoment E a-physicalRetained E a) (formalMoment E d a-formalRetained E d a))
  rw [Rat.cast_add] at z
  linarith only [z,f,p]

end
end NoFourCircle.ThirdLayer.SquareReference
