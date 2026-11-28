import NoFourOnACircleV3_3_PrescribedBandwidthMoments
import NoFourOnACircleV3_3_HostGenericComparisonBridge
import NoFourOnACircleV3_3_LogarithmicBandwidth

/-! All comparison windows used by the actual third sampler at H=log n.
The selected source remains fixed when the cutoff order changes. -/
namespace NoFourCircle.PrescribedBandwidth
open Filter Real PaperScale BandwidthImplementation FirstSource
open ThirdLayer.HostGenericTransfer ThirdLayer.HostMergedRootLines ThirdLayer.SquareReference
open TwoColourPopulation
open ThirdLayer.PopulationTransfer
noncomputable section
set_option maxHeartbeats 1000000

theorem logarithm_le_width {c : ℝ} (cp : 0<c) :
    ∀ᶠ n : ℕ in atTop,log (n:ℝ)≤realWidth c n := by
  have logs := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 10000000000
  filter_upwards [width_range (show 0<c/2 by positivity),logs] with n width large
  change 10000000000≤log (n:ℝ) at large
  have rank : 100000≤R n := by
    apply Nat.le_floor
    change (100000:ℝ)≤log (n:ℝ)/100000
    linarith only [large]
  have r : (100000:ℝ)≤R n := by exact_mod_cast rank
  have floor := Nat.lt_floor_add_one (log (n:ℝ)/100000)
  change log (n:ℝ)/100000<(R n:ℝ)+1 at floor
  calc
    log (n:ℝ)≤((R n:ℝ)+2)^2 := by nlinarith only [floor,r,sq_nonneg ((R n:ℝ)-100000)]
    _≤(realWidth (c/2) n)^2 := pow_le_pow_left₀ (by positivity) width.1 2
    _=realWidth c n := by
      unfold realWidth
      rw [sq,←Real.exp_add]
      congr 1
      ring

theorem one_root_monotone (n k : ℕ) {c d : ℝ}
    (bound : realWidth c n≤realWidth d n) : oneRootError c n k≤oneRootError d n k := by
  have positive : 0<realWidth c n := Real.exp_pos _
  unfold oneRootError singleSourceBound refTailBound
  gcongr

/-- The legacy fixed-square-root cutoff window is also realized at the
logarithmic bandwidth, so its later finite-geometry lemmas remain applicable. -/
theorem logarithmic_paper_window : ∀ᶠ n : ℕ in atTop,
    ∀{c host} (E : HostPopulation.Construction c n host),realWidth c n=log (n:ℝ) →
      Window E → MomentPaperWindow E := by
  obtain ⟨d,dp,rate⟩:=ExponentialBandwidth.paper_bandwidth 20001 2001 256 (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [rate 68,logarithm_le_width dp] with n data larger
  intro c host E eq w
  have low : 1≤realWidth c n := by linarith only [w.width,E.bandwidth.2]
  have le : realWidth c n≤realWidth d n := by simpa only [eq] using larger
  have reserve := one_root_reserve d n (truncationOrder n) (low.trans le) data.2.2
  have last : (realWidth d n)^(-21:ℝ)≤(realWidth c n)^(-21:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) le (by norm_num)
  have small := (one_root_monotone n (truncationOrder n) le).trans (reserve.trans last)
  exact ⟨w.first,w.second,w.trial,w.width,w.small,
    small.trans (Real.rpow_le_rpow_of_exponent_le low (by norm_num : (-21:ℝ)≤-20)),small⟩

/-- The explicit logarithmic ceiling cutoff yields the comparison required
by the actual third matching, on the same physical law. -/
theorem logarithmic_physical_comparison : ∀ᶠ n : ℕ in atTop,
    ∀{c host} (E : HostPopulation.Construction c n host),realWidth c n=log (n:ℝ) →
      (∀k,PhysicalMoments E (momentError n (log (n:ℝ)) k)) →
      HostThird.physicalComparison E := by
  filter_upwards [LogarithmicBandwidth.paper_logarithmic_bound 20001 2000 256
    (by norm_num) (by norm_num) (by norm_num) 20 (by norm_num) 68] with n bound
  intro c host E eq moments
  have small : momentError n (log (n:ℝ)) ⌈log (log (n:ℝ))⌉₊≤(log (n:ℝ))^(-20:ℝ) := bound.2.2
  apply (moments ⌈log (log (n:ℝ))⌉₊).comparison
  apply small.trans
  simpa only [eq] using tolerance_bound E

end
end NoFourCircle.PrescribedBandwidth
