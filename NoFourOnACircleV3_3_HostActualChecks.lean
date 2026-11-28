import NoFourOnACircleV3_3_HostFullPattern
import NoFourOnACircleV3_3_HostRegionalSampler
import NoFourOnACircleV3_3_HostSamplerWeights
import NoFourOnACircleV3_3_HostClippingProbability

/-! # The real host sampler satisfies the finite pattern checker -/
namespace NoFourCircle.HostActualChecks
open FirstLineGraph FirstSource SecondGraph FiniteTypedHypergraph NibbleProcess PaperScale SecondMatching
open RootTestVariance RootTestGeometry RowConditional PaperPattern PaperPattern.Rejection JointPattern.Grid
open OldHistoryClipping
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Every obligation here is an estimate for an actual already-defined
sampler event.  The preceding host modules provide the clipping and
geometric probability estimates; no finite-pattern conclusion is assumed. -/
theorem actual_sampler_bounds {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (L : Law) (I : List GridPoint) (Q : List (Site n)) (H σ η κ G : ℚ) (hh : 2 < H)
    (lo : (n : ℝ)^(98/100 : ℝ) ≤ (D₂ n H σ : ℝ)) (hi : (D₂ n H σ : ℝ) ≤ 2 * n)
    (support : ∀ o ∈ L.outcomes, gridOK n (dirs (R n)) o = true ∧ o.toFinset ⊆ host)
    (nd : Q.Nodup) (ne : Q ≠ []) (size : Q.length ≤ (B n)^10001)
    (okQ : gridOK n (dirs (R n)) (Q.map label) = true) (ip : 0 < inclusion L I)
    (failure : ∀ o ∈ (conditionalLaw L I ip).outcomes, HostSecondSampler.failMass host (oldSites n o) H σ hh ≤ η)
    (clip : mean (conditionalLaw L I ip)
      (fun o => if HostClippingFamilies.clippedAt host (oldSites n o) H σ Q then 1 else 0) ≤ κ)
    (geo : mean L (fun o => occurs I o * (if geomBad n
      (Pools.resources (SecondGeometry.directions (R n)) (R n) n)
      (Pools.axes (SecondGeometry.directions (R n)) (R n) n) (Q.map label).toFinset o.toFinset then 1 else 0)) ≤ G) :
    HostFullPattern.SamplerBounds L I (Q.map label) n host H (W H) (secondScale n H σ)
      (NibbleScale.scale (B n) (-51000)) η (κ + G / inclusion L I) ip
      (fun o => HostRegionalSampler.commonGood host (oldSites n o) H σ Q)
      (fun o => HostSecondSampler.actualProb win hn host (oldSites n o) H σ hh lo hi Q) := by
  let bad := fun o : List GridPoint => geomBad n
    (Pools.resources (SecondGeometry.directions (R n)) (R n) n)
    (Pools.axes (SecondGeometry.directions (R n)) (R n) n) (Q.map label).toFinset o.toFinset
  let M := conditionalLaw L I ip
  have g : mean M (fun o => if bad o then 1 else 0) ≤ G / inclusion L I := by
    apply (le_div_iff₀ ip).mpr
    rw [mul_comm, ←OldHistoryClipping.restrict_mean L I _ ip]
    exact geo
  have board (o) (ho : o ∈ M.outcomes) : compatible n (SecondGeometry.directions (R n)) o.toFinset :=
    (as_ok n _ o).mpr (support o (List.mem_filter.mp ho).1).1
  have image (o) (ho : o ∈ M.outcomes) : (oldSites n o).image label = o.toFinset :=
    old_sites_image o (fun x hx => List.mem_toFinset.mp ((board o ho).1 (List.mem_toFinset.mpr hx)))
  refine ⟨?_, ?_⟩
  · have bound := OldHistoryClipping.mean_le M
      (fun o => if HostRegionalSampler.commonGood host (oldSites n o) H σ Q then (0 : ℚ) else 1)
      (fun o => (if HostClippingFamilies.clippedAt host (oldSites n o) H σ Q then 1 else 0) +
        (if bad o then 1 else 0)) (by
        intro o ho
        cases y : HostRegionalSampler.commonGood host (oldSites n o) H σ Q with
        | true => simp only [y, if_true]; split <;> split <;> norm_num
        | false =>
          have covered := HostRegionalSampler.covered_at hn host (oldSites n o) H σ Q nd ((as_ok n _ _).mpr okQ) y
          rw [image o ho] at covered
          rcases covered with clipped | geometry
          · simp only [y, clipped, Bool.false_eq_true, if_false, if_true]
            split <;> norm_num
          · have yes : bad o := geometry
            simp only [y, yes, Bool.false_eq_true, if_false, if_true]
            split <;> norm_num)
    rw [mean_plus] at bound
    exact bound.trans (add_le_add clip g)
  · intro o ho
    have conditional := HostRegionalSampler.conditional_for_checks win hn host (oldSites n o) H σ η hh lo hi Q
      nd ne size (failure o ho)
    have same := HostSamplerWeights.weights_raw host (oldSites n o) o (image o ho)
      (support o (List.mem_filter.mp ho).1).2 (SecondGeometry.directions (R n)) (board o ho)
      (fun e => List.mem_toFinset.mpr (dirs_special win.positiveR e)) H Q
    simpa only [same, List.length_map] using conditional

end
end NoFourCircle.HostActualChecks
