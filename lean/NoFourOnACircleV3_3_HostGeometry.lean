import NoFourOnACircleV3_3_HostSource
import NoFourOnACircleV3_2_FullPattern

/-! # Geometric bad-history estimates survive host restriction

The codegree witnesses, old-site hits and unintended shared-axis events
are monotone in the old matching.  Restricting that matching therefore
cannot increase their probability, and prescribed host pins retain their
exact original inclusion probability.
-/
namespace NoFourCircle.HostGeometry
open RootTestVariance RowConditional JointPattern JointPattern.Grid
open PaperPattern PaperPattern.Rejection Codegree History SharedAxes OldHistoryClipping
noncomputable section
attribute [local instance] Classical.propDecidable
open scoped BigOperators

private theorem active_mono {ι : Type*} [DecidableEq ι] (U : Finset ι) (need : ι → Finset GridPoint)
    {M N : Finset GridPoint} (sub : M ⊆ N) : active U need M ⊆ active U need N := by
  intro i hi
  obtain ⟨u, inc⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨u, inc.trans sub⟩

theorem count_mono (n : ℕ) {M N : Finset GridPoint} (sub : M ⊆ N) (r : ResourcePair) :
    count n M r ≤ count n N r := by
  cases r <;> exact Finset.card_le_card (active_mono _ _ sub)

theorem geomBad_mono (n : ℕ) (res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis)
    (Q : Finset GridPoint) {M N : Finset GridPoint} (sub : M ⊆ N) :
    geomBad n res axes Q M → geomBad n res axes Q N := by
  rintro (⟨r, hr, high⟩ | ⟨q, hq, hm⟩ | ⟨pq, hpq, uv, huv, hu, hv⟩)
  · left
    refine ⟨r, hr, high.trans_le ?_⟩
    exact_mod_cast count_mono n sub r
  · exact Or.inr (Or.inl ⟨q, hq, sub hm⟩)
  · exact Or.inr (Or.inr ⟨pq, hpq, uv, huv, sub hu, sub hv⟩)

private theorem mass_identity (n : ℕ) (L : FiniteLaw GridPoint) (I : List GridPoint)
    (Q : Finset GridPoint) (res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis) :
    mean L (fun o => occurs I o * (if geomBad n res axes Q o.toFinset then 1 else 0)) =
      badMass Finset.univ (prob L) (old L) I.toFinset (fun i => geomBad n res axes Q (old L i)) := by
  rw [←as_mean]
  unfold badMass
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [old]
  by_cases h : geomBad n res axes Q (atom L i).toFinset <;> simp [h, as_event]

/-- The joint mass of a rejected geometric host history and the prescribed
old host pins is at most the corresponding full-square bad-history mass. -/
theorem geometric_mass_le (n : ℕ) (host : Finset GridPoint) (L : FiniteLaw GridPoint)
    (I : List GridPoint) (inside : ∀ p ∈ I, p ∈ host) (Q : Finset GridPoint)
    (res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis) :
    mean (HostSource.restrictLaw host L)
      (fun o => occurs I o * (if geomBad n res axes Q o.toFinset then 1 else 0)) ≤
      badMass Finset.univ (prob L) (old L) I.toFinset (fun i => geomBad n res axes Q (old L i)) := by
  rw [HostSource.mean_restrict, ←mass_identity]
  apply OldHistoryClipping.mean_le
  intro o _
  rw [HostSource.occurs_restrict_of_subset host I o inside]
  have sub : (HostSource.restrictOutcome host o).toFinset ⊆ o.toFinset := by
    simp only [HostSource.restrictOutcome, Finset.toList_toFinset]
    exact Finset.inter_subset_left
  have np : 0 ≤ occurs I o := by unfold occurs; split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ np
  by_cases bad : geomBad n res axes Q (HostSource.restrictOutcome host o).toFinset
  · simp only [if_pos bad, if_pos (geomBad_mono n res axes Q sub bad)]
    rfl
  · simp only [if_neg bad]
    split <;> norm_num

/-- All original finite geometric rejection estimates apply to the actual
host-restricted source, uniformly in the host and without a new counting
assumption. -/
theorem geometric_losses : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (cap : ℕ) (host : Finset GridPoint) (ds : List GridPoint) (L : FiniteLaw GridPoint) (μ eps : ℚ),
    0 ≤ μ → (n : ℚ) * μ ≤ 1 → eps ≤ 1 → SourceLaw L (gridOK n ds) μ eps cap →
    ∀ (res : Finset ResourcePair) (axes : Finset ProbeGraph.Axis) (I : List GridPoint) (Q : Finset GridPoint),
    I.Nodup → (∀ p ∈ I, p ∈ host) → (∀ r ∈ res, admissibleResource n r) →
    I.length ≤ ⌊Real.log (n : ℝ) / 100000⌋₊ → I.length + 80 ≤ cap → Disjoint I.toFinset Q →
    (∀ pq ∈ Q.offDiag, ∀ uv ∈ options n axes pq.1 pq.2, uv.1 ∈ I.toFinset → uv.2 ∉ I.toFinset) →
    mean (HostSource.restrictLaw host L)
      (fun o => occurs I o * (if geomBad n res axes Q o.toFinset then 1 else 0)) ≤
      allowance n res axes I.toFinset Q μ := by
  filter_upwards [PaperPattern.Rejection.geometric_losses] with n geo
  intro cap host ds L μ eps mp nm es source res axes I Q nd inside legal small cut dis pins
  have len := List.toFinset_card_of_nodup nd
  exact (geometric_mass_le n host L I inside Q res axes).trans
    (geo cap ds L μ eps mp nm es source res axes I.toFinset Q legal
      (by simpa only [len] using small) (by simpa only [len] using cut) dis pins)

end
end NoFourCircle.HostGeometry
