import NoFourOnACircleV3_3_HostClippingFamilies
import NoFourOnACircleV3_2_ClippingProbability

/-! # Explicit clipping probability for the actual host second sampler -/
namespace NoFourCircle.HostClippingProbability
open FirstLineGraph FirstDirections FirstSource RootTestGeometry RootTestVariance RowConditional
open JointPattern.Grid OldHistoryClipping SecondMatching PaperScale PaperPattern SecondGraph
open HostTests HostClipping HostClippingFamilies
noncomputable section
attribute [local instance] Classical.propDecidable

private theorem short_join {ρ : Type} [DecidableEq ρ] (I J : List ρ) (nd : I.Nodup)
    (j : J = [] ∨ ∃ x, J = [x]) : (joinSupports I J).Nodup ∧ (joinSupports I J).length ≤ I.length + 1 := by
  rcases j with rfl | ⟨x,rfl⟩
  · simp [joinSupports, nd]
  · by_cases h : x ∈ I <;> simp [joinSupports, nd, h, List.nodup_append]
    intro a ha eq
    exact h (eq ▸ ha)

private theorem probes_short {n host heavy H} (g : HostClipping.Resources n host heavy H)
    (t : List GridPoint × Test H) (ht : t ∈ g.probes) : t.1 = [] ∨ ∃ x, t.1 = [x] := by
  cases g with
  | fixed s =>
    obtain rfl : t = ([],s) := by simpa [HostClipping.Resources.probes] using ht
    exact Or.inl rfl
  | partners p d hd s =>
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact Or.inr ⟨u,rfl⟩

/-- The cost depends only on the test kind; masking changes none of its
numerical degree-five coefficients. -/
theorem cost_bound {H : ℚ} (test : Test H) (n : ℕ) (dirs J : List GridPoint) (μ eps : ℚ)
    (hn : 1 ≤ n) (hh : 0 ≤ H) (hm : 0 ≤ μ) (he : 0 ≤ eps ∧ 2 * eps ≤ 1)
    (small : (n : ℚ) * μ ≤ 1) (nz : ∀ d ∈ dirs, d.x ≠ 0 ∨ d.y ≠ 0) :
    test.cost n dirs J μ eps ≤ varianceBudget n dirs.length J.length eps H := by
  cases test with
  | line base d frame own bounded =>
    exact (GridTest.line (H := H) base d frame none).cost_bound n dirs J μ eps hn hh hm he small nz
  | axis d c frame own bounded =>
    exact (GridTest.axis d c frame own bounded).cost_bound n dirs J μ eps hn hh hm he small nz

/-- The actual conditional probability of losing any prescribed host site
to clipping satisfies the original explicit clippingCost. -/
theorem actual_clipping_probability {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (L : Law) (I : List GridPoint) (Q : List (Site n)) (iHost : ∀ p ∈ I, p ∈ host)
    (qHost : ∀ q ∈ Q, label q ∈ host) (H μ eps σ gap : ℚ) (cut : ℕ) (hh : 2 < H)
    (hm : 0 ≤ μ ∧ μ ≤ 1) (he : 0 ≤ eps ∧ 2 * eps ≤ 1) (nm : (n : ℚ) * μ ≤ 1)
    (small : μ * H ≤ 1) (gp : 0 < gap) (nd : I.Nodup) (size : I.length + 11 ≤ cut)
    (ip : 0 < inclusion L I) (support : ∀ o ∈ L.outcomes, gridOK n (dirs (R n)) o = true)
    (source : SourceLaw L (gridOK n (dirs (R n))) μ eps cut)
    (dummy : ∀ i : Dir (R n), W H ≤ (1 + σ) * coeff (R n) (slot 1 i) * n)
    (slack : ∀ i : Role (R n), centerError (dirs (R n)) H + gap ≤ σ * (coeff (R n) i * n)) :
    mean (conditionalLaw (HostSource.restrictLaw host L) I
      (by rw [HostSource.inclusion_restrict_of_subset host L I iHost]; exact ip))
      (fun o => if HostClippingFamilies.clippedAt host (oldSites n o) H σ Q then 1 else 0) ≤
        clippingCost n (R n) Q.length I.length H eps gap := by
  let ds := dirs (R n)
  let fs := HostClippingFamilies.groups win.positiveR host H hh Q
  let V := varianceBudget n ds.length (I.length + 1) eps H
  let M := HostSource.restrictLaw host L
  have ipM : 0 < inclusion M I := by
    rw [HostSource.inclusion_restrict_of_subset host L I iHost]; exact ip
  have h0 : 0 ≤ H := by linarith
  have vpos : 0 ≤ V := by
    dsimp only [V, varianceBudget]
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg he.1 (sq_nonneg _)) (Nat.cast_nonneg _))
  have budget (g : HostClipping.Resources n host ds H) (t) (ht : t ∈ g.probes) :
      t.2.cost n ds (joinSupports I t.1) μ eps ≤ V := by
    apply (cost_bound t.2 n ds _ μ eps hn h0 hm.1 he nm dirs_nonzero).trans
    have len := (short_join I t.1 nd (probes_short g t ht)).2
    have le : ((joinSupports I t.1).length : ℚ) ≤ ((I.length + 1 : ℕ) : ℚ) := by exact_mod_cast len
    dsimp only [V, varianceBudget]
    gcongr
    exact add_nonneg (mul_nonneg he.1 (sq_nonneg _)) (Nat.cast_nonneg _)
  have bound := host_many_resources n host ds I fs L cut hn hh hm he nm dirs_nonzero support source iHost ip
    (fun a _ t ht => (short_join I t.1 nd (probes_short a t ht)).1)
    (fun a _ t ht => by have := (short_join I t.1 nd (probes_short a t ht)).2; omega)
    gap V gp vpos (fun a _ t ht => budget a t ht)
  have cmp := OldHistoryClipping.mean_le (conditionalLaw M I ipM)
    (fun o => if HostClippingFamilies.clippedAt host (oldSites n o) H σ Q then (1 : ℚ) else 0)
    (fun o => if fs.any (fun a => a.trips μ gap o) then 1 else 0) (by
      intro o ho
      have old := (List.mem_filter.mp ho).1
      obtain ⟨full, fullmem, eq⟩ := HostSource.restrict_support old
      have ok : gridOK n ds o = true := HostSource.gridOK_mono (support full fullmem) (by
        intro p hp
        rw [eq] at hp
        exact ((HostSource.mem_restrictOutcome host full p).mp hp).1)
      have legal := (as_ok n ds o).mpr ok
      have image := old_sites_image o (fun x hx => List.mem_toFinset.mp (legal.1 (List.mem_toFinset.mpr hx)))
      have inside : o.toFinset ⊆ host := fun p hp => HostSource.support_in_host old p (List.mem_toFinset.mp hp)
      by_cases yes : HostClippingFamilies.clippedAt host (oldSites n o) H σ Q = true
      · have trip := HostClippingFamilies.clipping_covered win hn host _ o image inside legal Q qHost H μ σ gap hh
          hm.1 nm small dummy slack yes
        change (if HostClippingFamilies.clippedAt host (oldSites n o) H σ Q then (1 : ℚ) else 0) ≤
          (if (HostClippingFamilies.groups win.positiveR host H hh Q).any _ then 1 else 0)
        rw [if_pos yes, if_pos trip]
      · dsimp only
        rw [if_neg yes]
        split <;> norm_num)
  simpa only [fs, HostClippingFamilies.count_groups, clippingCost, V, ds] using cmp.trans bound

end
end NoFourCircle.HostClippingProbability
