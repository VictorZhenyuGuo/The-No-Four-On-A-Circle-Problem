import NoFourOnACircleV3_3_HostPopulation
import NoFourOnACircleV3_3_HostActualChecks
import NoFourOnACircleV3_3_HostTail
import NoFourOnACircleV3_2_SamplerScalars
import NoFourOnACircleV3_2_FinitePattern

/-! # The actual finite two-layer host law with all rejection inputs proved -/
namespace NoFourCircle.HostFinitePattern
open FirstLineGraph FirstDirections FirstSource SecondGraph SecondGeometry FiniteTypedHypergraph
open PaperScale RootTestVariance RootTestGeometry RowConditional JointPattern.Grid PaperPattern PaperPattern.Rejection
open OldHistoryClipping TwoColourPopulation
noncomputable section
attribute [local instance] Classical.propDecidable
set_option exponentiation.threshold 12000
set_option maxHeartbeats 1200000

/-- The square first-source theorem supplies the only source assumption.
Every host averaging, clipping, codegree, thinning and sampler step is
proved for the actual host-restricted two-layer population. -/
theorem finite_pattern : ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint) (L : Law) (μ H σ : ℚ)
      (hh : 2 < H) (_ml : 0 < μ) (_nm : (n : ℚ) * μ ≤ 1) (_s1 : σ ≤ 1)
      (_sl : (n : ℝ)^(-(1/20) : ℝ) ≤ (σ : ℝ))
      (dl : (n : ℝ)^(98/100 : ℝ) ≤ (D₂ n H σ : ℝ)) (du : (D₂ n H σ : ℝ) ≤ 2 * n),
    SourceLaw L (gridOK n (dirs (R n))) μ (εn n) ((B n)^10001) →
    (∀ o ∈ L.outcomes, gridOK n (dirs (R n)) o = true) →
    ∀ (I : List GridPoint) (Q : List (Site n)), I.Nodup → Q.Nodup → Q ≠ [] →
    gridOK n (dirs (R n)) I = true → gridOK n (dirs (R n)) (Q.map label) = true →
    (∀ p ∈ I, p ∈ host) → (∀ q ∈ Q, label q ∈ host) →
    (∀ p ∈ Q.map label, p ∉ I) → I.length + Q.length ≤ R n →
    distinctChords n (directions (R n)) I.toFinset (Q.map label).toFinset →
    let M := HostSource.restrictLaw host L
    let Y := Q.map label
    let S := secondScale n H σ
    let T := μ^I.length * HostAverage.kernels n host H I Y
    let k := clippingCost n (R n) Q.length I.length H (εn n) (gapAt n σ)
    let res := Pools.resources (directions (R n)) (R n) n
    let axes := Pools.axes (directions (R n)) (R n) n
    let δ := k + allowance n res axes I.toFinset Y.toFinset μ / inclusion M I
    let obs := (HostPopulation.joint win hn host M H σ hh dl du).average
      (fun o => occurs I o.1 * occurs Y o.2)
    |obs - (S / W H)^Q.length * T| ≤
      S^Q.length * ((1 + εn n) * (error n (capAt n) (dirs (R n)) I Y μ H (εn n) / (W H)^Q.length) +
        εn n * (T / (W H)^Q.length) + inclusion M I * (1 / (n : ℚ) + δ)) := by
  filter_upwards [HostGeometry.geometric_losses, HostTail.thinning_reciprocal, center_gap] with n geometry tail center
  intro win hn host L μ H σ hh ml nm s1 sl dl du source valid I Q nd qd ne okI okQ iHost qHost dis dim separate
  let r := R n
  let ds := dirs r
  let Y := Q.map label
  let cap := capAt n
  let M := HostSource.restrictLaw host L
  let k := clippingCost n r Q.length I.length H (εn n) (gapAt n σ)
  let res := Pools.resources (directions r) r n
  let axes := Pools.axes (directions r) r n
  let G := allowance n res axes I.toFinset Y.toFinset μ
  have base : (1 : ℚ) < B n := by exact_mod_cast (show 1 < B n by have := win.base; omega)
  have ep0 : 0 ≤ εn n := zpow_nonneg (Nat.cast_nonneg _) _
  have ep1 : 2 * εn n ≤ 1 := by
    have two : (2 : ℚ) ≤ B n := by exact_mod_cast win.base
    have ee : εn n ≤ (B n : ℚ)^(-1 : ℤ) := zpow_le_zpow_right₀ base.le (by decide)
    rw [zpow_neg_one] at ee
    have invs : (B n : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) two
    linarith
  have ep : εn n ≤ 1 := by linarith
  have ep' : εn n < 1 := by linarith
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have sp : 0 < σ := by exact_mod_cast (Real.rpow_pos_of_pos npos (-(1/20 : ℝ))).trans_le sl
  obtain ⟨mu1,mh,_,gp,dummy,slack⟩ := sampler_scalars win hn H μ σ hh sp s1 ml.le nm dl (center H σ hh s1 sl dl)
  have many : cap ≤ (B n)^10001 := by
    have rpos := win.positiveR
    have rank := win.rank
    have bb : 2 ≤ B n := win.base
    have cav : cap ≤ (B n)^2 := by
      change 5 * R n + 100 ≤ (B n)^2
      have sq : R n ≤ (R n)^2 := by simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left (R n) rpos
      have double : 2 * B n ≤ (B n)^2 := by simpa only [pow_two] using Nat.mul_le_mul_right (B n) bb
      omega
    exact cav.trans (Nat.pow_le_pow_right (n := B n) (i := 2) (j := 10001) (by omega) (by decide))
  have shrink : SourceLaw L (gridOK n ds) μ (εn n) cap := fun A nd len => source A nd (len.trans many)
  have srcI := shrink I nd (by dsimp [cap, capAt]; omega)
  rw [okI, if_pos rfl] at srcI
  have prior : 0 < inclusion L I := (mul_pos (sub_pos.mpr ep') (pow_pos ml _)).trans_le srcI.1
  have priorM : 0 < inclusion M I := by rw [HostSource.inclusion_restrict_of_subset host L I iHost]; exact prior
  have clip := HostClippingProbability.actual_clipping_probability win hn host L I Q iHost qHost H μ (εn n) σ
    (gapAt n σ) cap hh ⟨ml.le,mu1⟩ ⟨ep0,ep1⟩ nm mh gp nd (by dsimp [cap,capAt];omega)
    prior valid shrink dummy slack
  have qcap : Q.length ≤ (B n)^10001 := (show Q.length ≤ cap by dsimp [cap,capAt];omega).trans many
  have geom := geometry cap host ds L μ (εn n) ml.le nm ep shrink res axes I Y.toFinset nd iHost
    (Pools.admissible _ _ _ (fun _ h => nz_dir h))
    (by change I.length ≤ R n; omega) (by dsimp [cap,capAt];omega)
    (Finset.disjoint_left.mpr (fun x hi hq => dis x (List.mem_toFinset.mp hq) (List.mem_toFinset.mp hi)))
    (pinned_exclusion ((as_ok n ds Y).mpr okQ).1 separate)
  have supportM : ∀ o ∈ M.outcomes, gridOK n ds o = true ∧ o.toFinset ⊆ host := by
    intro o ho
    obtain ⟨full, mem, eq⟩ := HostSource.restrict_support ho
    refine ⟨HostSource.gridOK_mono (valid full mem) ?_, ?_⟩
    · intro p hp
      rw [eq] at hp
      exact ((HostSource.mem_restrictOutcome host full p).mp hp).1
    · exact fun p hp => HostSource.support_in_host ho p (List.mem_toFinset.mp hp)
  have checks := HostActualChecks.actual_sampler_bounds win hn host M I Q H σ (1/n) k G hh dl du supportM qd ne qcap okQ
    priorM (fun o _ => tail host (oldSites n o) H σ hh sp.le s1 sl dl) clip geom
  have non : 0 ≤ secondScale n H σ :=
    (actual_intensity win ∅ _ (code_monotone hn _ (empty_code hn)) dl du).1
  have qInside : ∀ p ∈ Y, p ∈ host := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact qHost q hq
  have delta : 0 ≤ k + G / inclusion M I := by
    dsimp [k,G,allowance,clippingCost,varianceBudget]
    positivity
  have bound := HostFullPattern.full_pattern n cap host ds dirs_nonzero (dirs_special win.positiveR)
    L μ H (W H) (secondScale n H σ) (εn n) (εn n) (1/n) (k + G/inclusion M I)
    ml.le hh (pow_le_pow_left₀ (by linarith) (by linarith) _) non ⟨ep0,ep⟩ ⟨ep0,ep⟩
    (by positivity) delta nm mh shrink valid I Y nd (qd.map label_inj) okI okQ iHost qInside dis
    (by rw [root_lines_length]; dsimp [cap,capAt,Y]; simp only [List.length_map]; omega) priorM _ _ checks
  dsimp only at bound ⊢
  rw [HostPopulation.joint_event]
  simpa only [Y,List.length_map] using bound

end
end NoFourCircle.HostFinitePattern
