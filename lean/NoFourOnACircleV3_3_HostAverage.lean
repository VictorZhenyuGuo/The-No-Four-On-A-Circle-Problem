import NoFourOnACircleV3_3_HostPattern
import NoFourOnACircleV3_2_FirstAverage

/-! # First-matching source theorem for every masked kernel query

This instantiates the host polynomial theorem with the already constructed
finite first-matching law.  The expectation is taken under its actual
restriction to the host, not under an assumed host finite-pattern law.
-/
namespace NoFourCircle.HostAverage
open RootTestVariance RootTestGeometry RowConditional JointPattern JointPattern.Grid
open PaperPattern HostPattern FirstSource
noncomputable section

private theorem real_roots (n : ℕ) (ds : List GridPoint) (sp : ∀ e, dir e ∈ ds)
    (Q : List GridPoint) (nd : Q.Nodup) (legal : compatible n ds.toFinset Q.toFinset) :
    (Q.flatMap rootLines).Pairwise distinctLines := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro r _
    simp only [rootLines, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, List.Pairwise.nil]
    simp [distinctLines]
  · apply List.Pairwise.imp_of_mem (p := nd)
    intro p q hp hq ne l hl k hk
    have r (x : GridPoint) (b : Line) (hb : b ∈ rootLines x) : b.root = x := by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hb; rfl
    by_cases same : l.direction = k.direction
    · right
      rw [r _ _ hl, r _ _ hk]
      exact fun par => legal.2 _ (List.mem_toFinset.mpr hp) _ (List.mem_toFinset.mpr hq) ne
        ⟨legal.1 (List.mem_toFinset.mpr hp), dir l.direction, List.mem_toFinset.mpr (sp _), par⟩
    · exact Or.inl same

def raw (n : ℕ) (host : Finset GridPoint) (H : ℚ) (Q o : List GridPoint) :=
  HostPattern.allWeight n host H o.toFinset (Q.flatMap rootLines)

noncomputable def kernels (n : ℕ) (host : Finset GridPoint) (H : ℚ) (I Q : List GridPoint) :=
  HostPattern.pinnedKernel n host H (splitLines n I.toFinset (Q.flatMap rootLines)).1

/-- Explicit host kernel average for the same source law and cutoff as the
square construction; restriction introduces no new probabilistic assumption. -/
theorem source_average (n cap : ℕ) (host : Finset GridPoint) (ds : List GridPoint)
    (nz : ∀ d ∈ ds, d.x ≠ 0 ∨ d.y ≠ 0) (sp : ∀ e, dir e ∈ ds)
    (L : FiniteLaw GridPoint) (μ H eps : ℚ) (mp : 0 ≤ μ) (hh : 2 < H) (ep : 0 ≤ eps ∧ eps ≤ 1)
    (sizeMu : (n : ℚ) * μ ≤ 1) (small : μ * H ≤ 1)
    (source : SourceLaw L (gridOK n ds) μ eps cap) (valid : ∀ o ∈ L.outcomes, gridOK n ds o = true)
    (I Q : List GridPoint) (nI : I.Nodup) (nQ : Q.Nodup) (okI : gridOK n ds I = true)
    (okQ : gridOK n ds Q = true) (iHost : ∀ p ∈ I, p ∈ host) (qHost : ∀ p ∈ Q, p ∈ host)
    (apart : ∀ q ∈ Q, q ∉ I) (cut : I.length + (Q.flatMap rootLines).length ≤ cap) :
    |mean (HostSource.restrictLaw host L) (fun o => occurs I o * raw n host H Q o) -
      μ^I.length * kernels n host H I Q| ≤ PaperPattern.error n cap ds I Q μ H eps := by
  have ci := (as_ok n ds I).mpr okI
  have cq := (as_ok n ds Q).mpr okQ
  have li := List.toFinset_card_of_nodup nI
  have bound := four_direction_joint n cap host ds.toFinset
    (fun d hd => nz d (List.mem_toFinset.mp hd)) (fun e => List.mem_toFinset.mpr (sp e))
    Finset.univ (prob L) (old L) (fun j _ => L.nonnegative _ (List.get_mem ..))
    (fun j _ => (as_ok n ds (atom L j)).mpr (valid _ (List.get_mem ..))) μ H eps mp hh ep.1 ep.2 sizeMu small
    (first_law n cap ds L μ eps source) I.toFinset Q ci (fun _ hp => iHost _ (List.mem_toFinset.mp hp))
    (fun q hq => ⟨List.mem_toFinset.mp (cq.1 (List.mem_toFinset.mpr hq)), qHost q hq,
      fun eq => apart _ hq (List.mem_toFinset.mp eq)⟩)
    (real_roots n ds sp Q nQ cq) (by simpa only [li] using cut)
  have av := as_mean L (fun o => occurs I o * raw n host H Q o)
  dsimp only at bound
  simp only [old, as_event, mul_assoc] at bound
  change |mean (HostSource.restrictLaw host L)
    (fun o => occurs I o * HostPattern.allWeight n host H o.toFinset (Q.flatMap rootLines)) - _| ≤ _
  rw [HostPattern.mean_restrict n host H L I iHost]
  change |mean L (fun o => occurs I o * raw n host H Q o) - _| ≤ _
  rw [←av]
  simpa only [raw, kernels, PaperPattern.error, li, mul_assoc] using bound

open FirstDirections FirstLineGraph

/-- One actual first matching works simultaneously for every host and
every allowed-order free/frozen host-kernel query, with a host-independent
large-n threshold. -/
theorem first_average : ∀ᶠ n : ℕ in Filter.atTop,
    let r := PaperScale.R n
    let ds := dirs r
    let G := firstGraph n r
    let μ := PaperScale.paperIntensity n (NibbleSchedule.canonicalSlots G (fun _ => 1)) (theta r) n
    let eps := NibbleScale.scale (PaperScale.B n) (-51000)
    ∃ L : FiniteLaw GridPoint, SourceLaw L (gridOK n ds) μ eps ((PaperScale.B n)^10001) ∧
      (∀ o ∈ L.outcomes, gridOK n ds o = true) ∧
      1 - 12 * (n : ℝ)^(-(1/100000) : ℝ) ≤ n * (μ : ℝ) ∧
      n * (μ : ℝ) ≤ 1 - 2 * (n : ℝ)^(-(1/100000) : ℝ) ∧
      ∀ (host : Finset GridPoint) (H : ℚ) (cap : ℕ) (I Q : List GridPoint),
      2 < H → μ * H ≤ 1 → cap ≤ (PaperScale.B n)^10001 →
      I.Nodup → Q.Nodup → gridOK n ds I = true → gridOK n ds Q = true →
      (∀ p ∈ I, p ∈ host) → (∀ p ∈ Q, p ∈ host) → (∀ p ∈ Q, p ∉ I) →
      I.length + 4 * Q.length ≤ cap →
      |mean (HostSource.restrictLaw host L) (fun o => occurs I o * raw n host H Q o) -
        μ^I.length * kernels n host H I Q| ≤ PaperPattern.error n cap ds I Q μ H eps := by
  filter_upwards [FirstSource.first_source, PaperScale.eventually_window,
    Filter.eventually_ge_atTop 2] with n res win hn
  obtain ⟨L, source, valid, lo, up⟩ := res
  refine ⟨L, source, valid, lo, up, ?_⟩
  intro host H cap I Q hh small cutoff nd nq okI okQ insideI insideQ apart size
  let r := PaperScale.R n
  let ds := dirs r
  let G := firstGraph n r
  let μ := PaperScale.paperIntensity n (NibbleSchedule.canonicalSlots G (fun _ => 1)) (theta r) n
  let eps := NibbleScale.scale (PaperScale.B n) (-51000)
  have mp : 0 ≤ μ := by
    have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have b : 16 ≤ PaperScale.B n := (show 16 ≤ (2 : ℕ)^4 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide)).trans win.huge)
    have big : (16 : ℝ) ≤ PaperScale.x n :=
      (show (16 : ℝ) ≤ PaperScale.B n by exact_mod_cast b).trans win.lower
    have bnd : (n : ℝ)^(-(1/100000) : ℝ) ≤ 1/16 := by
      rw [Real.rpow_neg npos.le]
      change (PaperScale.x n)⁻¹ ≤ 1/16
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 16) big
    have alpha : 0 < (n : ℝ) * (μ : ℝ) := by
      change 1 - 12 * _ ≤ (n : ℝ) * (μ : ℝ) at lo
      linarith only [lo, bnd]
    exact_mod_cast (nonneg_of_mul_nonneg_right alpha.le npos)
  have sizeMu : (n : ℚ) * μ ≤ 1 := by
    have h : (n : ℝ) * (μ : ℝ) ≤ 1 := up.trans (by
      have := Real.rpow_nonneg (show 0 ≤ (n : ℝ) by positivity) (-(1/100000) : ℝ)
      linarith)
    exact_mod_cast h
  have bp : (1 : ℚ) < PaperScale.B n := by
    exact_mod_cast (show 1 < PaperScale.B n by have := win.base; omega)
  have ep : 0 ≤ eps ∧ eps ≤ 1 :=
    ⟨(zpow_pos (zero_lt_one.trans bp) _).le,
      (zpow_lt_one_of_neg₀ bp (show (-51000 : ℤ) < 0 by decide)).le⟩
  apply source_average n cap host ds dirs_nonzero (dirs_special win.positiveR) L μ H eps mp hh ep sizeMu small
    (fun S h lim => source S h (lim.trans cutoff)) valid I Q nd nq okI okQ insideI insideQ apart
  simpa only [root_lines_length] using size

end
end NoFourCircle.HostAverage
