import NoFourOnACircleV3_3_HostAverage
import NoFourOnACircleV3_3_HostWeightBounds
import NoFourOnACircleV3_3_HostGeometry

/-! # Finite two-layer error assembly for the actual host law -/
namespace NoFourCircle.HostFullPattern
open RootTestVariance RootTestGeometry RowConditional JointPattern JointPattern.Grid
open PaperPattern OldHistoryClipping HostAverage
noncomputable section
open scoped BigOperators
attribute [local instance] Classical.propDecidable

private theorem product_error (J Z prior target a b e loss η : ℚ)
    (z : |Z - target| ≤ a) (ap : 0 ≤ a) (bp : 0 ≤ b) (ep : 0 ≤ e ∧ e ≤ 1)
    (pp : 0 ≤ prior) (lp : 0 ≤ loss) (eta : 0 ≤ η)
    (low : (1 - e) * b * (Z - prior * (η + loss)) ≤ J) (up : J ≤ (1 + e) * b * Z) :
    |J - b * target| ≤ b * ((1 + e) * a + e * target + prior * (η + loss)) := by
  obtain ⟨zl,zu⟩ := abs_le.mp z
  have lower := mul_le_mul_of_nonneg_left (show target - a - prior * (η + loss) ≤ Z - prior * (η + loss) by linarith)
    (mul_nonneg (sub_nonneg.mpr ep.2) bp)
  have upper := mul_le_mul_of_nonneg_left (show Z ≤ target + a by linarith)
    (mul_nonneg (by linarith [ep.1] : 0 ≤ 1 + e) bp)
  have a1 := mul_nonneg (mul_nonneg bp ep.1) ap
  have a2 := mul_nonneg (mul_nonneg (mul_nonneg bp ep.1) pp) (add_nonneg eta lp)
  have a3 := mul_nonneg (mul_nonneg bp pp) (add_nonneg eta lp)
  rw [abs_le]
  constructor
  · linarith only [lower, low, a1, a2]
  · linarith only [upper, up, a3]

/-- These are the runtime checked-thinning inequalities and its actual
conditional rejection probability; the host averaging theorem is separate. -/
structure SamplerBounds (L : Law) (I Q : List GridPoint) (n : ℕ) (host : Finset GridPoint)
    (H W S eps η δ : ℚ) (prior : 0 < inclusion L I) (good : List GridPoint → Bool)
    (v : List GridPoint → ℚ) : Prop where
  rejected : mean (conditionalLaw L I prior) (fun o => if good o then 0 else 1) ≤ δ
  checked : ∀ o ∈ (conditionalLaw L I prior).outcomes,
    let t := HostAverage.raw n host H Q o / W^Q.length
    if good o then (1 - eps) * S^Q.length * (t - η) ≤ v o ∧ v o ≤ (1 + eps) * S^Q.length * t else v o = 0

/-- The explicit finite host two-layer estimate.  Its frozen leading
factor is the actual reranked host kernel; no joint host average is assumed. -/
theorem full_pattern (n cap : ℕ) (host : Finset GridPoint) (ds : List GridPoint)
    (nz : ∀ d ∈ ds, d.x ≠ 0 ∨ d.y ≠ 0) (sp : ∀ e, dir e ∈ ds)
    (L : Law) (μ H W S eps ε η δ : ℚ) (mp : 0 ≤ μ) (hh : 2 < H) (wp : H^4 ≤ W)
    (sp' : 0 ≤ S) (ep : 0 ≤ eps ∧ eps ≤ 1) (e2 : 0 ≤ ε ∧ ε ≤ 1) (et : 0 ≤ η) (dp : 0 ≤ δ)
    (small : (n : ℚ) * μ ≤ 1) (tiny : μ * H ≤ 1)
    (source : SourceLaw L (gridOK n ds) μ eps cap) (valid : ∀ o ∈ L.outcomes, gridOK n ds o = true)
    (I Q : List GridPoint) (nI : I.Nodup) (nQ : Q.Nodup) (okI : gridOK n ds I = true) (okQ : gridOK n ds Q = true)
    (iHost : ∀ p ∈ I, p ∈ host) (qHost : ∀ p ∈ Q, p ∈ host)
    (apart : ∀ q ∈ Q, q ∉ I) (cut : I.length + (Q.flatMap rootLines).length ≤ cap)
    (prior : 0 < inclusion (HostSource.restrictLaw host L) I) (good : List GridPoint → Bool) (v : List GridPoint → ℚ)
    (sampler : SamplerBounds (HostSource.restrictLaw host L) I Q n host H W S ε η δ prior good v) :
    let D := W^Q.length
    let T := μ^I.length * HostAverage.kernels n host H I Q
    |mean (HostSource.restrictLaw host L) (fun o => occurs I o * v o) - (S / W)^Q.length * T| ≤
      S^Q.length * ((1 + ε) * (PaperPattern.error n cap ds I Q μ H eps / D) + ε * (T / D) +
        inclusion (HostSource.restrictLaw host L) I * (η + δ)) := by
  let M := HostSource.restrictLaw host L
  let D := W^Q.length
  let T := μ^I.length * HostAverage.kernels n host H I Q
  have Hpos : 0 < H := by linarith
  have Wpos : 0 < W := (pow_pos Hpos _).trans_le wp
  have Dpos : 0 < D := pow_pos Wpos _
  have tight := source_average n cap host ds nz sp L μ H eps mp hh ep small tiny source valid I Q nI nQ okI okQ
    iHost qHost apart cut
  let r := fun o => HostAverage.raw n host H Q o / D
  have wgt (o) (ho : o ∈ (conditionalLaw M I prior).outcomes) : 0 ≤ r o ∧ r o ≤ 1 := by
    obtain ⟨full, fullmem, eq⟩ := HostSource.restrict_support (List.mem_filter.mp ho).1
    have ok : gridOK n ds o = true := HostSource.gridOK_mono (valid full fullmem) (by
      intro p hp
      rw [eq] at hp
      exact ((HostSource.mem_restrictOutcome host full p).mp hp).1)
    have heavy : ∀ l ∈ Q.flatMap rootLines, dir l.direction ∈ ds.toFinset :=
      fun l _ => List.mem_toFinset.mpr (sp l.direction)
    obtain ⟨nn, cap⟩ := HostWeightBounds.weight_bounds n host ds.toFinset o.toFinset hh ((as_ok ..).mpr ok)
      (Q.flatMap rootLines) heavy
    refine ⟨div_nonneg nn Dpos.le, (div_le_one Dpos).mpr ?_⟩
    rw [root_lines_length, pow_mul] at cap
    exact cap.trans (pow_le_pow_left₀ (pow_nonneg Hpos.le _) wp _)
  have out := joint_old_law M I prior good r v (S^Q.length) ε η δ (pow_nonneg sp' _) e2 et wgt sampler.rejected sampler.checked
  have eq : mean M (fun o => occurs I o * r o) =
      mean M (fun o => occurs I o * HostAverage.raw n host H Q o) / D := by
    rw [←as_mean, ←as_mean, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [r]
    ring
  dsimp only at out
  rw [eq] at out
  have err := (abs_nonneg _).trans tight
  have app : |mean M (fun o => occurs I o * HostAverage.raw n host H Q o) / D - T / D| ≤
      PaperPattern.error n cap ds I Q μ H eps / D := by
    rw [←sub_div, abs_div, abs_of_pos Dpos]
    exact div_le_div_of_nonneg_right tight Dpos.le
  have final := product_error _ _ (inclusion M I) _ _ _ _ δ η app (div_nonneg err Dpos.le)
    (pow_nonneg sp' _) e2 prior.le dp et out.1 out.2
  dsimp only
  change |mean M (fun o => occurs I o * v o) - (S / W)^Q.length * T| ≤ _
  rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
  exact final

end
end NoFourCircle.HostFullPattern
