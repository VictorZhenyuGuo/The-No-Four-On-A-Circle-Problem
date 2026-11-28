import NoFourOnACircleV3_3_HostKernel
import NoFourOnACircleV3_2_GridClipping

/-! # Actual conditional variance bounds for host resource tests

A deleted old mark has coefficient zero, implemented by setting its
latent kernel value to one.  Candidate roots and compulsory partners
are masked separately.  The generic degree-five coefficient estimates
therefore apply to the full-square latent law with the original constants,
and exact restriction transfers their variance to the actual host law.
-/
namespace NoFourCircle.HostTests
open RootTestVariance RootTestGeometry AxisAssignments AxisAssignments.AllLine RowConditional
open OldHistoryClipping HostKernel
noncomputable section

/-- A latent old mark outside the host has zero K−1 coefficient. -/
def maskedKernel (n : ℕ) (host : Finset GridPoint) (H : ℚ) (p d q : GridPoint) : ℚ :=
  if q ∈ host then kernel n host H d p q else 1

theorem masked_bounds (n : ℕ) (host : Finset GridPoint) {H : ℚ} (hh : 2 < H) (p d q : GridPoint) :
    0 ≤ maskedKernel n host H p d q ∧ maskedKernel n host H p d q ≤ H := by
  unfold maskedKernel
  split
  · exact host_kernel_bounds n host hh d p q
  · constructor <;> linarith

def lineOwn (host : Finset GridPoint) (own : GridPoint → ℚ) (p : GridPoint) : ℚ :=
  if p ∈ host then own p else 0

def axisOwn (host : Finset GridPoint) (own : RootPair → ℚ) (r : RootPair) : ℚ :=
  if r.1 ∈ host ∧ r.2 ∈ host then own r else 0

inductive Test (H : ℚ)
  | line (base d : GridPoint) (frame : FreeDirections d) (own : GridPoint → ℚ)
      (bounded : ∀ p, 0 ≤ own p ∧ own p ≤ H)
  | axis (d : GridPoint) (c : ℤ) (frame : FreeDirections d) (own : RootPair → ℚ)
      (bounded : ∀ r, 0 ≤ own r ∧ own r ≤ H)

def Test.value {H : ℚ} (test : Test H) (n : ℕ) (host : Finset GridPoint) (o : List GridPoint) : ℚ :=
  match test with
  | .line base d f own _ => lineTest n base d f.factors (maskedKernel n host H) (lineOwn host own) o
  | .axis d c f own _ => axisTest n d c f.factors (fun r => maskedKernel n host H r.1) (axisOwn host own) o

def Test.center {H : ℚ} (test : Test H) (n : ℕ) (host : Finset GridPoint) (heavy : List GridPoint) (μ : ℚ) : ℚ :=
  match test with
  | .line base d f own _ => proxy
      (linePolynomial n base d f.factors (maskedKernel n host H) (lineOwn host own) (gridOK n heavy)) μ
  | .axis d c f own _ => proxy
      (axisPolynomial n d c f.factors (fun r => maskedKernel n host H r.1) (axisOwn host own) (gridOK n heavy)) μ

def Test.cost {H : ℚ} (test : Test H) (n : ℕ) (dirs J : List GridPoint) (μ eps : ℚ) : ℚ :=
  let A := (match test with | .line .. => (64 : ℚ) | .axis .. => 144) * H^5
  let P : ℚ := ((1 + J.length)^5 : ℕ)
  2 * varianceCost n dirs.length eps (P * A) +
    2 * ((P + (neighborhood n dirs J).length * μ) * (6 * A))^2

/-- Actual degree-five variance of the masked tests under the latent
source.  The constants are independent of the host. -/
theorem Test.variance {H μ eps : ℚ} (test : Test H) (n : ℕ) (host : Finset GridPoint)
    (heavy J : List GridPoint) (L : FiniteLaw GridPoint) (cut : ℕ)
    (hn : 1 ≤ n) (hh : 2 < H) (hm : 0 ≤ μ ∧ μ ≤ 1) (he : 0 ≤ eps ∧ 2 * eps ≤ 1)
    (small : (n : ℚ) * μ ≤ 1) (nz : ∀ d ∈ heavy, d.x ≠ 0 ∨ d.y ≠ 0)
    (nd : J.Nodup) (length : J.length + 10 ≤ cut)
    (support : ∀ o ∈ L.outcomes, gridOK n heavy o = true)
    (source : SourceLaw L (gridOK n heavy) μ eps cut) (pos : 0 < inclusion L J) :
    mean (conditionalLaw L J pos) (fun o => (test.value n host o - test.center n host heavy μ)^2) ≤
      test.cost n heavy J μ eps := by
  have hH : 1 ≤ H := by linarith
  have cur : SourceLaw L (gridOK n heavy) μ eps (J.length + 10) :=
    fun A hA ha => source A hA (ha.trans length)
  have ok : gridOK n heavy J = true := by
    cases h : gridOK n heavy J with
    | true => rfl
    | false =>
      have z := source J nd (by omega)
      rw [h] at z
      exact False.elim (pos.ne' z)
  cases test with
  | line base d f own bounded =>
    apply weighted_line_conditional_variance n base d f.factors heavy J _ _ L hn hH hm he small
      f.nonzero f.dim f.independent f.nz f.transverse (masked_bounds n host hh) _ nz nd ok support pos cur
    intro p
    unfold lineOwn
    split
    · exact bounded p
    · constructor <;> linarith
  | axis d c f own bounded =>
    apply weighted_axis_conditional_variance n d c f.factors heavy J _ _ L hn hH hm he small
      f.nonzero f.dim f.independent f.nz f.transverse (fun r => masked_bounds n host hh r.1) _ nz nd ok support pos cur
    intro r
    unfold axisOwn
    split
    · exact bounded r
    · constructor <;> linarith

private theorem products_congr (D : List GridPoint) (f g : GridPoint → ℚ) (eq : ∀ e, f e = g e) :
    products f D = products g D := by
  induction D with
  | nil => rfl
  | cons e D ih => simp only [products, eq, ih]

/-- A masked line factor ignores every deleted old site exactly. -/
theorem moment_restrict (n : ℕ) (host : Finset GridPoint) (H : ℚ) (o : List GridPoint)
    (r : RootPair) (e : GridPoint) :
    lineMoment n (fun r => maskedKernel n host H r.1) (HostSource.restrictOutcome host o) r e =
      lineMoment n (fun r => maskedKernel n host H r.1) o r e := by
  unfold lineMoment sumF
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  by_cases allowed : q ∈ host
  · rw [HostSource.occurs_restrict_of_subset host [q] o (by simpa using allowed)]
  · simp [maskedKernel, allowed]

/-- Both the line and axis resource tests are functions of the actual
host history, even though their coefficient estimates use the latent law. -/
theorem Test.restrict {H : ℚ} (test : Test H) (n : ℕ) (host : Finset GridPoint) (o : List GridPoint) :
    test.value n host (HostSource.restrictOutcome host o) = test.value n host o := by
  cases test with
  | line base d f own bounded =>
    unfold Test.value lineTest sumF
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    congr 1
    apply products_congr
    intro e
    change 1 + lineMoment n (fun r => maskedKernel n host H r.1) (HostSource.restrictOutcome host o) (p,p) e = _
    rw [moment_restrict]
    rfl
  | axis d c f own bounded =>
    unfold Test.value axisTest sumF
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    by_cases allowed : r.2 ∈ host
    · rw [HostSource.occurs_restrict_of_subset host [r.2] o (by simpa using allowed)]
      congr 1
      apply products_congr
      intro e
      rw [moment_restrict]
    · simp [axisOwn, allowed]

/-- Conditional expectations commute with host restriction for every
observable that ignores deleted sites. -/
theorem conditional_restrict (host : Finset GridPoint) (L : FiniteLaw GridPoint) (J : List GridPoint)
    (inside : ∀ p ∈ J, p ∈ host) (pos : 0 < inclusion L J)
    (f : List GridPoint → ℚ) (invariant : ∀ o, f (HostSource.restrictOutcome host o) = f o) :
    mean (conditionalLaw (HostSource.restrictLaw host L) J
      (by rw [HostSource.inclusion_restrict_of_subset host L J inside]; exact pos)) f =
      mean (conditionalLaw L J pos) f := by
  have equal : mean (HostSource.restrictLaw host L) (fun o => occurs J o * f o) =
      mean L (fun o => occurs J o * f o) := by
    rw [HostSource.mean_restrict]
    simp_rw [HostSource.occurs_restrict_of_subset host J _ inside, invariant]
  have posR : 0 < inclusion (HostSource.restrictLaw host L) J := by
    rw [HostSource.inclusion_restrict_of_subset host L J inside]; exact pos
  rw [OldHistoryClipping.restrict_mean _ _ f posR, OldHistoryClipping.restrict_mean _ _ f pos,
    HostSource.inclusion_restrict_of_subset host L J inside] at equal
  exact (mul_left_cancel₀ pos.ne') equal

/-- The same variance estimate holds for the actual restricted first law,
conditioned on any prescribed host set. -/
theorem Test.host_variance {H μ eps : ℚ} (test : Test H) (n : ℕ) (host : Finset GridPoint)
    (heavy J : List GridPoint) (L : FiniteLaw GridPoint) (cut : ℕ)
    (hn : 1 ≤ n) (hh : 2 < H) (hm : 0 ≤ μ ∧ μ ≤ 1) (he : 0 ≤ eps ∧ 2 * eps ≤ 1)
    (small : (n : ℚ) * μ ≤ 1) (nz : ∀ d ∈ heavy, d.x ≠ 0 ∨ d.y ≠ 0)
    (nd : J.Nodup) (length : J.length + 10 ≤ cut) (inside : ∀ p ∈ J, p ∈ host)
    (support : ∀ o ∈ L.outcomes, gridOK n heavy o = true)
    (source : SourceLaw L (gridOK n heavy) μ eps cut) (pos : 0 < inclusion L J) :
    mean (conditionalLaw (HostSource.restrictLaw host L) J
      (by rw [HostSource.inclusion_restrict_of_subset host L J inside]; exact pos))
      (fun o => (test.value n host o - test.center n host heavy μ)^2) ≤ test.cost n heavy J μ eps := by
  rw [conditional_restrict host L J inside pos _ (by intro o; rw [test.restrict])]
  exact test.variance n host heavy J L cut hn hh hm he small nz nd length support source pos

end
end NoFourCircle.HostTests
