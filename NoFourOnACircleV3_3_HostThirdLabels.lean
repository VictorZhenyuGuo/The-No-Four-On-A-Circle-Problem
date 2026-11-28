import NoFourOnACircleV3_3_HostThirdNoWrapMass
import NoFourOnACircleV3_2_ProjectedSquare

/-! # Actual geometric labels on each perforated intercept class -/
namespace NoFourCircle.HostThird
open RootTestGeometry RootTestVariance SpecialRanks JointPattern.Grid
open HostAxisMass PaperPattern.Rejection
noncomputable section
open scoped BigOperators

/-- The required sum of major coordinates at a square bisector label. -/
def sliceLabel (n : ℕ) (e : Key) (k : ℕ) (s : ℤ) : ℤ :=
  match e with
  | .row | .column => s
  | .rising => s+k-n
  | .falling => s+k-n+1

theorem sliceLabel_injective (n : ℕ) (e : Key) (k : ℕ) :
    Function.Injective (sliceLabel n e k) := by
  intro s t eq
  cases e <;> simp only [sliceLabel] at eq <;> omega

theorem physical_label_iff (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ)
    {p q : GridPoint} (hp : p ∈ HostAxisMass.fiber n host e k)
    (hq : q ∈ HostAxisMass.fiber n host e k) (s : ℤ) :
    Pools.polar (dir e) p q = SpecialProjection.label n e s ↔
      major e p + major e q = sliceLabel n e k s := by
  obtain ⟨bp, _, kp⟩ := (HostAxisMass.mem_fiber ..).mp hp
  obtain ⟨bq, _, kq⟩ := (HostAxisMass.mem_fiber ..).mp hq
  have pbox := mem_rectanglePoints_iff.mp bp
  have qbox := mem_rectanglePoints_iff.mp bq
  cases e <;> simp only [HostAxisMass.key, dir, Pools.polar, SpecialProjection.label,
    major, sliceLabel] at * <;> omega

theorem physical_label_exists (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ)
    {p q : GridPoint} (hp : p ∈ HostAxisMass.fiber n host e k)
    (hq : q ∈ HostAxisMass.fiber n host e k) :
    ∃ s ∈ Finset.range (2*n-1), major e p + major e q = sliceLabel n e k s := by
  obtain ⟨bp, _, kp⟩ := (HostAxisMass.mem_fiber ..).mp hp
  obtain ⟨bq, _, kq⟩ := (HostAxisMass.mem_fiber ..).mp hq
  have pbox := mem_rectanglePoints_iff.mp bp
  have qbox := mem_rectanglePoints_iff.mp bq
  cases e with
  | row =>
    refine ⟨(p.x+q.x).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · simp only [major, sliceLabel]; omega
  | column =>
    refine ⟨(p.y+q.y).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · simp only [major, sliceLabel]; omega
  | rising =>
    refine ⟨(p.x+q.y).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · simp only [major, sliceLabel, HostAxisMass.key] at *; omega
  | falling =>
    refine ⟨((n:ℤ)-1-p.x+q.y).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · simp only [major, sliceLabel, HostAxisMass.key] at *; omega

def sliceLabels (n : ℕ) (e : Key) (k : ℕ) : Finset ℤ :=
  (Finset.range (2*n-1)).image (fun (s:ℕ) => sliceLabel n e k s)

theorem sliceLabels_cover (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ) :
    ∀ i < (HostAxisMass.fiber n host e k).length,
    ∀ j < (HostAxisMass.fiber n host e k).length,
      interceptPosition n host e k i + interceptPosition n host e k j ∈ sliceLabels n e k := by
  intro i hi j hj
  let p := (HostAxisMass.fiber n host e k)[i]
  let q := (HostAxisMass.fiber n host e k)[j]
  have hp : p ∈ HostAxisMass.fiber n host e k := List.getElem_mem hi
  have hq : q ∈ HostAxisMass.fiber n host e k := List.getElem_mem hj
  obtain ⟨s, hs, eq⟩ := physical_label_exists n host e k hp hq
  apply Finset.mem_image.mpr
  refine ⟨s, hs, ?_⟩
  simpa only [interceptPosition, dif_pos hi, dif_pos hj] using eq.symm

theorem sum_sliceLabels (n : ℕ) (e : Key) (k : ℕ) (f : ℤ → ℚ) :
    (∑ s ∈ Finset.range (2*n-1), f (sliceLabel n e k s)) =
      ∑ t ∈ sliceLabels n e k, f t := by
  symm
  apply Finset.sum_image
  intro s _ t _ eq
  have same := sliceLabel_injective n e k eq
  exact_mod_cast same

end
end NoFourCircle.HostThird
