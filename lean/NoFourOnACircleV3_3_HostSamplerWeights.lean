import NoFourOnACircleV3_3_HostAverage
import NoFourOnACircleV3_3_HostSecondSampler

/-! # The averaged polynomial is the actual host sampler weight -/
namespace NoFourCircle.HostSamplerWeights
open FirstLineGraph FirstSource RootTestGeometry JointPattern JointPattern.Grid SecondGraph
open HostKernel HostFreePattern HostPattern HostSecondSampler
noncomputable section
open scoped BigOperators

theorem factor_poly {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (M : Finset GridPoint)
    (image : old.image label = M) (inside : M ⊆ host) (ds : Finset GridPoint) (legal : compatible n ds M)
    (H : ℚ) (p : Site n) (e : JointPattern.Grid.Dir) (hd : dir e ∈ ds) :
    let l : Line := ⟨label p, e⟩
    HostSecondSampler.rootFactor host H old p (vector e) =
      1 + ∑ x ∈ (HostFreePattern.slot n host H l).line, (HostFreePattern.slot n host H l).coeff x * event M {x} := by
  let l : Line := ⟨label p, e⟩
  have on {u : Site n} (h : intercept (vector e) u = intercept (vector e) p) : label u ∈ l.carrier n :=
    mem_carrier.mpr ⟨List.mem_toFinset.mpr ((board_label n _).2 ⟨u, rfl⟩), (aligned_iff e p u).mp h⟩
  have onlyOne {x y : GridPoint} (hx : x ∈ l.carrier n ∩ M) (hy : y ∈ l.carrier n ∩ M) : x = y :=
    Finset.card_le_one_iff.mp (matched_carrier l hd legal) hx hy
  change HostSecondSampler.rootFactor host H old p (vector e) =
    1 + ∑ x ∈ l.carrier n, (if x ∈ host then if x = label p then 0 else
      kernel n host H (dir e) (label p) x - 1 else 0) * event M {x}
  rw [HostSecondSampler.rootFactor]
  cases h : partner old (vector e) p with
  | none =>
    have absent (x) (hx : x ∈ l.carrier n) (ne : x ≠ label p) : x ∉ M := by
      intro seen
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (image ▸ seen)
      have hit : (oldCandidates old (vector e) p).Nonempty :=
        ⟨u, Finset.mem_filter.mpr ⟨hu, fun eq => ne (congrArg label eq),
          (aligned_iff ..).mpr (mem_carrier.mp hx).2⟩⟩
      simp [partner, hit] at h
    rw [Finset.sum_eq_zero (fun x hx => by
      by_cases eq : x = label p
      · simp [eq]
      · simp [event, absent x hx eq])]
    simp
  | some u =>
    have spec := partner_spec h
    have seen : label u ∈ M := image ▸ Finset.mem_image_of_mem label spec.1
    have hu := on spec.2.2
    have diff : label u ≠ label p := fun eq => spec.2.1 (label_inj eq)
    rw [Finset.sum_eq_single_of_mem (label u) hu]
    · change kernel n host H (dir e) (label p) (label u) = _
      simp [event, seen, inside seen, diff]
    · intro x hx different
      have absent : x ∉ M := fun hm => different
        (onlyOne (Finset.mem_inter.mpr ⟨hx, hm⟩) (Finset.mem_inter.mpr ⟨hu, seen⟩))
      simp [event, absent]

private theorem weights_append (M : Finset GridPoint) (a b : List (Slot GridPoint)) :
    weight M (a ++ b) = weight M a * weight M b := by
  induction a with
  | nil => simp [weight]
  | cons t a ih => simp [weight, ih, mul_assoc]

/-- The product in the conditional second-matching inclusion law is
exactly the polynomial averaged by HostAverage.source_average. -/
theorem weights_raw {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (o : List GridPoint)
    (image : old.image label = o.toFinset) (inside : o.toFinset ⊆ host)
    (ds : Finset GridPoint) (legal : compatible n ds o.toFinset) (special : ∀ e, dir e ∈ ds)
    (H : ℚ) (target : List (Site n)) :
    Nibble.product (target.map (HostSecondSampler.rootWeight host H old)) =
      HostAverage.raw n host H (target.map label) o := by
  have atRoot (p : Site n) : HostSecondSampler.rootWeight host H old p =
      HostPattern.allWeight n host H o.toFinset (rootLines (label p)) := by
    have a := factor_poly host old _ image inside ds legal H p .row (special _)
    have b := factor_poly host old _ image inside ds legal H p .column (special _)
    have c := factor_poly host old _ image inside ds legal H p .rising (special _)
    have d := factor_poly host old _ image inside ds legal H p .falling (special _)
    exact congrArg₂ (· * ·) a (congrArg₂ (· * ·) b (congrArg₂ (· * ·) c (congrArg₂ (· * ·) d rfl)))
  induction target with
  | nil => rfl
  | cons p ps ih =>
    change HostSecondSampler.rootWeight host H old p * Nibble.product (ps.map (HostSecondSampler.rootWeight host H old)) =
      weight o.toFinset (((rootLines _ ++ _).map (HostFreePattern.slot n host H)))
    rw [List.map_append, weights_append, atRoot, ih]
    rfl

end
end NoFourCircle.HostSamplerWeights
