import NoFourOnACircleV3_3_HostLineLoad
import NoFourOnACircleV3_3_HostClipping
import NoFourOnACircleV3_3_HostResourceCenters

/-! # Actual host line overloads trigger the proved clipping families -/
namespace NoFourCircle.HostLineTrip
open FirstLineGraph FirstDirections FirstSource RootTestGeometry RootTestVariance
open JointPattern.Grid SecondGraph SecondMatching OldHistoryClipping
open HostLineLoad HostClipping
noncomputable section
attribute [local instance] Classical.propDecidable

def emptyFamily {n r : ℕ} (rp : 1 ≤ r) (host : Finset GridPoint) (H : ℚ) (hh : 2 < H)
    (q : Site n) (i : Dir r) : HostClipping.Resources n host (dirs r) H :=
  .fixed (HostLineLoad.lineTestFor rp host H hh q i none)

def occupiedFamily {n r : ℕ} (rp : 1 ≤ r) (host : Finset GridPoint) (H : ℚ) (hh : 2 < H)
    (q : Site n) (i : Dir r) : HostClipping.Resources n host (dirs r) H :=
  .partners (label q) (point (direction r i)) (listed i)
    (fun u => HostLineLoad.lineTestFor rp host H hh q i (some u))

theorem line_trips {n r : ℕ} (rp : 1 ≤ r) (host : Finset GridPoint) (old : Finset (Site n))
    (o : List GridPoint) (image : old.image label = o.toFinset) (inside : o.toFinset ⊆ host)
    (legal : compatible n (dirs r).toFinset o.toFinset) (q : Site n) (qout : q ∉ old)
    (i : Dir r) (H μ σ gap : ℚ) (hh : 2 < H)
    (centers : ∀ v : Option GridPoint,
      (∀ u, v = some u → u ∈ HostKernel.line n host (point (direction r i)) (label q)) →
      (HostLineLoad.lineTestFor rp host H hh q i v).center n host (dirs r) μ + gap ≤
        (1 + σ) * coeff r (SecondGraph.slot 0 i) * n)
    (over : (1 + σ) * coeff r (SecondGraph.slot 0 i) * n <
      HostLineLoad.loadAt host old H q (SecondGraph.slot 0 i)) :
    (emptyFamily rp host H hh q i).trips μ gap o = true ∨
      (occupiedFamily rp host H hh q i).trips μ gap o = true := by
  have h := HostLineLoad.line_load rp host old o image inside legal q qout i H hh
  cases p : partner old (direction r i) q with
  | none =>
    have low := (centers none (by simp)).trans
      ((le_of_lt over).trans (by simpa only [p, Option.map_none] using h))
    exact Or.inl (by simpa [HostClipping.Resources.trips, HostClipping.Resources.probes,
      emptyFamily, OldHistoryClipping.held] using low)
  | some u =>
    have spec := partner_spec p
    have seen : label u ∈ o := List.mem_toFinset.mp (image ▸ Finset.mem_image_of_mem label spec.1)
    have aligned : label u ∈ HostKernel.line n host (point (direction r i)) (label q) := by
      apply (HostKernel.mem_line ..).mpr
      refine ⟨(board_label n _).2 ⟨u,rfl⟩, ?_, inside (List.mem_toFinset.mpr seen)⟩
      have h := spec.2.2
      unfold intercept at h
      dsimp only [parallel, point, label]
      linarith only [h]
    have low := (centers (some (label u)) (by simpa using aligned)).trans
      ((le_of_lt over).trans (by simpa only [p, Option.map_some] using h))
    right
    apply List.any_eq_true.mpr
    exact ⟨_, List.mem_map.mpr ⟨label u, aligned, rfl⟩, Bool.and_eq_true_iff.mpr
      ⟨by simpa [OldHistoryClipping.held] using seen, decide_eq_true low⟩⟩

/-- The original slack choice accommodates all actual host line centers. -/
theorem line_limits {n r : ℕ} (rp : 1 ≤ r) (rn : r^2 ≤ n) (host : Finset GridPoint)
    (H μ σ gap : ℚ) (hh : 2 < H) (mp : 0 ≤ μ) (nm : (n : ℚ) * μ ≤ 1) (small : μ * H ≤ 1)
    (q : Site n) (i : Dir r) (v : Option GridPoint)
    (record : ∀ u, v = some u → u ∈ HostKernel.line n host (point (direction r i)) (label q))
    (slack : centerError (dirs r) H + gap ≤ σ * (coeff r (SecondGraph.slot 0 i) * n)) :
    (HostLineLoad.lineTestFor rp host H hh q i v).center n host (dirs r) μ + gap ≤
      (1 + σ) * coeff r (SecondGraph.slot 0 i) * n := by
  let d := point (direction r i)
  let m := if d ∈ four then v else none
  have seen : ∀ u, m = some u → u ∈ HostKernel.line n host d (label q) := by
    intro u h
    dsimp only [m] at h
    split at h
    · exact record _ h
    · cases h
  have props := Finset.mem_filter.mp (direction_mem r i)
  have lo : 1 ≤ heightOf d := by
    by_contra! z
    have zx : (direction r i).1 = 0 := Int.natAbs_eq_zero.mp (by dsimp [heightOf, height, d, point] at z; omega)
    have zy : (direction r i).2 = 0 := Int.natAbs_eq_zero.mp (by dsimp [heightOf, height, d, point] at z; omega)
    have f := props.2.1
    simp [forward, zx, zy] at f
  have hi : heightOf d ≤ n := ((mem_box ..).mp props.1).trans
    (by nlinarith only [Nat.mul_le_mul_left r rp, rn])
  have allspecial : ∀ e ∈ (frame rp d (listed i)).factors, ∃ a : JointPattern.Grid.Dir, e = dir a := by
    intro e he
    obtain ⟨a, _, eq⟩ := List.mem_map.mp (List.mem_filter.mp he).1
    exact ⟨a, eq.symm⟩
  have bound := HostResourceCenters.line_center n host d (label q) (frame rp d (listed i)) (dirs r) m
    μ H hh mp nm small dirs_nonzero allspecial props.2.2 lo hi seen
  have eq : lineQuota d = coeff r (SecondGraph.slot 0 i) := by
    simp [lineQuota, coeff, SecondGraph.slot, heightOf, d, point]
  rw [eq] at bound
  change (HostTests.Test.line (label q) d (frame rp d (listed i))
    (HostLineLoad.ownMark n host H d m) (HostLineLoad.ownMark_bounds n host hh d m)).center n host (dirs r) μ + gap ≤ _
  linarith only [bound, slack]

end
end NoFourCircle.HostLineTrip
