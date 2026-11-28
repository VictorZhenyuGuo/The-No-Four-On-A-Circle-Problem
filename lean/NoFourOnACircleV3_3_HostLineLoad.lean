import NoFourOnACircleV3_3_HostFactors
import NoFourOnACircleV3_2_LineClip

/-! # Actual host graph line loads are bounded by the masked tests -/
namespace NoFourCircle.HostLineLoad
open FirstLineGraph FirstDirections FirstSource RootTestGeometry RootTestVariance
open AxisAssignments AxisAssignments.AllLine JointPattern.Grid SecondGraph
open OldHistoryClipping SecondMatching HostTests HostFactors
noncomputable section
attribute [local instance] Classical.propDecidable

def ownMark (n : ℕ) (host : Finset GridPoint) (H : ℚ) (d : GridPoint)
    (mark : Option GridPoint) (p : GridPoint) : ℚ :=
  match mark with
  | none => 1
  | some u => HostKernel.kernel n host H d p u

theorem ownMark_bounds (n : ℕ) (host : Finset GridPoint) {H : ℚ} (hh : 2 < H)
    (d : GridPoint) (mark : Option GridPoint) (p : GridPoint) :
    0 ≤ ownMark n host H d mark p ∧ ownMark n host H d mark p ≤ H := by
  cases mark with
  | none => exact ⟨by norm_num [ownMark], by dsimp only [ownMark]; linarith⟩
  | some u => exact HostKernel.host_kernel_bounds n host hh d p u

def lineTestFor {n r : ℕ} (rp : 1 ≤ r) (host : Finset GridPoint) (H : ℚ) (hh : 2 < H)
    (q : Site n) (i : Dir r) (mark : Option GridPoint) : HostTests.Test H :=
  let d := point (direction r i)
  .line (label q) d (frame rp d (listed i))
    (ownMark n host H d (if d ∈ four then mark else none))
    (ownMark_bounds n host hh d _)

def loadAt {n r : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H : ℚ) (q : Site n) (i : Role r) :=
  weightLoad (secondGraph r old) (HostSecondSampler.candidates host old)
    (HostSecondSampler.rootWeight host H old) (vertex i (key r old i q))

def activeSites {n r : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (q : Site n) (i : Role r) :=
  (HostSecondSampler.candidates host old).filter (fun p => decide (key r old i p = key r old i q))

theorem load_sites {n r : ℕ} (host : Finset GridPoint) (old : Finset (Site n))
    (H : ℚ) (q : Site n) (i : Role r) :
    loadAt host old H q i = sumF (activeSites host old q i) (HostSecondSampler.rootWeight host H old) := by
  have iff (p : Site n) : vertex i (key r old i q) ∈ (secondGraph r old).verticesOf p ↔
      key r old i p = key r old i q := by
    change vertex i (key r old i q) ∈ (graph (key r old)).verticesOf p ↔ _
    rw [incident]
    simp only [vertex, Equiv.symm_apply_apply]
  unfold loadAt weightLoad meanLoad activeSites sumF
  simp only [decide_eq_true_eq, iff]
  generalize HostSecondSampler.candidates host old = xs
  induction xs with
  | nil => rfl
  | cons p ps ih => by_cases h : key r old i p = key r old i q <;> simp [h, ih]

/-- Each real host line-slot load is dominated by the exact masked
polynomial whose conditional variance has already been proved. -/
theorem line_load {n r : ℕ} (rp : 1 ≤ r) (host : Finset GridPoint) (old : Finset (Site n))
    (o : List GridPoint) (image : old.image label = o.toFinset) (inside : o.toFinset ⊆ host)
    (legal : compatible n (dirs r).toFinset o.toFinset) (q : Site n) (qout : q ∉ old)
    (i : Dir r) (H : ℚ) (hh : 2 < H) :
    loadAt host old H q (SecondGraph.slot 0 i) ≤
      (lineTestFor rp host H hh q i ((partner old (direction r i) q).map label)).value n host o := by
  let a := direction r i
  let d := point a
  let xs := activeSites host old q (SecondGraph.slot 0 i)
  let ys := lineSites n d (label q)
  let record := if d ∈ four then (partner old a q).map label else none
  let own := ownMark n host H d record
  let val := fun y => lineOwn host own y *
    products (fun e => 1 + lineMoment n (fun r => maskedKernel n host H r.1) o (y,y) e) (free d)
  have sp (e) : dir e ∈ (dirs r).toFinset := List.mem_toFinset.mpr (dirs_special rp e)
  have aligned {p : Site n} (h : p ∈ xs) : intercept a p = intercept a q :=
    (line_key old i p q).mp (of_decide_eq_true (List.mem_filter.mp h).2)
  have absent {p : Site n} (h : p ∈ xs) : p ∉ old :=
    (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2).1
  have allowed {p : Site n} (h : p ∈ xs) : label p ∈ host :=
    (of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2).2
  have ndd : xs.Nodup := ((List.nodup_finRange _).sublist List.filter_sublist).sublist List.filter_sublist
  have inc (p) (h : p ∈ xs) : label p ∈ ys := by
    apply List.mem_filter.mpr
    refine ⟨(board_label n _).2 ⟨p,rfl⟩, decide_eq_true ?_⟩
    have eq := aligned h
    dsimp only [d, point, parallel, label]
    unfold intercept at eq
    linarith only [eq]
  rw [load_sites]
  change sumF xs (HostSecondSampler.rootWeight host H old) ≤ sumF ys val
  apply contribute xs ys label _ _ (ndd.map label_inj) ((gridRows_nodup n 0 n).sublist List.filter_sublist) inc
  · intro p he
    apply le_of_eq
    rw [HostFactors.factored_root host old o image inside (dirs r).toFinset legal sp p d H (label p)]
    change _ = lineOwn host own (label p) * _
    rw [lineOwn, if_pos (allowed he)]
    congr 1
    by_cases hd : d ∈ four
    · simp only [if_pos hd, own, record, HostFactors.dirFactor, HostSecondSampler.rootFactor]
      change (match partner old a p with | none => 1 | some u => HostKernel.kernel n host H d (label p) (label u)) = _
      rw [line_partner old a p q (absent he) qout (aligned he)]
      cases y : partner old a q <;> rfl
    · simp [hd, own, record, ownMark]
  · intro y hy
    have positive : 0 ≤ lineOwn host own y := by
      unfold lineOwn
      split
      · exact (ownMark_bounds n host hh d record y).1
      · rfl
    exact mul_nonneg positive (HostFactors.free_nonneg host old o image inside _ legal sp y
      (List.mem_filter.mp hy).1 d H hh y)

end
end NoFourCircle.HostLineLoad
