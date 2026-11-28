import NoFourOnACircleV3_3_HostLineTrip
import NoFourOnACircleV3_3_HostAxisClipping
import NoFourOnACircleV3_2_ClippingFamilies

/-! # Coverage of every actual host clipping rejection -/
namespace NoFourCircle.HostClippingFamilies
open FirstLineGraph FirstDirections FirstSource RootTestGeometry RootTestVariance
open JointPattern.Grid OldHistoryClipping SecondMatching RowConditional PaperScale SecondGraph
open HostClipping HostLineTrip
noncomputable section
attribute [local instance] Classical.propDecidable

def clippedAt {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H σ : ℚ) (Q : List (Site n)) :=
  Q.any (fun q => decide (q ∉ old ∧ q ∉ HostSecondSampler.eligible host old H σ))

def groups {n r : ℕ} (rp : 1 ≤ r) (host : Finset GridPoint) (H : ℚ) (hh : 2 < H)
    (Q : List (Site n)) : List (HostClipping.Resources n host (dirs r) H) :=
  Q.flatMap fun p => (List.finRange (inventory r).length).flatMap fun i =>
    [HostLineTrip.emptyFamily rp host H hh p i, HostLineTrip.occupiedFamily rp host H hh p i,
      HostAxisClipping.family n r host rp H hh p i]

private theorem per_site {n r : ℕ} (rp : 1 ≤ r) (host : Finset GridPoint) (H : ℚ) (hh : 2 < H)
    (Q : List (Site n)) (q : Site n) (hq : q ∈ Q) (i : Dir r) :
    ∀ t ∈ [HostLineTrip.emptyFamily rp host H hh q i, HostLineTrip.occupiedFamily rp host H hh q i,
      HostAxisClipping.family n r host rp H hh q i], t ∈ groups rp host H hh Q := by
  intro t ht
  exact List.mem_flatMap.mpr ⟨q, hq, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ht⟩⟩

theorem count_groups {n r : ℕ} (rp : 1 ≤ r) (host : Finset GridPoint) (H : ℚ) (hh : 2 < H)
    (Q : List (Site n)) : (groups rp host H hh Q).length = 3 * (inventory r).length * Q.length := by
  have per (q : Site n) (is : List (Dir r)) :
      (is.flatMap fun i => [HostLineTrip.emptyFamily rp host H hh q i, HostLineTrip.occupiedFamily rp host H hh q i,
        HostAxisClipping.family n r host rp H hh q i]).length = 3 * is.length := by simp [Nat.mul_comm]
  induction Q with
  | nil => simp [groups]
  | cons q Q ih =>
    change (_ ++ groups rp host H hh Q).length = _
    rw [List.length_append, per, List.length_finRange, ih, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-- Every rejected allowed queried site overloads one of the three
proved empty-line, occupied-line or axis resource test families. -/
theorem clipping_covered {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (old : Finset (Site n)) (o : List GridPoint) (image : old.image label = o.toFinset)
    (inside : o.toFinset ⊆ host) (legal : compatible n (dirs (R n)).toFinset o.toFinset)
    (Q : List (Site n)) (allowed : ∀ q ∈ Q, label q ∈ host) (H μ σ gap : ℚ)
    (hh : 2 < H) (mp : 0 ≤ μ) (nm : (n : ℚ) * μ ≤ 1) (small : μ * H ≤ 1)
    (dummy : ∀ i : Dir (R n), W H ≤ (1 + σ) * coeff (R n) (slot 1 i) * n)
    (slack : ∀ i : Role (R n), centerError (dirs (R n)) H + gap ≤ σ * (coeff (R n) i * n))
    (bad : clippedAt host old H σ Q = true) : (groups win.positiveR host H hh Q).any (fun g => g.trips μ gap o) = true := by
  obtain ⟨q, hq, b⟩ := List.any_eq_true.mp bad
  obtain ⟨out, miss⟩ := of_decide_eq_true b
  have cq : q ∈ HostSecondSampler.candidates host old :=
    List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true ⟨out, allowed q hq⟩⟩
  have absent : ¬((G₂ n old).verticesOf q).all (fun v => decide
      (weightLoad (G₂ n old) (HostSecondSampler.candidates host old) (HostSecondSampler.rootWeight host H old) v ≤
        (1 + σ) * coeff (R n) ((G₂ n old).vertexType v) * n)) = true := by
    intro all
    exact miss (List.mem_filter.mpr ⟨cq, all⟩)
  obtain ⟨v, hv, over⟩ : ∃ v ∈ (G₂ n old).verticesOf q,
      (1 + σ) * coeff (R n) ((G₂ n old).vertexType v) * n <
        weightLoad (G₂ n old) (HostSecondSampler.candidates host old) (HostSecondSampler.rootWeight host H old) v := by
    by_contra! h
    apply absent
    exact List.all_eq_true.mpr (fun v hv => decide_eq_true (h v hv))
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
  have id (k : Role (R n)) (p : Site n) : (G₂ n old).vertexType (vertex k p) = k := by
    change (finProdFinEquiv.symm (finProdFinEquiv (k,p))).1 = k
    rw [Equiv.symm_apply_apply]
  rw [id] at over
  obtain ⟨⟨k,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  have trip := per_site win.positiveR host H hh Q q hq i
  apply List.any_eq_true.mpr
  fin_cases k
  · change _ < HostLineLoad.loadAt host old H q (slot 0 i) at over
    rcases HostLineTrip.line_trips win.positiveR host old o image inside legal q out i H μ σ gap hh
      (fun v recOK => HostLineTrip.line_limits win.positiveR (window_radius win hn) host H μ σ gap hh mp nm small
        _ _ v recOK (slack _)) over with left | right
    · exact ⟨_, trip _ (by simp), left⟩
    · exact ⟨_, trip _ (by simp), right⟩
  · have good := HostAxisClipping.overload_trips win.positiveR (window_radius win hn) host old o image inside legal
      q i H μ σ gap hh mp nm small (dummy i) (slack _) over
    exact ⟨_, trip _ (by simp), good⟩

end
end NoFourCircle.HostClippingFamilies
