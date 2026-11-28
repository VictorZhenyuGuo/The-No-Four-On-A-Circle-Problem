import NoFourOnACircleV3_3_HostTests

/-! # Conditional clipping-family bounds on the actual host law

Occupied line records are indexed only by allowed old partners.  Their
mutual exclusion is inherited from the original heavy-line matching,
so an arbitrarily long perforated line still costs one variance bound.
-/
namespace NoFourCircle.HostClipping
open RootTestVariance RootTestGeometry RowConditional OldHistoryClipping HostTests
noncomputable section

theorem family_bound {β : Type} (js : List β) (pins : β → List GridPoint) {H μ eps : ℚ}
    (tests : β → Test H) (n : ℕ) (host : Finset GridPoint) (heavy I : List GridPoint)
    (L : FiniteLaw GridPoint) (cut : ℕ) (hn : 1 ≤ n) (hh : 2 < H) (hm : 0 ≤ μ ∧ μ ≤ 1)
    (he : 0 ≤ eps ∧ 2 * eps ≤ 1) (small : (n : ℚ) * μ ≤ 1)
    (nz : ∀ d ∈ heavy, d.x ≠ 0 ∨ d.y ≠ 0)
    (support : ∀ o ∈ L.outcomes, gridOK n heavy o = true) (source : SourceLaw L (gridOK n heavy) μ eps cut)
    (pos : 0 < inclusion L I) (nd : ∀ j ∈ js, (joinSupports I (pins j)).Nodup)
    (length : ∀ j ∈ js, (joinSupports I (pins j)).length + 10 ≤ cut)
    (exclusive : ∀ o ∈ (conditionalLaw L I pos).outcomes, sumF js (fun j => occurs (pins j) o) ≤ 1)
    (gap V : ℚ) (gp : 0 < gap) (vp : 0 ≤ V)
    (budget : ∀ j ∈ js, (tests j).cost n heavy (joinSupports I (pins j)) μ eps ≤ V) :
    mean (conditionalLaw L I pos) (fun o => if js.any (fun j => OldHistoryClipping.held (pins j) o &&
      decide ((tests j).center n host heavy μ + gap ≤ (tests j).value n host o)) then 1 else 0) ≤ V / gap^2 := by
  apply family_clipping (conditionalLaw L I pos) js pins (fun j => (tests j).value n host)
    (fun j => (tests j).center n host heavy μ) gap V gp vp exclusive
  intro j hj prior
  rw [nested_mean L I (pins j) pos prior]
  exact ((tests j).variance n host heavy _ L cut hn hh hm he small nz (nd j hj) (length j hj)
    support source (joint_prior L I (pins j) pos prior)).trans (budget j hj)

inductive Resources (n : ℕ) (host : Finset GridPoint) (heavy : List GridPoint) (H : ℚ)
  | fixed (test : Test H)
  | partners (root direction : GridPoint) (heavyDirection : direction ∈ heavy)
      (test : GridPoint → Test H)

def Resources.probes {n host heavy H} : Resources n host heavy H → List (List GridPoint × Test H)
  | .fixed test => [([], test)]
  | .partners root d _ test => (HostKernel.line n host d root).map (fun u => ([u], test u))

def Resources.trips {n host heavy H} (r : Resources n host heavy H) (μ gap : ℚ) (o : List GridPoint) : Bool :=
  r.probes.any (fun j => OldHistoryClipping.held j.1 o && decide (j.2.center n host heavy μ + gap ≤ j.2.value n host o))

private theorem filtered_le {α : Type} (xs : List α) (keep : α → Bool) (f : α → ℚ)
    (nn : ∀ x ∈ xs, 0 ≤ f x) : sumF (xs.filter keep) f ≤ sumF xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => nn y (.tail _ hy))
    cases eq : keep x <;> simp only [List.filter_cons, eq, Bool.false_eq_true, if_false,
      if_true, sumF, List.map_cons, List.sum_cons] at *
    · linarith only [tail, nn x (.head _)]
    · linarith only [tail]

theorem Resources.exclusive {n host heavy H} (r : Resources n host heavy H) (o : List GridPoint)
    (ok : gridOK n heavy o = true) : sumF r.probes (fun j => occurs j.1 o) ≤ 1 := by
  cases r with
  | fixed t => simp [Resources.probes, sumF, occurs]
  | partners root d hd test =>
    change sumF ((HostKernel.line n host d root).map (fun u => ([u], test u))) (fun j => occurs j.1 o) ≤ 1
    simp only [sumF, List.map_map, Function.comp_def]
    change sumF (HostKernel.line n host d root) (fun u => occurs [u] o) ≤ 1
    apply LE.le.trans (filtered_le _ _ _ (by intro u _; unfold occurs; split <;> norm_num))
    exact heavy_partners_exclusive n heavy d root hd o ok

theorem Resources.pins_inside {n host heavy H} (r : Resources n host heavy H)
    {j : List GridPoint × Test H} (hj : j ∈ r.probes) : ∀ p ∈ j.1, p ∈ host := by
  cases r with
  | fixed t => simp [Resources.probes] at hj; subst j; simp
  | partners root d hd test =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hj
    intro p hp
    have eq : p = u := by simpa using hp
    rw [eq]
    exact ((HostKernel.mem_line ..).mp hu).2.2

theorem Resources.trips_restrict {n host heavy H} (r : Resources n host heavy H)
    (μ gap : ℚ) (o : List GridPoint) :
    r.trips μ gap (HostSource.restrictOutcome host o) = r.trips μ gap o := by
  have pointwise (j : List GridPoint × Test H) (hj : j ∈ r.probes) :
      (OldHistoryClipping.held j.1 (HostSource.restrictOutcome host o) &&
        decide (j.2.center n host heavy μ + gap ≤ j.2.value n host (HostSource.restrictOutcome host o))) =
      (OldHistoryClipping.held j.1 o && decide (j.2.center n host heavy μ + gap ≤ j.2.value n host o)) := by
    have held_eq : OldHistoryClipping.held j.1 (HostSource.restrictOutcome host o) = OldHistoryClipping.held j.1 o := by
      apply Bool.eq_iff_iff.mpr
      simp only [OldHistoryClipping.held, List.all_eq_true, decide_eq_true_eq, HostSource.mem_restrictOutcome]
      exact ⟨fun h p hp => (h p hp).1, fun h p hp => ⟨h p hp, r.pins_inside hj p hp⟩⟩
    rw [held_eq, j.2.restrict]
  apply Bool.eq_iff_iff.mpr
  simp only [Resources.trips, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, (pointwise j hj) ▸ h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, hj, (pointwise j hj).symm ▸ h⟩

private theorem two_events (a b : Bool) : (if a || b then (1 : ℚ) else 0) ≤
    (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> norm_num

/-- Uniform union bound over a chosen family of actual masked resource
tests, before passing to the restricted history space. -/
theorem many_resources {H μ eps : ℚ} (n : ℕ) (host : Finset GridPoint) (heavy I : List GridPoint)
    (families : List (Resources n host heavy H)) (L : FiniteLaw GridPoint) (cut : ℕ)
    (hn : 1 ≤ n) (hh : 2 < H) (hm : 0 ≤ μ ∧ μ ≤ 1) (he : 0 ≤ eps ∧ 2 * eps ≤ 1)
    (small : (n : ℚ) * μ ≤ 1) (nz : ∀ d ∈ heavy, d.x ≠ 0 ∨ d.y ≠ 0)
    (support : ∀ o ∈ L.outcomes, gridOK n heavy o = true) (source : SourceLaw L (gridOK n heavy) μ eps cut)
    (pos : 0 < inclusion L I)
    (nd : ∀ r ∈ families, ∀ q ∈ r.probes, (joinSupports I q.1).Nodup)
    (length : ∀ r ∈ families, ∀ q ∈ r.probes, (joinSupports I q.1).length + 10 ≤ cut)
    (gap V : ℚ) (gp : 0 < gap) (vp : 0 ≤ V)
    (budget : ∀ r ∈ families, ∀ q ∈ r.probes, q.2.cost n heavy (joinSupports I q.1) μ eps ≤ V) :
    mean (conditionalLaw L I pos) (fun o => if families.any (fun r => r.trips μ gap o) then 1 else 0) ≤
      (families.length : ℚ) * (V / gap^2) := by
  let M := conditionalLaw L I pos
  have each (r) (mem : r ∈ families) : mean M (fun o => if r.trips μ gap o then 1 else 0) ≤ V / gap^2 := by
    apply family_bound r.probes Prod.fst Prod.snd n host heavy I L cut hn hh hm he small nz support source pos
      (nd r mem) (length r mem) _ gap V gp vp (budget r mem)
    intro o ho
    exact r.exclusive o (support o (List.mem_filter.mp ho).1)
  clear budget length nd
  induction families with
  | nil => simp [mean, sumF]
  | cons r rs ih =>
    have one := each r (by simp)
    have rest := ih (fun a ha => each a (.tail _ ha))
    let a := fun o => if r.trips μ gap o then (1 : ℚ) else 0
    let b := fun o => if rs.any (fun j => j.trips μ gap o) then (1 : ℚ) else 0
    have bound := OldHistoryClipping.mean_le M
      (fun o => if (r :: rs).any (fun j => j.trips μ gap o) then (1 : ℚ) else 0)
      (fun o => a o + b o) (by
        intro o _
        dsimp only [a, b]
        simp only [List.any_cons]
        exact two_events _ _)
    rw [mean_plus] at bound
    change mean M a ≤ V / gap^2 at one
    change mean M b ≤ (rs.length : ℚ) * (V / gap^2) at rest
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [bound, one, rest]

/-- The probability bound holds on the actual restricted first-layer law
used by the host sampler, conditioned on any prescribed host pins. -/
theorem host_many_resources {H μ eps : ℚ} (n : ℕ) (host : Finset GridPoint) (heavy I : List GridPoint)
    (families : List (Resources n host heavy H)) (L : FiniteLaw GridPoint) (cut : ℕ)
    (hn : 1 ≤ n) (hh : 2 < H) (hm : 0 ≤ μ ∧ μ ≤ 1) (he : 0 ≤ eps ∧ 2 * eps ≤ 1)
    (small : (n : ℚ) * μ ≤ 1) (nz : ∀ d ∈ heavy, d.x ≠ 0 ∨ d.y ≠ 0)
    (support : ∀ o ∈ L.outcomes, gridOK n heavy o = true) (source : SourceLaw L (gridOK n heavy) μ eps cut)
    (inside : ∀ p ∈ I, p ∈ host) (pos : 0 < inclusion L I)
    (nd : ∀ r ∈ families, ∀ q ∈ r.probes, (joinSupports I q.1).Nodup)
    (length : ∀ r ∈ families, ∀ q ∈ r.probes, (joinSupports I q.1).length + 10 ≤ cut)
    (gap V : ℚ) (gp : 0 < gap) (vp : 0 ≤ V)
    (budget : ∀ r ∈ families, ∀ q ∈ r.probes, q.2.cost n heavy (joinSupports I q.1) μ eps ≤ V) :
    mean (conditionalLaw (HostSource.restrictLaw host L) I
      (by rw [HostSource.inclusion_restrict_of_subset host L I inside]; exact pos))
      (fun o => if families.any (fun r => r.trips μ gap o) then 1 else 0) ≤
      (families.length : ℚ) * (V / gap^2) := by
  rw [conditional_restrict host L I inside pos _ (by
    intro o
    have same : families.any (fun r => r.trips μ gap (HostSource.restrictOutcome host o)) =
        families.any (fun r => r.trips μ gap o) :=
      List.any_congr rfl (fun r => r.trips_restrict μ gap o)
    rw [same])]
  exact many_resources n host heavy I families L cut hn hh hm he small nz support source pos nd length gap V gp vp budget

end
end NoFourCircle.HostClipping
