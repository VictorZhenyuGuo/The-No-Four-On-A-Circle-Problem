import NoFourOnACircleV3_3_HostFreePattern

/-! # Joint free-and-frozen averaging on the arbitrary host

The kernel factors below are the reranked kernels on B.  Frozen marks
and all free factors are averaged on one common first-layer probability
space.  The estimate is absolute, so it remains valid at zero kernels.
-/
namespace NoFourCircle.HostPattern
open RootTestVariance RootTestGeometry JointPattern JointPattern.Grid HostKernel HostFreePattern
noncomputable section
open scoped BigOperators

def allWeight (n : ℕ) (host : Finset GridPoint) (H : ℚ) (M : Finset GridPoint) (ls : List Line) :=
  weight M (ls.map (slot n host H))

def pinnedKernel (n : ℕ) (host : Finset GridPoint) (H : ℚ) : List (Line × GridPoint) → ℚ
  | [] => 1
  | (l, u) :: ls => kernel n host H (dir l.direction) l.root u * pinnedKernel n host H ls

private theorem weight_perm (M : Finset GridPoint) {a b : List (Slot GridPoint)} (h : a.Perm b) :
    weight M a = weight M b := by
  induction h with
  | nil => rfl
  | cons l h ih => simp only [weight, ih]
  | swap l t ls => simp only [weight]; ring
  | trans h g ih ig => exact ih.trans ig

private theorem frozen_line {n ds M} (host : Finset GridPoint) (l : Line) (H : ℚ) (u : GridPoint)
    (legal : compatible n ds M) (hd : dir l.direction ∈ ds) (hu : u ∈ l.carrier n)
    (um : u ∈ M) (allowed : u ∈ host) (ne : u ≠ l.root) :
    1 + ∑ x ∈ (slot n host H l).line, (slot n host H l).coeff x * event M {x} =
      kernel n host H (dir l.direction) l.root u := by
  have one {a b : GridPoint} (ha : a ∈ l.carrier n ∩ M) (hb : b ∈ l.carrier n ∩ M) : a = b :=
    Finset.card_le_one_iff.mp (matched_carrier l hd legal) ha hb
  change 1 + ∑ x ∈ l.carrier n,
    (if x ∈ host then if x = l.root then 0 else kernel n host H (dir l.direction) l.root x - 1 else 0) * event M {x} = _
  rw [Finset.sum_eq_single_of_mem u hu]
  · simp [event, um, allowed, ne]
  · intro x hx hne
    have ex : x ∉ M := fun h => hne (one (Finset.mem_inter.mpr ⟨hx, h⟩) (Finset.mem_inter.mpr ⟨hu, um⟩))
    simp [event, ex]

private theorem frozen_history {n ds M} (host : Finset GridPoint) (H : ℚ)
    (pinned : List (Line × GridPoint)) (free : List Line) (legal : compatible n ds M)
    (pins : ∀ s ∈ pinned, dir s.1.direction ∈ ds ∧ s.2 ∈ s.1.carrier n ∧ s.2 ∈ M ∧
      s.2 ∈ host ∧ s.2 ≠ s.1.root) :
    allWeight n host H M (pinned.map Prod.fst ++ free) =
      pinnedKernel n host H pinned * allWeight n host H M free := by
  induction pinned with
  | nil => simp [allWeight, pinnedKernel]
  | cons s ss ih =>
    obtain ⟨l, u⟩ := s
    obtain ⟨hd, hu, um, allowed, ne⟩ := pins _ (.head _)
    have t := ih (fun s hs => pins s (.tail _ hs))
    simp only [List.map_cons, List.cons_append, pinnedKernel, allWeight, weight] at t ⊢
    rw [frozen_line host l H u legal hd hu um allowed ne, t]
    ring

theorem pinning_identity {Ω : Type*} (n : ℕ) (host ds : Finset GridPoint)
    (out : Finset Ω) (w : Ω → ℚ) (chosen : Ω → Finset GridPoint)
    (legal : ∀ o ∈ out, compatible n ds (chosen o)) (H : ℚ)
    (E : Finset GridPoint) (all free : List Line) (pinned : List (Line × GridPoint))
    (decomp : all.Perm (pinned.map Prod.fst ++ free))
    (pins : ∀ s ∈ pinned, dir s.1.direction ∈ ds ∧ s.2 ∈ s.1.carrier n ∧ s.2 ∈ E ∧
      s.2 ∈ host ∧ s.2 ≠ s.1.root) :
    (∑ o ∈ out, w o * event (chosen o) E * allWeight n host H (chosen o) all) =
      pinnedKernel n host H pinned *
        (∑ o ∈ out, w o * event (chosen o) E * allWeight n host H (chosen o) free) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o ho
  by_cases h : E ⊆ chosen o
  · have perm := weight_perm (chosen o) (decomp.map (slot n host H))
    change allWeight n host H (chosen o) all = allWeight n host H (chosen o) _ at perm
    rw [perm, frozen_history host H pinned free (legal o ho) (by
      intro s hs
      obtain ⟨ds, cs, e, allowed, ne⟩ := pins s hs
      exact ⟨ds, cs, h e, allowed, ne⟩)]
    ring
  · simp [event, h]

theorem pin_bounds (n : ℕ) (host : Finset GridPoint) {H : ℚ} (hh : 2 < H)
    (pins : List (Line × GridPoint)) :
    0 ≤ pinnedKernel n host H pins ∧ pinnedKernel n host H pins ≤ H^pins.length := by
  induction pins with
  | nil => simp [pinnedKernel]
  | cons s ss ih =>
    obtain ⟨l, u⟩ := s
    obtain ⟨nonneg, cap⟩ := host_kernel_bounds n host hh (dir l.direction) l.root u
    simp only [pinnedKernel, List.length_cons, pow_succ]
    refine ⟨mul_nonneg nonneg ih.1, ?_⟩
    rw [mul_comm (H^ss.length)]
    exact mul_le_mul cap ih.2 ih.1 (by linarith)

/-- Simultaneous frozen/free averaging at all four lines of every query
root.  All prescribed old points belong to the host. -/
theorem four_direction_joint {Ω : Type*} (n cap : ℕ) (host ds : Finset GridPoint)
    (nonzero : ∀ d ∈ ds, d.x ≠ 0 ∨ d.y ≠ 0) (specials : ∀ d, dir d ∈ ds)
    (out : Finset Ω) (w : Ω → ℚ) (chosen : Ω → Finset GridPoint)
    (w0 : ∀ o ∈ out, 0 ≤ w o) (valid : ∀ o ∈ out, compatible n ds (chosen o))
    (μ H eps : ℚ) (mp : 0 ≤ μ) (hh : 2 < H) (ep : 0 ≤ eps) (es : eps ≤ 1)
    (sizeMu : (n : ℚ) * μ ≤ 1) (small : μ * H ≤ 1)
    (uniform : ∀ E : Finset GridPoint, E.card ≤ cap → compatible n ds E →
      |marginal out w chosen E - μ^E.card| ≤ eps * μ^E.card)
    (E : Finset GridPoint) (Q : List GridPoint) (ok : compatible n ds E) (allowed : E ⊆ host)
    (roots : ∀ q ∈ Q, q ∈ squarePoints n ∧ q ∈ host ∧ q ∉ E)
    (pairs : (Q.flatMap rootLines).Pairwise distinctLines) (limit : E.card + (Q.flatMap rootLines).length ≤ cap) :
    let lines := Q.flatMap rootLines
    let (pinned, free) := splitLines n E lines
    |(∑ o ∈ out, w o * event (chosen o) E * allWeight n host H (chosen o) lines) -
      μ^E.card * pinnedKernel n host H pinned| ≤
      H^pinned.length * μ^E.card * ((1 + H)^free.length *
        (eps + free.length * (3 * (cap * (ds.card + 1 + 1) : ℕ) * H * μ)) + free.length * (μ * H)) := by
  classical
  let lines := Q.flatMap rootLines
  let pinned := (splitLines n E lines).1
  let free := (splitLines n E lines).2
  obtain ⟨perm, pi, fr, sub⟩ := split_spec n E lines
  have rr (l) (hl : l ∈ lines) : l.root ∈ squarePoints n ∧ l.root ∈ host ∧ l.root ∉ E := by
    obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
    have root : l.root = q := by obtain ⟨d, _, rfl⟩ := List.mem_map.mp hl; rfl
    rw [root]
    exact roots _ hq
  have pins (s : Line × GridPoint) (hs : s ∈ pinned) :
      dir s.1.direction ∈ ds ∧ s.2 ∈ s.1.carrier n ∧ s.2 ∈ E ∧ s.2 ∈ host ∧ s.2 ≠ s.1.root := by
    obtain ⟨mem, hc, he⟩ := pi _ hs
    exact ⟨specials _, hc, he, allowed he, fun e => (rr _ mem).2.2 (e ▸ he)⟩
  have id := pinning_identity n host ds out w chosen valid H E lines free pinned perm pins
  have fin : E.card + free.length ≤ cap := (Nat.add_le_add_left sub.length_le _).trans limit
  have result := free_joint n cap host ds nonzero out w chosen w0 valid μ H eps mp hh ep es sizeMu small uniform
    free (fun l hl => ⟨(rr _ (fr _ hl).1).1, (rr _ (fr _ hl).1).2.1⟩)
    (fun _ _ => specials _) (pairs.sublist sub) E ok (fun l hl => (fr _ hl).2) fin
  dsimp only
  change |(∑ o ∈ out, w o * event (chosen o) E * allWeight n host H (chosen o) lines) -
    μ^E.card * pinnedKernel n host H pinned| ≤ _
  rw [id, mul_comm (μ^E.card), ←mul_sub, abs_mul, abs_of_nonneg (pin_bounds n host hh pinned).1]
  refine (mul_le_mul (pin_bounds n host hh pinned).2 result (abs_nonneg _) (pow_nonneg (by linarith : 0 ≤ H) _)).trans_eq ?_
  ring

/-- All host-weight factors depend only on the actual restricted matching. -/
theorem weight_restrict (n : ℕ) (host : Finset GridPoint) (H : ℚ) (M : Finset GridPoint) (ls : List Line) :
    allWeight n host H (M ∩ host) ls = allWeight n host H M ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change (1 + ∑ x ∈ l.carrier n, (slot n host H l).coeff x * event (M ∩ host) {x}) *
      allWeight n host H (M ∩ host) ls =
      (1 + ∑ x ∈ l.carrier n, (slot n host H l).coeff x * event M {x}) * allWeight n host H M ls
    rw [ih]
    congr 2
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ host <;> simp [slot, event, hx]

/-- Exact transfer of every simultaneous weighted query from the latent
full-square law to its actual host restriction. -/
theorem mean_restrict (n : ℕ) (host : Finset GridPoint) (H : ℚ) (L : FiniteLaw GridPoint)
    (I : List GridPoint) (inside : ∀ p ∈ I, p ∈ host) (ls : List Line) :
    mean (HostSource.restrictLaw host L) (fun o => occurs I o * allWeight n host H o.toFinset ls) =
      mean L (fun o => occurs I o * allWeight n host H o.toFinset ls) := by
  rw [HostSource.mean_restrict]
  simp_rw [HostSource.occurs_restrict_of_subset host I _ inside]
  simp only [HostSource.restrictOutcome, Finset.toList_toFinset, weight_restrict]

end
end NoFourCircle.HostPattern
