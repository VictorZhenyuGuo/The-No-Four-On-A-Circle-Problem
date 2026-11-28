import NoFourOnACircleV3_3_HostProjection

/-! # Uniform projection bound summed over the actual host

The lines are indexed by their original lattice intercepts.  Filtering
and reranking each line preserves a disjoint partition of the permitted
sites, even when their occupancies vary arbitrarily.
-/
namespace NoFourCircle.HostAxisMass
open RootTestVariance RootTestGeometry HostKernel HostProjection SpecialRanks JointPattern.Grid
noncomputable section
open scoped BigOperators

/-- An integer intercept, encoded in a common range of length 2n. -/
def key (n : ℕ) : Key → GridPoint → ℕ
  | .row, p => p.y.toNat
  | .column, p => p.x.toNat
  | .rising, p => (p.y - p.x + (n : ℤ)).toNat
  | .falling, p => (p.y + p.x).toNat

theorem key_lt (n : ℕ) (e : Key) {p : GridPoint} (hp : p ∈ squarePoints n) :
    key n e p < 2 * n := by
  obtain ⟨px, xn, py, yn⟩ := mem_rectanglePoints_iff.mp hp
  cases e <;> simp only [key] <;> omega

theorem key_eq_iff (n : ℕ) (e : Key) {p q : GridPoint}
    (hp : p ∈ squarePoints n) (hq : q ∈ squarePoints n) :
    key n e p = key n e q ↔ parallel (dir e) p q := by
  obtain ⟨px, xn, py, yn⟩ := mem_rectanglePoints_iff.mp hp
  obtain ⟨qx, qn, qy, qyn⟩ := mem_rectanglePoints_iff.mp hq
  cases e <;> simp only [key, dir, parallel] <;> omega

def allowed (n : ℕ) (host : Finset GridPoint) : List GridPoint :=
  (squarePoints n).filter (fun p => decide (p ∈ host))

def fiber (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ) : List GridPoint :=
  (allowed n host).filter (fun p => decide (key n e p = k))

@[simp] theorem mem_fiber (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ) (p : GridPoint) :
    p ∈ fiber n host e k ↔ p ∈ squarePoints n ∧ p ∈ host ∧ key n e p = k := by
  simp only [fiber, allowed, List.mem_filter, decide_eq_true_eq]
  tauto

/-- Every nonempty part is exactly the physically defined host line, with
the same order. -/
theorem fiber_eq_line {n : ℕ} {host : Finset GridPoint} {e : Key} {k : ℕ} {p : GridPoint}
    (hp : p ∈ fiber n host e k) : fiber n host e k = line n host (dir e) p := by
  obtain ⟨board, _, pk⟩ := (mem_fiber n host e k p).mp hp
  unfold fiber allowed line lineSites
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro q hq
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [←pk, key_eq_iff n e hq board]
  have sym : parallel (dir e) q p ↔ parallel (dir e) p q := by
    unfold parallel
    constructor <;> intro h <;> linarith only [h]
  rw [sym]
  tauto

private theorem partition_lengths {α : Type} (xs : List α) (f : α → ℕ) (N : ℕ)
    (bounds : ∀ p ∈ xs, f p < N) :
    ∑ k ∈ Finset.range N, (xs.filter (fun p => decide (f p = k))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have pn := bounds p (by simp)
    have rest := ih (fun q hq => bounds q (List.mem_cons_of_mem _ hq))
    have step (k : ℕ) :
        ((p :: xs).filter (fun q => decide (f q = k))).length =
          (if f p = k then 1 else 0) + (xs.filter (fun q => decide (f q = k))).length := by
      by_cases eq : f p = k <;> simp [eq, Nat.add_comm]
    simp_rw [step]
    rw [Finset.sum_add_distrib, rest]
    simp [pn, Nat.add_comm]

/-- The reranked line lengths sum to exactly the number of permitted
sites on the board, without a uniform-density assumption. -/
theorem fiber_lengths (n : ℕ) (host : Finset GridPoint) (e : Key) :
    ∑ k ∈ Finset.range (2 * n), (fiber n host e k).length = (allowed n host).length := by
  apply partition_lengths
  intro p hp
  exact key_lt n e (List.mem_filter.mp hp).1

/-- Physical reflection mass on one intercept class. -/
def slice (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ) (s : ℤ) (H : ℚ) : ℚ :=
  let L := fiber n host e k
  sumF L (fun p => sumF L (fun q =>
    if major e p + major e q = s then rankKernel L H p q else 0))

theorem slice_bound (n : ℕ) (host : Finset GridPoint) (e : Key) (k : ℕ) (s : ℤ)
    {H : ℚ} (hh : 2 < H) :
    slice n host e k s H ≤ ((fiber n host e k).length : ℚ) + 2 * H := by
  by_cases empty : fiber n host e k = []
  · simp [slice, empty, sumF]
    linarith
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ empty
    have eq := fiber_eq_line hp
    have board := ((mem_fiber n host e k p).mp hp).1
    have actual := hostSlice_bound n host e p board s hh
    change _ ≤ _ at actual
    simpa only [hostSlice, slice, eq] using actual

/-- The total mass along an axis is at most |B|+4nH.  Its intercept s
may be chosen separately on each parallel line, so this also covers all
geometric polar-coordinate conventions for the four special directions. -/
theorem axis_bound (n : ℕ) (host : Finset GridPoint) (e : Key) (s : ℕ → ℤ)
    {H : ℚ} (hh : 2 < H) :
    (∑ k ∈ Finset.range (2 * n), slice n host e k (s k) H) ≤
      ((allowed n host).length : ℚ) + 4 * n * H := by
  have bound := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (2 * n)) =>
    slice_bound n host e k (s k) hh)
  have lengths : (∑ k ∈ Finset.range (2 * n), ((fiber n host e k).length : ℚ)) =
      ((allowed n host).length : ℚ) := by exact_mod_cast fiber_lengths n host e
  calc
    _ ≤ ∑ k ∈ Finset.range (2 * n), (((fiber n host e k).length : ℚ) + 2 * H) := bound
    _ = _ := by rw [Finset.sum_add_distrib, lengths]; simp; ring

/-- For a genuine host subset of the board, no sites are lost by the
ambient-board filter. -/
theorem allowed_length (n : ℕ) (host : Finset GridPoint)
    (inside : ∀ p ∈ host, p ∈ squarePoints n) : (allowed n host).length = host.card := by
  have nd : (allowed n host).Nodup := (gridRows_nodup n 0 n).sublist List.filter_sublist
  have eq : (allowed n host).toFinset = host := by
    ext p
    simp only [List.mem_toFinset, allowed, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hp => ⟨inside p hp, hp⟩⟩
  exact (List.toFinset_card_of_nodup nd).symm.trans (congrArg Finset.card eq)

/-- The manuscript's normalized host bound: τ is at most ρ+4H/n,
where ρ=|B|/n² and the sum uses the actual reranked host kernels. -/
theorem normalized_axis_bound (n : ℕ) (np : 0 < n) (host : Finset GridPoint)
    (inside : ∀ p ∈ host, p ∈ squarePoints n) (e : Key) (s : ℕ → ℤ)
    {H : ℚ} (hh : 2 < H) :
    (∑ k ∈ Finset.range (2 * n), slice n host e k (s k) H) / (n : ℚ)^2 ≤
      (host.card : ℚ) / (n : ℚ)^2 + 4 * H / n := by
  have bound := axis_bound n host e s hh
  rw [allowed_length n host inside] at bound
  have nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr np.ne'
  calc
    _ ≤ ((host.card : ℚ) + 4 * n * H) / (n : ℚ)^2 :=
      div_le_div_of_nonneg_right bound (sq_nonneg (n : ℚ))
    _ = _ := by field_simp

end
end NoFourCircle.HostAxisMass
