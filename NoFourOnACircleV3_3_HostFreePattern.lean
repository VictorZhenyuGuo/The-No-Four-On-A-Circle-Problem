import NoFourOnACircleV3_3_HostKernel
import NoFourOnACircleV3_2_FullPattern

/-! # Joint first-layer averaging for reranked host kernels

A full-square first matching is used as a latent law.  Coefficients outside
the host are zero, so the resulting polynomial depends only on its actual
restriction to the host.  Keeping the full geometric carrier also keeps
the proved intersection and heavy-conflict bounds valid.
-/
namespace NoFourCircle.HostFreePattern
open RootTestVariance RootTestGeometry JointPattern JointPattern.Grid HostKernel
noncomputable section
open scoped BigOperators

/-- The line stays geometrically complete; unavailable marks have zero
coefficient in the host polynomial. -/
def slot (n : ℕ) (host : Finset GridPoint) (H : ℚ) (l : Line) : Slot GridPoint :=
  ⟨l.carrier n, fun x => if x ∈ host then
    if x = l.root then 0 else kernel n host H (dir l.direction) l.root x - 1 else 0⟩

theorem coeff_bound (n : ℕ) (host : Finset GridPoint) {H : ℚ} (hh : 2 < H)
    (l : Line) (x : GridPoint) : |(slot n host H l).coeff x| ≤ H := by
  dsimp only [slot]
  split
  · split
    · simp only [abs_zero]; linarith
    · have h := host_kernel_bounds n host hh (dir l.direction) l.root x
      rw [abs_le]
      constructor <;> linarith only [hh, h.1, h.2]
  · simp only [abs_zero]; linarith

theorem slot_factor (n : ℕ) (host : Finset GridPoint) (l : Line)
    (board : l.root ∈ squarePoints n) (allowed : l.root ∈ host)
    {H μ : ℚ} (hh : 2 < H) (mp : 0 ≤ μ) :
    1 - μ * H ≤ 1 + μ * ∑ x ∈ (slot n host H l).line, (slot n host H l).coeff x ∧
      1 + μ * ∑ x ∈ (slot n host H l).line, (slot n host H l).coeff x ≤ 1 := by
  let L := line n host (dir l.direction) l.root
  have root : l.root ∈ L := by
    exact (mem_line ..).mpr ⟨board, by simp [parallel], allowed⟩
  have carrier : (l.carrier n).filter (fun x => x ∈ host) = L.toFinset := by
    ext x
    simp only [Finset.mem_filter, Line.carrier, List.mem_toFinset, L, line,
      List.mem_filter, decide_eq_true_eq]
  have sums : (∑ x ∈ (slot n host H l).line, (slot n host H l).coeff x) =
      sumF (List.range L.length) (fun i => if i = L.idxOf l.root then 0 else
        CyclicProjection.Kline L.length (CyclicProjection.halfBand L.length H)
          ((L.idxOf l.root : ℤ) - i) - 1) := by
    change (∑ x ∈ l.carrier n, if x ∈ host then
      if x = l.root then 0 else kernel n host H (dir l.direction) l.root x - 1 else 0) = _
    rw [←Finset.sum_filter, carrier, List.sum_toFinset _ (line_nodup n host (dir l.direction) l.root)]
    rw [←list_ranks L (line_nodup n host (dir l.direction) l.root)]
    simp only [sumF, List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    have same : L.idxOf x = L.idxOf l.root ↔ x = l.root := List.idxOf_inj hx
    simp only [same, kernel, rankKernel, show l.root ∈ line n host (dir l.direction) l.root from root,
      show x ∈ line n host (dir l.direction) l.root from hx, and_self, if_true]
    rfl
  rw [sums]
  exact (CyclicProjection.free_factor_on_line (List.length_pos_of_mem root) hh mp
    (List.idxOf_lt_length_of_mem root)).2

/-- The mean-field free product loses only O(number of roots·μH),
independently of the sizes of the individual host lines. -/
theorem reference_product (n : ℕ) (host : Finset GridPoint) (ls : List Line)
    (roots : ∀ l ∈ ls, l.root ∈ squarePoints n ∧ l.root ∈ host)
    {H μ : ℚ} (hh : 2 < H) (mp : 0 ≤ μ) (small : μ * H ≤ 1) :
    let t := refProd μ (ls.map (slot n host H))
    0 ≤ t ∧ t ≤ 1 ∧ 1 - t ≤ ls.length * (μ * H) := by
  induction ls with
  | nil => simp [refProd]
  | cons l ls ih =>
    obtain ⟨lp, lu, ld⟩ := ih (fun i hi => roots i (.tail _ hi))
    obtain ⟨lo, up⟩ := slot_factor n host l (roots l (.head _)).1 (roots l (.head _)).2 hh mp
    have nonneg : 0 ≤ 1 + μ * ∑ x ∈ (slot n host H l).line, (slot n host H l).coeff x := by linarith
    simp only [List.map_cons, refProd, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨mul_nonneg nonneg lp, ?_, ?_⟩
    · simpa using mul_le_mul up lu lp (by norm_num : (0 : ℚ) ≤ 1)
    · have pay := mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr lu)
      nlinarith only [pay, ld, lo]

private theorem compatible_insert {n ds E x} (grid : x ∈ board n) (ok : compatible n ds E)
    (free : ∀ y ∈ E, ¬heavy n ds y x) : compatible n ds (insert x E) := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨grid, ok.1⟩, ?_⟩
  intro u hu v hv ne
  rcases Finset.mem_insert.mp hu with rfl | h <;> rcases Finset.mem_insert.mp hv with rfl | k
  · exact (ne rfl).elim
  · rintro ⟨_, d, hd, par⟩
    apply free _ k
    refine ⟨ok.1 k, d, hd, ?_⟩
    unfold parallel at *
    linarith only [par]
  · exact free _ h
  · exact ok.2 _ h _ k ne

/-- A simultaneous finite error estimate for all free host-root factors,
proved from the already constructed first matching law.  No independence
of different lines or regularity of the host is assumed. -/
theorem free_joint {Ω : Type*} (n cap : ℕ) (host : Finset GridPoint) (ds : Finset GridPoint)
    (nonzero : ∀ d ∈ ds, d.x ≠ 0 ∨ d.y ≠ 0)
    (out : Finset Ω) (w : Ω → ℚ) (chosen : Ω → Finset GridPoint)
    (w0 : ∀ o ∈ out, 0 ≤ w o) (valid : ∀ o ∈ out, compatible n ds (chosen o))
    (μ H eps : ℚ) (mp : 0 ≤ μ) (hh : 2 < H) (ep : 0 ≤ eps) (es : eps ≤ 1)
    (sizeMu : (n : ℚ) * μ ≤ 1) (small : μ * H ≤ 1)
    (uniform : ∀ E : Finset GridPoint, E.card ≤ cap → compatible n ds E →
      |marginal out w chosen E - μ^E.card| ≤ eps * μ^E.card)
    (ls : List Line) (roots : ∀ l ∈ ls, l.root ∈ squarePoints n ∧ l.root ∈ host)
    (dirs : ∀ l ∈ ls, dir l.direction ∈ ds) (pairs : ls.Pairwise distinctLines)
    (E : Finset GridPoint) (ok : compatible n ds E)
    (dis : ∀ l ∈ ls, Disjoint E (l.carrier n)) (limit : E.card + ls.length ≤ cap) :
    |(∑ o ∈ out, w o * event (chosen o) E * weight (chosen o) (ls.map (slot n host H))) - μ^E.card| ≤
      μ^E.card * ((1 + H)^ls.length *
        (eps + ls.length * (3 * (cap * (ds.card + 1 + 1) : ℕ) * H * μ)) + ls.length * (μ * H)) := by
  classical
  let P := marginal out w chosen
  have P0 (A) : 0 ≤ P A := Finset.sum_nonneg (fun o ho =>
    mul_nonneg (w0 o ho) (by unfold event; split <;> norm_num))
  have upper (A : Finset GridPoint) (ha : A.card ≤ cap) : P A ≤ 2 * μ^A.card := by
    by_cases good : compatible n ds A
    · have b := (abs_le.mp (uniform A ha good)).2
      have u := mul_le_mul_of_nonneg_right es (pow_nonneg mp A.card)
      change marginal out w chosen A ≤ _
      linarith
    · have z : P A = 0 := Finset.sum_eq_zero (fun o ho => by
        have ns : ¬A ⊆ chosen o := fun sub => good
          ⟨sub.trans (valid o ho).1, fun x hx y hy ne => (valid o ho).2 x (sub hx) y (sub hy) ne⟩
        simp [event, ns])
      rw [z]; positivity
  let slots := ls.map (slot n host H)
  have ready : Ready (compatible n ds) E slots := by
    refine ⟨ok, ?_⟩
    intro t ht
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
    exact dis l hl
  have raw := free_product_error P (compatible n ds) (heavy n ds) cap (ds.card + 1) μ H eps mp
    (by linarith) ep P0 upper uniform (board n)
    (fun _ _ hx hA free => compatible_insert hx hA free) slots E ready
    (by
      intro t ht
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
      exact fun x hx => (mem_carrier.mp hx).1)
    (by simpa [slots] using limit)
    ((List.pairwise_map.mpr (pairs.imp (fun h => separated _ _ n h))) : slots.Pairwise _)
    (by
      intro t ht y hy
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
      exact conflict_count n ds nonzero l y hy)
    (by
      intro t ht x _
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
      exact coeff_bound n host hh l x)
    (by
      intro t ht
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast carrier_size l n) mp).trans sizeMu)
    (by
      intro t ht F
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
      exact line_mass out w chosen w0 _ (fun o ho => matched_carrier l (dirs l hl) (valid o ho)) F)
  obtain ⟨_, tu, td⟩ := reference_product n host ls roots hh mp small
  have a := pow_nonneg mp E.card
  have rs : |μ^E.card * refProd μ slots - μ^E.card| ≤ μ^E.card * (ls.length * (μ * H)) := by
    rw [←mul_sub_one, abs_mul, abs_of_nonneg a, abs_of_nonpos (sub_nonpos.mpr tu)]
    exact mul_le_mul_of_nonneg_left (by linarith only [td]) a
  have res := (abs_sub_le (eval P slots E) (μ^E.card * refProd μ slots) (μ^E.card)).trans (add_le_add raw rs)
  simp only [slots, List.length_map] at res
  rw [←joint_weight]
  change |eval P _ E - μ^E.card| ≤ _
  exact res.trans_eq (by ring)

end
end NoFourCircle.HostFreePattern
