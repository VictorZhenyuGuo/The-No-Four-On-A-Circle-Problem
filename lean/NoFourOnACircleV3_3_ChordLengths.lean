import NoFourOnACircleV3_3_PaperConstants

/-! Real logarithms and the long-chord consequence of the manuscript's final
proposition. Rows retain the actual integer column coordinates. -/
namespace NoFourCircle.PaperChordLengths
open Filter ChordEnergy
open scoped Topology
noncomputable section

/-- The actual chords whose squared length is at least n²/log n. -/
def longChords {n : ℕ} (rs : List (SmallRow n)) : List ℤ :=
  (rs.flatMap squares).filter (fun t : ℤ => decide ((n : ℝ)^2 ≤ Real.log n * (t : ℝ)))

private theorem squares_total {n : ℕ} (rs : List (SmallRow n)) :
    (rs.flatMap squares).sum = totalSquaredLength rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (squares r ++ rs.flatMap squares).sum = squaredLength r + totalSquaredLength rs
    rw [List.sum_append, ih]
    congr 1
    cases r with
    | empty => rfl
    | one a => rfl
    | two a b hab =>
      change ((a.val : ℤ)-b.val)*((a.val : ℤ)-b.val)+0 = _
      rw [add_zero]
      rfl
    | three a b c hab hbc =>
      change ((a.val : ℤ)-b.val)*((a.val : ℤ)-b.val) +
          (((a.val : ℤ)-c.val)*((a.val : ℤ)-c.val) +
            (((b.val : ℤ)-c.val)*((b.val : ℤ)-c.val)+0)) =
        ((a.val : ℤ)-b.val)*((a.val : ℤ)-b.val) +
          ((a.val : ℤ)-c.val)*((a.val : ℤ)-c.val) +
            ((b.val : ℤ)-c.val)*((b.val : ℤ)-c.val)
      ring

private theorem squares_nonnegative {n : ℕ} (rs : List (SmallRow n)) :
    ∀ t ∈ rs.flatMap squares, 0 ≤ t := by
  intro t ht
  obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp ht
  cases r with
  | empty => simp [squares] at hr
  | one a => simp [squares] at hr
  | two a b hab =>
    simp only [squares, List.mem_singleton] at hr
    rw [hr]
    exact mul_self_nonneg _
  | three a b c hab hbc =>
    simp only [squares, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> rw [h] <;> exact mul_self_nonneg _

private theorem long_sum (xs : List ℤ) (b L : ℝ) (hL : 0 ≤ L)
    (pos : ∀ t ∈ xs, 0 ≤ t) :
    b * ((xs.filter (fun t : ℤ => decide (b ≤ L*(t : ℝ)))).length : ℝ) ≤
      L * (xs.sum : ℝ) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ih' := ih (fun t ht => pos t (List.mem_cons_of_mem a ht))
    have az : (0 : ℝ) ≤ a := by exact_mod_cast pos a (by simp)
    have hz := mul_nonneg hL az
    by_cases hit : b ≤ L*(a : ℝ)
    · simp only [List.filter_cons, hit, decide_true, if_true, List.length_cons,
        List.sum_cons, Nat.cast_add, Nat.cast_one, Int.cast_add]
      nlinarith only [ih', hit]
    · simp only [List.filter_cons, hit, decide_false, Bool.false_eq_true, if_false,
        List.sum_cons, Int.cast_add]
      nlinarith only [ih', hz]

/-- Literal real-valued inequality, including the positive part and denominator. -/
theorem length_deficit {n : ℕ} (hn : 3 ≤ n) (P : GridPoint → Prop)
    (legal : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (rs : List (SmallRow n)) (inside : RowsContained P 0 rs) (rows : rs.length = n)
    (cap : ∀ j, j < n → columnWeight rs j ≤ 4) :
    max 0 ((totalSquaredLength rs : ℝ)-((n : ℝ)-1)*(3*(n : ℝ)-2)) /
      ((n : ℝ)-2)^2 ≤ 5*(n : ℝ)-3-2*(rowPointsCount rs : ℝ) := by
  have bound := size_deficit_bound hn P legal rs inside rows cap
  have cast := (Int.cast_le (R := ℝ)).mpr bound
  push_cast at cast
  have np : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < (n : ℝ)-2))).mpr
  simpa only [pow_two] using cast

/-- A real logarithmic threshold, with an explicit bounded remainder. -/
theorem long_chord_size {n : ℕ} (hn : 3 ≤ n) (P : GridPoint → Prop)
    (legal : ∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s)
    (rs : List (SmallRow n)) (inside : RowsContained P 0 rs) (rows : rs.length = n)
    (cap : ∀ j, j < n → columnWeight rs j ≤ 4)
    (θ : ℝ) (many : θ*(n : ℝ) ≤ ((longChords rs).length : ℝ)) :
    (rowPointsCount rs : ℝ) ≤ (5*(n : ℝ)-3)/2 - θ*(n : ℝ)/(2*Real.log n) + 3/2 := by
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have lp : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have deficit := length_deficit hn P legal rs inside rows cap
  have denom : 0 < ((n : ℝ)-2)^2 := sq_pos_of_pos (by linarith)
  have bound := (div_le_iff₀ denom).mp deficit
  let d : ℝ := 5*(n : ℝ)-3-2*(rowPointsCount rs : ℝ)
  have dz : 0 ≤ d := le_trans (div_nonneg (le_max_left ..) denom.le) deficit
  have ene : (totalSquaredLength rs : ℝ) ≤ ((n : ℝ)-1)*(3*(n : ℝ)-2) + d*((n : ℝ)-2)^2 := by
    have := le_max_right (0 : ℝ) ((totalSquaredLength rs : ℝ)-((n : ℝ)-1)*(3*(n : ℝ)-2))
    dsimp [d]
    linarith
  have sqle : ((n : ℝ)-2)^2 ≤ (n : ℝ)^2 := by nlinarith only [n3]
  have dene : d*((n : ℝ)-2)^2 ≤ d*(n : ℝ)^2 := mul_le_mul_of_nonneg_left sqle dz
  have ene' : (totalSquaredLength rs : ℝ) ≤ (d+3)*(n : ℝ)^2 := by nlinarith only [ene, dene, n3]
  have lo := long_sum (rs.flatMap squares) ((n : ℝ)^2) (Real.log n) lp.le (squares_nonnegative rs)
  rw [squares_total] at lo
  change (n : ℝ)^2*((longChords rs).length : ℝ) ≤ _ at lo
  have hi := mul_le_mul_of_nonneg_left ene' lp.le
  have ml := mul_le_mul_of_nonneg_left many (sq_nonneg (n : ℝ))
  have total : (n : ℝ)^2*(θ*(n : ℝ)) ≤ (n : ℝ)^2*(Real.log n*(d+3)) := by
    calc
      _ ≤ (n : ℝ)^2*((longChords rs).length : ℝ) := ml
      _ ≤ Real.log n*(totalSquaredLength rs : ℝ) := lo
      _ ≤ Real.log n*((d+3)*(n : ℝ)^2) := hi
      _ = _ := by ring
  have cancel := (mul_le_mul_iff_right₀ (sq_pos_of_pos np)).mp total
  have dvd : θ*(n : ℝ)/Real.log n ≤ d+3 := (div_le_iff₀ lp).mpr (cancel.trans_eq (mul_comm ..))
  dsimp [d] at dvd
  have eq : θ*(n : ℝ)/(2*Real.log n) = (θ*(n : ℝ)/Real.log n)/2 := by ring
  rw [eq]
  linarith only [dvd]

/-- The explicit error in the coefficient is o(1). -/
theorem coefficient_error_tendsto :
    Tendsto (fun n : ℕ => 3*Real.log (n : ℝ)/(2*(n : ℝ))) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hr : Tendsto (fun n : ℕ => (3/2 : ℝ)*(Real.log (n : ℝ)/(n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using h.const_mul (3/2 : ℝ)
  convert hr using 1
  funext n
  ring

/-- Epsilon form of the manuscript's (θ/2 + o(1)) n/log n deficit, uniformly
in every admissible row representation obeying the endpoint-weight cap. -/
theorem long_chord_asymptotic (θ ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : GridPoint → Prop),
    (∀ p q r s, P p → P q → P r → P s → ¬Forbidden p q r s) →
    ∀ (rs : List (SmallRow n)), RowsContained P 0 rs → rs.length = n →
    (∀ j, j < n → columnWeight rs j ≤ 4) →
    θ*(n : ℝ) ≤ ((longChords rs).length : ℝ) →
    (rowPointsCount rs : ℝ) ≤ (5*(n : ℝ)-3)/2 - (θ/2-ε)*(n : ℝ)/Real.log n := by
  filter_upwards [(tendsto_order.mp coefficient_error_tendsto).2 ε ep,
    eventually_ge_atTop (3 : ℕ)] with n he hn
  intro P legal rs inside rows cap many
  have bound := long_chord_size hn P legal rs inside rows cap θ many
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have error := (div_lt_iff₀ (show 0 < 2*(n : ℝ) by positivity)).mp he
  have small : (3/2 : ℝ) ≤ ε*(n : ℝ)/Real.log n := by
    apply (le_div_iff₀ lp).mpr
    linarith only [error]
  calc
    _ ≤ (5*(n : ℝ)-3)/2 - θ*(n : ℝ)/(2*Real.log n) + 3/2 := bound
    _ ≤ (5*(n : ℝ)-3)/2 - θ*(n : ℝ)/(2*Real.log n) + ε*(n : ℝ)/Real.log n := add_le_add_right small _
    _ = _ := by ring

end
end NoFourCircle.PaperChordLengths
