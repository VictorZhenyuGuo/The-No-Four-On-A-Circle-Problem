import NoFourOnACircleV3_3_HostKernel
import NoFourOnACircleV3_2_JointSupport

/-! # The actual second-layer sampler on an arbitrary host

The supporting rank kernels are rebuilt on the host.  Candidate sites outside
the host and old sites are removed before weighted clipping.  All thinning,
degree tests, codegree rejection and the conditional matching law below are
actual finite probability distributions, not assumed host estimates.
-/
namespace NoFourCircle.HostSecondSampler
open FirstLineGraph FirstDirections FirstSource FiniteTypedHypergraph
open NibbleProcess NibbleSchedule PaperScale SecondMatching RootTestVariance
open SecondGraph TwoColourPopulation
noncomputable section
attribute [local instance] Classical.propDecidable

def rootFactor {n : ℕ} (host : Finset GridPoint) (H : ℚ) (old : Finset (Site n))
    (p : Site n) (d : ℤ × ℤ) : ℚ :=
  match partner old d p with
  | none => 1
  | some u => HostKernel.kernel n host H (point d) (label p) (label u)

def rootWeight {n : ℕ} (host : Finset GridPoint) (H : ℚ) (old : Finset (Site n))
    (p : Site n) : ℚ := Nibble.product (specials.map (rootFactor host H old p))

theorem root_bound {n : ℕ} (host : Finset GridPoint) (H : ℚ) (hp : 2 < H)
    (old : Finset (Site n)) (p : Site n) :
    0 ≤ rootWeight host H old p ∧ rootWeight host H old p ≤ W H := by
  have each (d : ℤ × ℤ) : 0 ≤ rootFactor host H old p d ∧ rootFactor host H old p d ≤ 1 + H := by
    rw [rootFactor]
    split
    · exact ⟨zero_le_one, by linarith only [hp]⟩
    · next u _ =>
      have h := HostKernel.host_kernel_bounds n host hp (point d) (label p) (label u)
      exact ⟨h.1, h.2.trans (by linarith)⟩
  have all (ds : List (ℤ × ℤ)) :
      0 ≤ Nibble.product (ds.map (rootFactor host H old p)) ∧
      Nibble.product (ds.map (rootFactor host H old p)) ≤ (1 + H)^ds.length := by
    induction ds with
    | nil => simp [Nibble.product]
    | cons d ds ih =>
      simp only [List.map_cons, List.length_cons, Nibble.product, pow_succ]
      constructor
      · exact mul_nonneg (each d).1 ih.1
      · rw [mul_comm ((1 + H)^ds.length)]
        exact mul_le_mul (each d).2 ih.2 ih.1 (by linarith)
  exact all specials

def candidates {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) : List (Site n) :=
  (List.finRange (n*n)).filter (fun p => decide (p ∉ old ∧ label p ∈ host))

def eligible {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H σ : ℚ) : List (Site n) :=
  let G := G₂ n old
  clipSites G (candidates host old) (rootWeight host H old)
    (fun v => (1 + σ) * coeff (R n) (G.vertexType v) * n)

def coin {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H : ℚ) (p : Site n) : ℚ :=
  rootWeight host H old p / W H

theorem coin_valid {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H : ℚ)
    (hp : 2 < H) (p : Site n) : 0 ≤ coin host old H p ∧ coin host old H p ≤ 1 :=
  ⟨div_nonneg (root_bound host H hp old p).1 (by dsimp [W]; positivity),
    (div_le_one (by dsimp [W]; exact pow_pos (by linarith) _)).mpr (root_bound host H hp old p).2⟩

theorem eligible_nodup {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H σ : ℚ) :
    (eligible host old H σ).Nodup :=
  ((List.nodup_finRange _).sublist List.filter_sublist).sublist List.filter_sublist

theorem eligible_mem {n : ℕ} {host : Finset GridPoint} {old : Finset (Site n)} {H σ : ℚ}
    {p : Site n} (hp : p ∈ eligible host old H σ) : p ∉ old ∧ label p ∈ host :=
  of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hp).1).2

def afterOld {n : ℕ} (win : Window n) (host : Finset GridPoint) (old : Finset (Site n))
    (H σ : ℚ) (hp : 2 < H) (code : (G₂ n old).CodegreeCap (codeCap n))
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n)
    (target : List (Site n)) : ℚ :=
  let D := D₂ n H σ
  let go := degreePass (G₂ n old) (coeff (R n)) D
  let choose := fun ys h => actualKernel win old (D:ℝ) code lo hi ys (real_pass old D ys h)
  (randomSubset (eligible host old H σ) (coin host old H) (coin_valid host old H hp)).expect
    (fun ys => fibre (G₂ n old) ys target go choose)

def failMass {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H σ : ℚ) (hp : 2 < H) : ℚ :=
  (randomSubset (eligible host old H σ) (coin host old H) (coin_valid host old H hp)).expect
    (fun ys => indicator (!(degreePass (G₂ n old) (coeff (R n)) (D₂ n H σ) ys)))

private theorem total_coin {n : ℕ} (host : Finset GridPoint) (old : Finset (Site n)) (H : ℚ)
    (target : List (Site n)) :
    Nibble.product (target.map (coin host old H)) =
      Nibble.product (target.map (rootWeight host H old)) / (W H)^target.length := by
  induction target with
  | nil => simp [Nibble.product]
  | cons p ps ih =>
    simp only [List.length_cons, List.map_cons, Nibble.product, ih, coin]
    rw [←mul_div_mul_comm, pow_succ, mul_comm (W H)]

/-- Exact conditional matching estimates at a fixed host history.  The
remaining error is the probability of the actual retained-degree failure. -/
theorem second_law {n : ℕ} (win : Window n) (host : Finset GridPoint) (old : Finset (Site n))
    (H σ : ℚ) (hp : 2 < H) (code : (G₂ n old).CodegreeCap (codeCap n))
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n)
    (target : List (Site n)) (hm : (G₂ n old).IsMatching target) (ne : target ≠ [])
    (present : ∀ e ∈ target, e ∈ eligible host old H σ) (size : target.length ≤ (B n)^10001) :
    let S := secondScale n H σ
    let ε := NibbleScale.scale (B n) (-51000)
    let mass := Nibble.product (target.map (rootWeight host H old)) / (W H)^target.length
    let prob := afterOld win host old H σ hp code lo hi target
    (1-ε)*S^target.length*(mass-failMass host old H σ hp) ≤ prob ∧
      prob ≤ (1+ε)*S^target.length*mass := by
  let G := G₂ n old
  let D := D₂ n H σ
  let S := secondScale n H σ
  let ε := NibbleScale.scale (B n) (-51000)
  let go := degreePass G (coeff (R n)) D
  let law := fun ys h => actualKernel win old (D:ℝ) code lo hi ys (real_pass old D ys h)
  have valid := fun ys h => actual_uniform win old (D:ℝ) code lo hi ys (real_pass old D ys h)
  have one : (1:ℚ) < B n := by exact_mod_cast (show 1 < B n by have := win.base; omega)
  have s0 : 0 ≤ S := (actual_intensity win old (D:ℝ) code lo hi).1
  have eps : 0 ≤ ε ∧ ε ≤ 1 := ⟨(zpow_pos (zero_lt_one.trans one) _).le,
    (zpow_lt_one_of_neg₀ one (show (-51000:ℤ) < 0 by decide)).le⟩
  have h := checked_thinning G (eligible host old H σ) target (eligible_nodup host old H σ)
    hm ne present (coin host old H) (coin_valid host old H hp) go law S ε _ s0 eps size valid
  dsimp only at h
  rw [total_coin host old H target] at h
  exact h

/-- One actual finite law, including rejection of bad old-codegree histories. -/
def layer {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint) (old : Finset (Site n))
    (H σ : ℚ) (hp : 2 < H) (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ))
    (hi : (D₂ n H σ:ℝ) ≤ 2*n) : Population (List (Site n)) :=
  if code : (G₂ n old).CodegreeCap (codeLimit n) then
    let G := G₂ n old
    let D := D₂ n H σ
    let go := degreePass G (coeff (R n)) D
    let law := fun ys h => actualKernel win old (D:ℝ) (code_monotone hn old code) lo hi ys (real_pass old D ys h)
    bind (sampled (randomSubset (eligible host old H σ) (coin host old H) (coin_valid host old H hp)))
      (fun ys => branch G ys go law)
  else single []

def actualProb {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint) (old : Finset (Site n))
    (H σ : ℚ) (hp : 2 < H) (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ))
    (hi : (D₂ n H σ:ℝ) ≤ 2*n) (target : List (Site n)) : ℚ :=
  if code : (G₂ n old).CodegreeCap (codeLimit n) then
    afterOld win host old H σ hp (code_monotone hn old code) lo hi target
  else if target.isEmpty then 1 else 0

theorem layer_event {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (old : Finset (Site n)) (H σ : ℚ) (hp : 2 < H)
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n)
    (target : List (Site n)) :
    (layer win hn host old H σ hp lo hi).average (occurs target) =
      actualProb win hn host old H σ hp lo hi target := by
  by_cases code : (G₂ n old).CodegreeCap (codeLimit n)
  · simp only [layer, actualProb, dif_pos code, bind_average, sampled_average, afterOld]
    congr 1
    funext ys
    exact branch_event (G₂ n old) ys target _ _
  · rw [layer, dif_neg code, actualProb, dif_neg code, single_average]
    cases target <;> simp [occurs]

/-- Even zero-mass atoms remain within the host and avoid every old point. -/
theorem layer_support {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (old : Finset (Site n)) (H σ : ℚ) (hp : 2 < H)
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n) :
    ∀ j, ∀ p ∈ (layer win hn host old H σ hp lo hi).outcome j, p ∉ old ∧ label p ∈ host := by
  by_cases code : (G₂ n old).CodegreeCap (codeLimit n)
  · rw [layer, dif_pos code]
    rintro ⟨j, k⟩ p mem
    have drawn := in_branch _ _ _ _ k p mem
    exact eligible_mem ((in_draw (eligible host old H σ) (coin host old H)
      (coin_valid host old H hp) j).subset drawn)
  · rw [layer, dif_neg code]
    exact fun _ _ hp => nomatch hp

/-- The retained-degree failure estimate holds for the new host weights;
its constants are independent of the host and the old history. -/
theorem failed_degree_mass {n : ℕ} (win : Window n) (host : Finset GridPoint)
    (old : Finset (Site n)) (H σ : ℚ) (hp : 2 < H) (hs : 0 ≤ σ ∧ σ ≤ 1) :
    (failMass host old H σ hp : ℝ) ≤ (G₂ n old).vertexCount *
      Real.exp (-(σ:ℝ)^2 * ((1/(2*(R n:ℝ))^2) * (n:ℝ) / (W H:ℝ)) / 8) := by
  let θ : ℚ := 1 / (2*(R n:ℚ))^2
  have floor i : θ ≤ coeff (R n) i := by
    have t := (type_range win.positiveR i).1
    rw [←coeff_cast] at t
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [θ, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_mul,
      Rat.cast_ofNat, Rat.cast_natCast] using t
  have a := clipped_thinning_tail (G₂ n old) (candidates host old) (rootWeight host H old)
    (W H) n σ (pow_pos (by linarith) _) (Nat.cast_nonneg _) hs (coeff (R n)) θ
    (by dsimp [θ]; positivity) floor (root_bound host H hp old)
  simpa only [failMass, eligible, coin, D₂, θ, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one] using a

theorem layer_matches {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (old : Finset (Site n)) (H σ : ℚ) (hp : 2 < H)
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n) :
    ∀ j, (G₂ n old).IsMatching ((layer win hn host old H σ hp lo hi).outcome j) := by
  by_cases code : (G₂ n old).CodegreeCap (codeLimit n)
  · rw [layer, dif_pos code]
    intro j
    exact MomentVacancy.branch_matching _ _ _ _ j.2
  · rw [layer, dif_neg code]
    intro j
    exact ⟨by simp [single], by simp [single]⟩

/-- The uniform conditional spread bound is valid at every host history,
including clipped targets and histories rejected by the codegree gate. -/
theorem all_histories_upper {n : ℕ} (win : Window n) (hn : 1 ≤ n) (host : Finset GridPoint)
    (old : Finset (Site n)) (H σ : ℚ) (hp : 2 < H) (hs : 0 ≤ σ)
    (lo : (n:ℝ)^(98/100:ℝ) ≤ (D₂ n H σ:ℝ)) (hi : (D₂ n H σ:ℝ) ≤ 2*n)
    (target : List (Site n)) (nd : target.Nodup) (ne : target ≠ [])
    (size : target.length ≤ (B n)^10001) :
    actualProb win hn host old H σ hp lo hi target ≤ 2*(W H/n)^target.length := by
  have np : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have wp : 0 < W H := pow_pos (by linarith) _
  rw [actualProb]
  split
  · next h =>
    let G := G₂ n old
    let D := D₂ n H σ
    let S := secondScale n H σ
    let ε := NibbleScale.scale (B n) (-51000)
    have code := code_monotone hn old h
    have bounds := actual_intensity win old (D:ℝ) code lo hi
    have realLim : (D:ℝ)*(S:ℝ) ≤ 1 := bounds.2.2.trans (sub_le_self 1 (by positivity))
    have lim : D*S ≤ 1 := by exact_mod_cast realLim
    have s0 : 0 ≤ S := bounds.1
    have scaled : S ≤ W H/n := by
      apply (le_div_iff₀ np).mpr
      have q := (div_le_iff₀ wp).mp (show ((1+2*σ)*n*S)/(W H) ≤ 1 by
        simpa only [D, D₂, div_mul_eq_mul_div] using lim)
      nlinarith only [q, mul_nonneg (mul_nonneg hs np.le) s0]
    have base : (1:ℚ) < B n := by exact_mod_cast (show 1 < B n by have := win.base; omega)
    have e0 : 0 ≤ ε := (zpow_pos (zero_lt_one.trans base) _).le
    have e1 : ε ≤ 1 := (zpow_lt_one_of_neg₀ base (show (-51000:ℤ) < 0 by decide)).le
    let test := degreePass G (coeff (R n)) D
    let law := fun ys ok => actualKernel win old (D:ℝ) code lo hi ys (real_pass old D ys ok)
    let tree := randomSubset (eligible host old H σ) (coin host old H) (coin_valid host old H hp)
    have bound ys := fibre_upper G ys target test law ne nd S ε _ s0 e0 size
      (fun a ok => actual_uniform win old (D:ℝ) code lo hi a (real_pass old D a ok))
    have unif := expect_dominated tree (fun ys => fibre G ys target test law)
      (fun _ => (1+ε)*S^target.length) bound
    rw [expect_fixed] at unif
    exact unif.trans (mul_le_mul (by linarith : 1+ε ≤ 2) (pow_le_pow_left₀ s0 scaled _)
      (pow_nonneg s0 _) (by norm_num))
  · simp [List.isEmpty_iff, ne]
    positivity

end
end NoFourCircle.HostSecondSampler
