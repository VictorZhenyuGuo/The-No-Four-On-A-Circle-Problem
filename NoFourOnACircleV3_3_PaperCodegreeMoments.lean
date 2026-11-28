import NoFourOnACircleV3_2_FullPattern

namespace NoFourCircle.PaperCodegree
open JointPattern JointPattern.Codegree JointPattern.Grid
open PaperPattern.Rejection RootTestGeometry Filter
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

/-- Inclusion probability for an arbitrary finite real-valued law. -/
def inclusion {Ω : Type*} (out : Finset Ω) (w : Ω → ℝ)
    (M : Ω → Finset GridPoint) (F : Finset GridPoint) : ℝ :=
  ∑ o ∈ out, w o * if F ⊆ M o then 1 else 0

private def realPaths {ι : Type*} (U : Finset ι) (need : ι → Finset GridPoint)
    (M : Finset GridPoint) : ℕ → Finset GridPoint → ℝ
  | 0, _ => 1
  | t+1, A => ∑ u ∈ U, if Disjoint (need u) A ∧ need u ⊆ M
      then realPaths U need M t (A ∪ need u) else 0

private theorem paths_cast {ι : Type*} (U : Finset ι) (need : ι → Finset GridPoint)
    (M : Finset GridPoint) (t : ℕ) (A : Finset GridPoint) :
    realPaths U need M t A = (paths U need M t A : ℝ) := by
  induction t generalizing A with
  | zero => simp [realPaths, paths]
  | succ t ih =>
    simp only [realPaths, paths, Rat.cast_sum, ih]
    apply Finset.sum_congr rfl
    intro u _
    split <;> simp_all

private theorem realPaths_nonneg {ι : Type*} (U : Finset ι)
    (need : ι → Finset GridPoint) (M : Finset GridPoint) (t : ℕ) (A : Finset GridPoint) :
    0 ≤ realPaths U need M t A := by
  induction t generalizing A with
  | zero => simp [realPaths]
  | succ t ih => exact Finset.sum_nonneg (fun _ _ => by split <;> first | apply ih | rfl)

private theorem path_step {Ω ι : Type*} (out : Finset Ω) (w : Ω → ℝ)
    (M : Ω → Finset GridPoint) (U : Finset ι) (need : ι → Finset GridPoint)
    (t : ℕ) (A F : Finset GridPoint) :
    (∑ o ∈ out, w o * (if F ⊆ M o then 1 else 0) * realPaths U need (M o) (t+1) A) =
      ∑ u ∈ U, if Disjoint (need u) A then
        ∑ o ∈ out, w o * (if F ∪ need u ⊆ M o then 1 else 0) *
          realPaths U need (M o) t (A ∪ need u) else 0 := by
  simp only [realPaths, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases d : Disjoint (need u) A
  · rw [if_pos d]
    apply Finset.sum_congr rfl
    intro o _
    by_cases e : need u ⊆ M o <;> simp [Finset.union_subset_iff, d, e]
  · simp [d]

/-- The deterministic exceptional set is avoided by every witness, so no
probability bound is assumed for its points. -/
private theorem path_moment {Ω ι : Type*} (out : Finset Ω) (w : Ω → ℝ)
    (M : Ω → Finset GridPoint) (U : Finset ι) (need : ι → Finset GridPoint)
    (I : Finset GridPoint) (a cap : ℕ) (μ : ℝ) (mp : 0 ≤ μ)
    (arity : ∀ u ∈ U, (need u).card = a)
    (upper : ∀ F : Finset GridPoint, Disjoint F I → F.card ≤ cap →
      inclusion out w M F ≤ μ^F.card)
    (t : ℕ) (A F : Finset GridPoint) (sub : F ⊆ A) (avoid : I ⊆ A)
    (disj : Disjoint F I) (size : F.card+t*a ≤ cap) :
    (∑ o ∈ out, w o * (if F ⊆ M o then 1 else 0) * realPaths U need (M o) t A) ≤
      μ^F.card * ((U.card : ℝ)*μ^a)^t := by
  induction t generalizing A F with
  | zero => simpa [realPaths, inclusion] using upper F disj (by simpa using size)
  | succ t ih =>
    rw [path_step]
    have nonneg : 0 ≤ μ^(F.card+a)*((U.card : ℝ)*μ^a)^t := by positivity
    calc
      _ ≤ ∑ _u ∈ U, μ^(F.card+a)*((U.card : ℝ)*μ^a)^t := by
        apply Finset.sum_le_sum
        intro u hu
        by_cases d : Disjoint (need u) A
        · rw [if_pos d]
          have ca : (F ∪ need u).card = F.card+a := by
            rw [Finset.card_union_of_disjoint (d.mono_right sub).symm, arity _ hu]
          have h := ih (A ∪ need u) (F ∪ need u) (Finset.union_subset_union_left sub)
            (avoid.trans Finset.subset_union_left)
            (Finset.disjoint_union_left.mpr ⟨disj, d.mono_right avoid⟩) (by
              rw [ca]; rw [Nat.succ_mul] at size; omega)
          simpa only [ca] using h
        · simpa only [if_neg d] using nonneg
      _ = _ := by simp [pow_succ, pow_add]; ring

/-- Forty disjoint witnesses, with real probabilities and a deterministic
exceptional set. This applies to every law, not just a matching sampler. -/
theorem high_codegree_real {Ω ι : Type*} [DecidableEq ι]
    (out : Finset Ω) (w : Ω → ℝ) (M : Ω → Finset GridPoint)
    (U : Finset ι) (need : ι → Finset GridPoint) (I : Finset GridPoint)
    (a D K : ℕ) (μ : ℝ) (mp : 0 ≤ μ) (w0 : ∀ o ∈ out, 0 ≤ w o)
    (degree : ∀ y, (U.filter (fun u => y ∈ need u)).card ≤ D)
    (arity : ∀ u ∈ U, (need u).card = a)
    (upper : ∀ F : Finset GridPoint, Disjoint F I → F.card ≤ 80 →
      inclusion out w M F ≤ μ^F.card) (size : 40*a ≤ 80) :
    (K : ℝ)^40 * (∑ o ∈ out,
      if K+(I.card+40*a)*D ≤ (active U need (M o)).card then w o else 0) ≤
        ((U.card : ℝ)*μ^a)^40 := by
  rw [Finset.mul_sum]
  have hm := path_moment out w M U need I a 80 μ mp arity upper 40 I ∅
    (Finset.empty_subset _) (Finset.Subset.refl _) (by simp) (by simpa using size)
  simp only [Finset.empty_subset, if_true, mul_one, Finset.card_empty, pow_zero, one_mul] at hm
  refine le_trans (Finset.sum_le_sum ?_) hm
  intro o ho
  by_cases h : K+(I.card+40*a)*D ≤ (active U need (M o)).card
  · rw [if_pos h, mul_comm ((K : ℝ)^40)]
    apply mul_le_mul_of_nonneg_left _ (w0 _ ho)
    rw [paths_cast]
    exact_mod_cast path_lower U need (M o) D a K degree arity 40 I h
  · rw [if_neg h, mul_zero]
    exact mul_nonneg (w0 _ ho) (realPaths_nonneg ..)

private theorem cutoff_mass {Ω : Type*} (out : Finset Ω) (w : Ω → ℝ)
    (w0 : ∀ o ∈ out, 0 ≤ w o) (hits : Ω → ℕ) (B K n : ℕ) (C : ℝ)
    (h : (K : ℝ)^40 * (∑ o ∈ out, if B ≤ hits o then w o else 0) ≤ C)
    (bound : (B : ℝ) ≤ (n : ℝ)^(1/10 : ℝ)) (power : n^4 ≤ (3*K)^40) :
    (n : ℝ)^4 * (∑ o ∈ out, if (n : ℝ)^(1/10 : ℝ) < hits o then w o else 0) ≤
      (3 : ℝ)^40*C := by
  let s := ∑ o ∈ out, if (n : ℝ)^(1/10 : ℝ) < hits o then w o else 0
  have s0 : 0 ≤ s := Finset.sum_nonneg (fun o ho => by split <;> first | exact w0 _ ho | rfl)
  have d : s ≤ ∑ o ∈ out, if B ≤ hits o then w o else 0 := by
    apply Finset.sum_le_sum
    intro o ho
    by_cases hi : (n : ℝ)^(1/10 : ℝ) < hits o
    · have low : B ≤ hits o := by exact_mod_cast (bound.trans hi.le)
      rw [if_pos hi, if_pos low]
    · rw [if_neg hi]
      split <;> first | exact w0 _ ho | rfl
  have hk := (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (K : ℝ)^40)).trans h
  have hp : (n : ℝ)^4 ≤ ((3 : ℝ)*K)^40 := by exact_mod_cast power
  calc
    _ ≤ ((3 : ℝ)*K)^40*s := mul_le_mul_of_nonneg_right hp s0
    _ = (3 : ℝ)^40*((K : ℝ)^40*s) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)

/-- The paper's individual resource-pair tail, uniformly in the real
parameter B≥1 and every finite real probability law. -/
theorem resource_tail_at {Ω : Type*} (n : ℕ) (np : 0 < n)
    (cutoff : let R := ⌊Real.log (n : ℝ)/100000⌋₊
      let x := (n : ℝ)^(1/10 : ℝ)
      let K := ⌊x/2⌋₊
      (K : ℝ)+2*((R : ℝ)+80) ≤ x ∧ n^4 ≤ (3*K)^40)
    (out : Finset Ω) (w : Ω → ℝ) (M : Ω → Finset GridPoint)
    (I : Finset GridPoint) (icap : I.card ≤ ⌊Real.log (n : ℝ)/100000⌋₊)
    (B : ℝ) (b1 : 1 ≤ B) (w0 : ∀ o ∈ out, 0 ≤ w o)
    (upper : ∀ F : Finset GridPoint, Disjoint F I → F.card ≤ 80 →
      inclusion out w M F ≤ (B/n)^F.card)
    (r : ResourcePair) (legal : admissibleResource n r) :
    (n : ℝ)^4 * (∑ o ∈ out, if (n : ℝ)^(1/10 : ℝ) < count n (M o) r
      then w o else 0) ≤ (3 : ℝ)^40*B^80 := by
  let K := ⌊(n : ℝ)^(1/10 : ℝ)/2⌋₊
  obtain ⟨threshold, power⟩ := cutoff
  have nr : (0 : ℝ) < n := by exact_mod_cast np
  have ec : (I.card : ℝ) ≤ ⌊Real.log (n : ℝ)/100000⌋₊ := by exact_mod_cast icap
  have mp : 0 ≤ B/n := by positivity
  cases r with
  | lineAxis L A =>
    let U := oneRoots n L A
    have arity (u) (hu : u ∈ U) : (mirror n A u).card = 1 :=
      le_antisymm (mirror_one ..) (Finset.card_pos.mpr (Finset.mem_filter.mp hu).2)
    have rate := high_codegree_real out w M U (mirror n A) I 1 1 K (B/n) mp w0
      (mirror_fiber U n A) arity upper (by norm_num)
    have us : U.card ≤ n := (Finset.card_filter_le L _).trans legal
    have density : (U.card : ℝ)*(B/n)^1 ≤ B := by
      simp only [pow_one]
      calc
        _ ≤ (n : ℝ)*(B/n) := mul_le_mul_of_nonneg_right (by exact_mod_cast us) mp
        _ = B := by field_simp
    have cap : ((U.card : ℝ)*(B/n)^1)^40 ≤ B^80 :=
      (pow_le_pow_left₀ (by positivity) density 40).trans (pow_le_pow_right₀ b1 (by norm_num))
    apply cutoff_mass out w w0 _ (K+(I.card+40)*1) K n (B^80) (rate.trans cap) _ power
    push_cast
    change (K : ℝ)+((I.card : ℝ)+40)*1 ≤ _
    change (K : ℝ)+2*((⌊Real.log (n : ℝ)/100000⌋₊ : ℝ)+80) ≤ _ at threshold
    linarith
  | twoAxes A B' =>
    let U := twoRoots n A B'
    let need := fun p => mirror n A p ∪ mirror n B' p
    have arity (u) (hu : u ∈ U) : (need u).card = 2 := by
      have h := (Finset.mem_filter.mp hu).2
      have sa := Finset.card_pos.mpr h.1
      have sb := Finset.card_pos.mpr h.2
      have ca := mirror_one n A u
      have cb := mirror_one n B' u
      dsimp [need]
      rw [Finset.card_union_of_disjoint (mirror_disjoint _ _ legal)]
      omega
    have degree (y) : (U.filter (fun u => y ∈ need u)).card ≤ 2 := by
      have sub : U.filter (fun u => y ∈ need u) ⊆
          (U.filter (fun p => y ∈ mirror n A p)) ∪ (U.filter (fun p => y ∈ mirror n B' p)) := by
        intro u hu
        obtain ⟨mem, h⟩ := Finset.mem_filter.mp hu
        rcases Finset.mem_union.mp h with h|h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem, h⟩)
      have s := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
      have a := mirror_fiber U n A y
      have b := mirror_fiber U n B' y
      omega
    have rate := high_codegree_real out w M U need I 2 2 K (B/n) mp w0 degree arity upper (by norm_num)
    have us : U.card ≤ n^2 := by
      have sq : (squarePoints n).length = n*n := length_rectanglePoints n n
      simpa only [sq, pow_two] using
        ((Finset.card_filter_le (board n) (fun p => (mirror n A p).Nonempty ∧ (mirror n B' p).Nonempty)).trans (List.toFinset_card_le (squarePoints n)))
    have density : (U.card : ℝ)*(B/n)^2 ≤ B^2 := by
      calc
        _ ≤ (n : ℝ)^2*(B/n)^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast us) (sq_nonneg _)
        _ = B^2 := by field_simp
    have cap : ((U.card : ℝ)*(B/n)^2)^40 ≤ B^80 := by
      simpa only [←pow_mul] using pow_le_pow_left₀ (by positivity) density 40
    apply cutoff_mass out w w0 _ (K+(I.card+80)*2) K n (B^80) (rate.trans cap) _ power
    push_cast
    change (K : ℝ)+((I.card : ℝ)+80)*2 ≤ _
    change (K : ℝ)+2*((⌊Real.log (n : ℝ)/100000⌋₊ : ℝ)+80) ≤ _ at threshold
    linarith

end
end NoFourCircle.PaperCodegree
