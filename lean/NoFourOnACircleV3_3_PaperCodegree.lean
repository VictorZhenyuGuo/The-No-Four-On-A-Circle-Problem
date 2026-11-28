import NoFourOnACircleV3_3_PaperCodegreeGraph

namespace NoFourCircle.PaperCodegree
open JointPattern JointPattern.Codegree JointPattern.Grid
open PaperPattern.Rejection RootTestGeometry SecondGeometry Filter
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 800000

private theorem upper_extension {Ω : Type*} {n : ℕ} (out : Finset Ω)
    (w : Ω → ℝ) (A : Ω → Finset GridPoint) (I : Finset GridPoint) (B : ℝ)
    (b1 : 1 ≤ B) (support : ∀ o ∈ out, A o ⊆ board n)
    (upper : ∀ F : Finset GridPoint, F ⊆ board n \ I → F.card ≤ 80 →
      inclusion out w A F ≤ (B/n)^F.card) :
    ∀ F : Finset GridPoint, Disjoint F I → F.card ≤ 80 →
      inclusion out w A F ≤ (B/n)^F.card := by
  intro F disj small
  by_cases sub : F ⊆ board n
  · apply upper F _ small
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨sub hx,fun hi => Finset.disjoint_left.mp disj hx hi⟩
  · have never (o) (ho : o ∈ out) : ¬F ⊆ A o := fun h => sub (h.trans (support o ho))
    have zero : inclusion out w A F = 0 := by
      unfold inclusion
      apply Finset.sum_eq_zero
      intro o ho
      simp [never o ho]
    rw [zero]
    positivity

/-- Lemma `codegree` of the paper, with an explicit absolute constant.
The law and B are arbitrary; I is deterministic and its points need no
inclusion estimate. Every old partner is included in the geometric graph. -/
theorem paper_codegree :
    ∀ᶠ n : ℕ in atTop, ∀ (Ω η : Type*) (out : Finset Ω) (w : Ω → ℝ)
      (A : Ω → Finset GridPoint) (I : Finset GridPoint) (B : ℝ) (owner : η → GridPoint),
      (∀ o ∈ out, 0 ≤ w o) → (∀ o ∈ out, A o ⊆ board n) →
      I ⊆ board n → I.card ≤ PaperScale.R n → 1 ≤ B →
      (∀ F : Finset GridPoint, F ⊆ board n \ I → F.card ≤ 80 →
        inclusion out w A F ≤ (B/n)^F.card) →
      (∑ o ∈ out, if ¬CodegreeCap (n:=n) (R:=PaperScale.R n) owner (A o)
        ⌊(n : ℝ)^(1/10 : ℝ)⌋₊ then w o else 0) ≤
          ((13122 : ℝ)*3^40)*B^80*(PaperScale.R n : ℝ)^6/(n : ℝ)^2 := by
  have rank : ∀ᶠ n : ℕ in atTop, 1 ≤ PaperScale.R n := by
    filter_upwards [PaperScale.eventually_window] with n hn
    exact hn.positiveR
  filter_upwards [cutoff_40, eventually_ge_atTop (1 : ℕ), rank] with n cutoff hn hr
  intro Ω η out w A I B owner w0 support _ icap b1 upper
  let R := PaperScale.R n
  let res := Pools.resources (directions R) R n
  let bad := fun r o => (n : ℝ)^(1/10 : ℝ) < count n (A o) r
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have C0 : 0 ≤ (3 : ℝ)^40*B^80 := by positivity
  have one (r) (mem : r ∈ res) :
      (∑ o ∈ out, if bad r o then w o else 0) ≤ (3 : ℝ)^40*B^80/(n : ℝ)^4 := by
    apply (le_div_iff₀ (pow_pos np 4)).mpr
    rw [mul_comm]
    exact resource_tail_at n (by omega) cutoff out w A I icap B b1 w0
      (upper_extension out w A I B b1 support upper) r
      (Pools.admissible (directions R) R n (fun _ h => nz_dir h) r mem)
  have cover (o) : ¬CodegreeCap (n:=n) (R:=R) owner (A o) ⌊(n : ℝ)^(1/10 : ℝ)⌋₊ →
      ∃ r ∈ res, bad r o := failed_graph_covered hn owner (A o)
  have dom :
      (∑ o ∈ out, if ¬CodegreeCap (n:=n) (R:=R) owner (A o)
        ⌊(n : ℝ)^(1/10 : ℝ)⌋₊ then w o else 0) ≤
      ∑ r ∈ res, ∑ o ∈ out, if bad r o then w o else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro o ho
    by_cases h : ¬CodegreeCap (n:=n) (R:=R) owner (A o) ⌊(n : ℝ)^(1/10 : ℝ)⌋₊
    · rw [if_pos h]
      obtain ⟨r,hr,hit⟩ := cover o h
      have all : ∀ s ∈ res, 0 ≤ (if bad s o then w o else 0) := by
        intro s _; split <;> first | exact w0 o ho | rfl
      simpa only [if_pos hit] using Finset.single_le_sum all hr
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun _ _ => by split <;> first | exact w0 o ho | rfl)
  have many := (Pools.geometric_counts (directions R) hr hn (fun _ h => small_dir h)).2
  have card : (res.card : ℝ) ≤ 13122*(n : ℝ)^2*(R : ℝ)^6 := by exact_mod_cast many
  calc
    _ ≤ ∑ r ∈ res, (3 : ℝ)^40*B^80/(n : ℝ)^4 := dom.trans (Finset.sum_le_sum one)
    _ = (res.card : ℝ)*((3 : ℝ)^40*B^80/(n : ℝ)^4) := by simp
    _ ≤ (13122*(n : ℝ)^2*(R : ℝ)^6)*((3 : ℝ)^40*B^80/(n : ℝ)^4) :=
      mul_le_mul_of_nonneg_right card (div_nonneg C0 (by positivity))
    _ = _ := by dsimp only [R]; field_simp

end
end NoFourCircle.PaperCodegree
