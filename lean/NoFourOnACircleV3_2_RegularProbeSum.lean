import NoFourOnACircleV3_2_FormalProbeLoss
import NoFourOnACircleV3_2_ProbeKernel
import NoFourOnACircleV3_2_JointSupport

/-! # Summing arbitrary regular probe choices under fixed prescribed marks -/
namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open AxisVacancy TwoAxisRoots FirstDirections FirstSource MomentVacancy
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The functional takes as leaves normalized inclusion probabilities.
Each factor n⁻² removes the two powers gained by exposing a new chord. -/
def readout (n : ℕ) (base : Axis→Finset Chord) (D : Finset Direction)
    (F : List Site→List Site→ℝ) (I Q : List Site) : List Axis→ℝ
  | [] => F I Q
  | a::as => ∑g∈base a,if nearPins D (I.toFinset∪Q.toFinset) g then 0 else
      readout n base D F (g.1::I) (g.2::Q) as/(n:ℝ)^2

/-- The leading coefficient already contains the frozen rank factors of
all specified old line marks. -/
def leading (n : ℕ) (H α β : ℚ) (I Q : List Site) : ℚ :=
  α^I.length*β^Q.length*PaperPattern.kernels n H (I.map point) (Q.map point)

theorem marks_next (I Q : List Site) (g : Chord) :
    (g.1::I).toFinset∪(g.2::Q).toFinset=(I.toFinset∪Q.toFinset)∪ends g := by
  ext p
  simp only [List.toFinset_cons,Finset.mem_union,Finset.mem_insert,ends,Finset.mem_singleton]
  tauto

/-- Summing the actual normalized Section 3 leading coefficient over
the regular branches gives the restricted independent reference sum
exactly, with the original K at each new root. -/
theorem regular_leading (n r : ℕ) (rp : 1≤r) (H α β : ℚ)
    (base : Axis→Finset Chord) (slot : Axis→SecondGraph.Dir r) (off : Axis→ℤ)
    (realize : ∀a,∀g∈base a,(point g.1,point g.2)∈AxisAssignments.pairs n (point (direction r (slot a))) (off a))
    (I Q : List Site) (A : List Axis) :
    readout n base (inventory r).toFinset (fun X Y=>(leading n H α β X Y:ℝ)) I Q A =
      ((leading n H α β I Q *regular base (chordWeight n H α β (fun a=>point (direction r (slot a))))
        (inventory r).toFinset (I.toFinset∪Q.toFinset) A : ℚ):ℝ) := by
  let D:=(inventory r).toFinset
  let weight:=chordWeight n H α β (fun a=>point (direction r (slot a)))
  induction A generalizing I Q with
  | nil => simp [readout,regular]
  | cons a as ih =>
    rw [readout,regular,Finset.mul_sum,Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro g hg
    by_cases bad : nearPins D (I.toFinset∪Q.toFinset) g
    · simp only [D] at bad
      rw [if_pos bad,if_pos bad,mul_zero,Rat.cast_zero]
    · simp only [D] at bad
      rw [if_neg bad,if_neg bad,ih,marks_next]
      have kern:=actual_kernel_step rp (slot a) (off a) H I Q g (realize a g hg) bad
      unfold leading chordWeight
      rw [kern]
      simp only [List.length_cons,pow_succ]
      push_cast
      ring

/-- The normalized error at leaves of the paper's admissible regular
tree is never amplified: there are at most n² choices at every node. -/
theorem readout_stability (n : ℕ) (np : 1≤n) (base : Axis→Finset Chord) (size : ∀a,(base a).card≤n^2)
    (D : Finset Direction) (P : List Site→List Site→List Axis→Prop)
    (preserve : ∀I Q a as, P I Q (a::as)→∀g∈base a,¬nearPins D (I.toFinset∪Q.toFinset) g→P (g.1::I) (g.2::Q) as)
    (F G : List Site→List Site→ℝ) (δ : ℝ) (dp : 0≤δ)
    (leaves : ∀I Q,P I Q []→|F I Q-G I Q|≤δ) (I Q : List Site) (A : List Axis) (initial : P I Q A) :
    |readout n base D F I Q A-readout n base D G I Q A|≤δ := by
  have pos : 0<(n:ℝ)^2:=pow_pos (by exact_mod_cast np : 0<(n:ℝ)) _
  induction A generalizing I Q with
  | nil => exact leaves I Q initial
  | cons a as ih =>
    rw [readout,readout,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑_g∈base a,δ/(n:ℝ)^2 := by
        apply Finset.sum_le_sum
        intro g hg
        by_cases bad : nearPins D (I.toFinset∪Q.toFinset) g
        · rw [if_pos bad,if_pos bad,sub_zero,abs_zero];positivity
        · rw [if_neg bad,if_neg bad,←sub_div,abs_div,abs_of_pos pos]
          exact div_le_div_of_nonneg_right (ih _ _ (preserve _ _ _ _ initial g hg bad)) pos.le
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have sz : ((base a).card:ℝ)≤(n:ℝ)^2:=by exact_mod_cast size a
        exact (mul_le_mul_of_nonneg_right sz (div_nonneg dp pos.le)).trans_eq (by field_simp)

end
end NoFourCircle.ThirdLayer.LocalProbeLoss
