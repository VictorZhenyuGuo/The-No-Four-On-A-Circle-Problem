import NoFourOnACircleV3_2_ProbeTree
import NoFourOnACircleV3_2_RegularProbeSum
namespace NoFourCircle.ThirdLayer.LocalProbeLoss
open AxisVacancy TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Integrating a normalized inclusion readout commutes with summing
regular reflected chords, for arbitrary finite populations. -/
theorem readout_average {Ω : Type*} (S : Finset Ω) (m : Ω→ℝ) (n : ℕ) (base : Axis→Finset Chord)
    (D : Finset Direction) (F : Ω→List Site→List Site→ℝ) (I Q : List Site) (A : List Axis) :
    readout n base D (fun X Y=>∑j∈S,m j*F j X Y) I Q A=∑j∈S,m j*readout n base D (F j) I Q A := by
  induction A generalizing I Q with
  | nil => rfl
  | cons a as ih =>
    simp only [readout,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : nearPins D (I.toFinset∪Q.toFinset) g
    · simp [h]
    · simp only [if_neg h,ih,div_eq_mul_inv,Finset.sum_mul,mul_assoc]

def atomRead (n : ℕ) (S T : Finset Site) (I Q : List Site) : ℝ :=
  if I.toFinset⊆S ∧ Q.toFinset⊆T then (n:ℝ)^(I.length+Q.length) else 0

/-- There is at most one chosen chord per physical query axis, so the
sum over all regular branches is exactly an indicator at each atom. -/
theorem readout_atom (n : ℕ) (np : 1≤n) (base : Axis→Finset Chord) (D : Finset Direction)
    (S T : Finset Site) (use : Chord→Prop)
    (use_iff : ∀g,use g↔g.1∈S ∧ g.2∈T)
    (unique : ∀a,∀g∈base a,∀h∈base a,use g→use h→g=h)
    (I Q : List Site) (A : List Axis) :
    readout n base D (atomRead n S T) I Q A =
      if queryTree base use D (I.toFinset∪Q.toFinset) A then atomRead n S T I Q else 0 := by
  have np' : (0:ℝ)<n:=by exact_mod_cast np
  induction A generalizing I Q with
  | nil => simp [readout,queryTree]
  | cons a as ih =>
    rw [readout]
    let good:=fun g : Chord=> use g ∧ ¬nearPins D (I.toFinset∪Q.toFinset) g ∧
      queryTree base use D ((I.toFinset∪Q.toFinset)∪ends g) as
    have per (g : Chord) :
        (if nearPins D (I.toFinset∪Q.toFinset) g then 0 else
          readout n base D (atomRead n S T) (g.1::I) (g.2::Q) as/(n:ℝ)^2) =
        if good g then atomRead n S T I Q else 0 := by
      rw [ih,marks_next]
      unfold atomRead good
      simp only [List.toFinset_cons,Finset.insert_subset_iff,use_iff,List.length_cons]
      by_cases hit : nearPins D (I.toFinset∪Q.toFinset) g
      · simp [hit]
      by_cases later : queryTree base use D ((I.toFinset∪Q.toFinset)∪ends g) as
      · by_cases home : I.toFinset⊆S ∧ Q.toFinset⊆T
        · by_cases ev : g.1∈S ∧ g.2∈T
          · simp only [home.1,home.2,ev.1,ev.2,later,hit,not_false_eq_true,true_and,if_true,if_false]
            rw [show I.length+1+(Q.length+1)=I.length+Q.length+2 by omega,pow_add]
            field_simp
          · push_neg at ev
            by_cases h : g.1∈S <;> simp [hit,h,ev,home] at *
        · by_cases h : I.toFinset⊆S <;> by_cases k : Q.toFinset⊆T <;> simp_all
      · simp only [hit,later,if_false,and_false,zero_div]
    simp_rw [per]
    by_cases ex : ∃g∈base a,good g
    · obtain ⟨g,hg,also⟩:=ex
      rw [if_pos (show queryTree _ _ _ _ (a::as) from ⟨g,hg,also⟩),Finset.sum_eq_single g,if_pos also]
      · intro h hh ne
        exact if_neg (fun x=>ne (unique a h hh g hg x.1 also.1))
      · exact fun m=>(m hg).elim
    · rw [if_neg (show ¬queryTree _ _ _ _ (a::as) from ex)]
      exact Finset.sum_eq_zero (fun g hg=>if_neg (fun x=>ex ⟨g,hg,x⟩))

end
end NoFourCircle.ThirdLayer.LocalProbeLoss
