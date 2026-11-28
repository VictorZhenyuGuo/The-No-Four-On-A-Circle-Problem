import NoFourOnACircleV3_1
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace NoFourCircle.ThirdLayer.AxisVacancy

noncomputable section
open scoped BigOperators

def reflectedPairs (grid : Finset Site) (heavy : Site→Site→Bool) (a : Axis) : Finset (Site×Site) := by
  classical
  exact (grid.product grid).filter fun e=>e.1≠e.2 ∧ heavy e.1 e.2=true ∧ ProbeGraph.axisOf e.1 e.2=a

theorem mem_pairs (grid : Finset Site) (heavy : Site→Site→Bool) (a : Axis) (e : Site×Site) :
    e∈reflectedPairs grid heavy a ↔ e.1∈grid ∧ e.2∈grid ∧ e.1≠e.2 ∧ heavy e.1 e.2=true ∧ ProbeGraph.axisOf e.1 e.2=a := by
  classical
  simp [reflectedPairs,and_assoc]

/-- On one fixed geometric axis the first endpoint determines its reflected
partner. The bound counts the oriented orders used by the two layers. -/
theorem pair_count (grid : Finset Site) (heavy : Site→Site→Bool) (a : Axis) :
    (reflectedPairs grid heavy a).card≤grid.card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro e he; exact ((mem_pairs _ _ _ _).mp he).1
  · intro e he f hf eqn
    have be := ((mem_pairs _ _ _ _).mp he).2.2.2.2
    have bf := ((mem_pairs _ _ _ _).mp hf).2.2.2.2
    change e.1=f.1 at eqn; rw [eqn] at be
    exact Prod.ext eqn (ProbeGraph.opposite_unique (be.trans bf.symm))

def singleHit (S T : List Site) (e : Site×Site) : ℚ := if e.1∈S ∧ e.2∈T then 1 else 0

theorem one_minus_vacancy (grid : Finset Site) (heavy : Site→Site→Bool) (a : Axis) (S T : List Site)
    (hS : ∀x∈S,x∈grid) (hT : ∀x∈T,x∈grid)
    (oneChord : ∀e∈reflectedPairs grid heavy a,∀f∈reflectedPairs grid heavy a,
      e.1∈S→e.2∈T→f.1∈S→f.2∈T→e=f) :
    1-vacancy heavy S T a=∑e∈reflectedPairs grid heavy a,singleHit S T e := by
  classical
  by_cases oc : occupied heavy S T a
  · obtain ⟨u,us,v,vt,ne,he,axis⟩ := (occupied_iff_chord _ _ _ _).mp oc
    have uv : (u,v)∈reflectedPairs grid heavy a := (mem_pairs _ _ _ _).mpr ⟨hS _ us,hT _ vt,ne,he,axis⟩
    rw [Finset.sum_eq_single_of_mem (u,v) uv]
    · simp [vacancy,oc,singleHit,us,vt]
    · intro e he neq; unfold singleHit; split
      · rename_i hit; exact False.elim (neq (oneChord e he (u,v) uv hit.1 hit.2 us vt))
      · rfl
  · have zero (e : Site×Site) (he : e∈reflectedPairs grid heavy a) : singleHit S T e=0 := by
      unfold singleHit; split
      · rename_i hit; have pair := (mem_pairs _ _ _ _).mp he
        exact False.elim (oc ((occupied_iff_chord _ _ _ _).mpr ⟨e.1,hit.1,e.2,hit.2,pair.2.2⟩))
      · rfl
    rw [Finset.sum_eq_zero zero]; simp [vacancy,oc]

/-- For each oriented reflected pair let density/n² be its two-labelled-site
leading probability. A scaled pair error at most eps implies a vacancy
error at most eps. The law may have arbitrary dependencies across pairs. -/
theorem vacancy_of_two_point_law {Ω : Type*} (outcomes : Finset Ω) (mass : Ω→ℚ)
    (normalized : ∑o∈outcomes,mass o=1) (grid : Finset Site) (n : ℕ) (hn : 0<n) (size : grid.card≤n^2)
    (heavy : Site→Site→Bool) (a : Axis) (S T : Ω→List Site) (density : Site×Site→ℚ) {eps : ℚ} (nonneg : 0≤eps)
    (hS : ∀o∈outcomes,∀x∈S o,x∈grid) (hT : ∀o∈outcomes,∀x∈T o,x∈grid)
    (oneChord : ∀o∈outcomes,∀e∈reflectedPairs grid heavy a,∀f∈reflectedPairs grid heavy a,
      e.1∈S o→e.2∈T o→f.1∈S o→f.2∈T o→e=f)
    (pairLaw : ∀e∈reflectedPairs grid heavy a,
      |(∑o∈outcomes,mass o*singleHit (S o) (T o) e)-density e/(n:ℚ)^2|≤eps/(n:ℚ)^2) :
    |(∑o∈outcomes,mass o*vacancy heavy (S o) (T o) a)-
      (1-(∑e∈reflectedPairs grid heavy a,density e)/(n:ℚ)^2)|≤eps := by
  classical
  let P := reflectedPairs grid heavy a
  let hit := fun e=>∑o∈outcomes,mass o*singleHit (S o) (T o) e
  have occ :
      (∑o∈outcomes,mass o*vacancy heavy (S o) (T o) a)=1-∑e∈P,hit e := by
    rw [←normalized,←Finset.sum_comm]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro o ho
    have k := one_minus_vacancy grid heavy a (S o) (T o) (hS o ho) (hT o ho) (oneChord o ho)
    change 1-vacancy _ _ _ _=∑e∈P,singleHit (S o) (T o) e at k
    rw [←Finset.mul_sum,←k]; ring
  have scalePos : 0<(n:ℚ)^2 := by exact pow_pos (by exact_mod_cast hn) _
  have c : (P.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (pair_count grid heavy a).trans size
  have bound := Finset.abs_sum_le_sum_abs (fun e=>hit e-density e/(n:ℚ)^2) P
  have b := Finset.sum_le_sum (s:=P) (fun e he=>pairLaw e he)
  have cb := mul_le_mul_of_nonneg_right c (div_nonneg nonneg scalePos.le)
  rw [occ,div_eq_mul_inv,Finset.sum_mul]
  simp only [←div_eq_mul_inv]
  have rev : 1-(∑e∈P,hit e)-(1-∑e∈P,density e/(n:ℚ)^2)= -(∑e∈P,(hit e-density e/(n:ℚ)^2)) := by rw [Finset.sum_sub_distrib]; ring
  rw [rev,abs_neg]
  refine bound.trans (b.trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ (n:ℚ)^2*(eps/(n:ℚ)^2) := cb
    _ = eps := by field_simp
end
end NoFourCircle.ThirdLayer.AxisVacancy
