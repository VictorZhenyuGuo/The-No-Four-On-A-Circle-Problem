import NoFourOnACircleV3_2_ThirdGraph
import NoFourOnACircleV3_2_SecondParameters

namespace NoFourCircle.ThirdGraph
open FirstLineGraph FirstDirections SecondGraph PaperScale NibbleSchedule
noncomputable section
open scoped BigOperators

def slots (r : ℕ) : List (Role r) := (List.finRange (2*(inventory r).length)).flatMap (fun i=>List.replicate (multiplicity i) i)

private theorem sum_dirs {M : Type} [AddCommMonoid M] (r : ℕ) (f : ZPoint→M) :
    (∑i, f (direction r i))=∑d∈heavy r,f d := by
  rw [←List.sum_ofFn]
  change (List.ofFn (f ∘ (inventory r).get)).sum=_
  rw [←List.map_ofFn,List.ofFn_get]
  symm
  simpa only [Finset.toList_toFinset] using List.sum_toFinset f (Finset.nodup_toList (heavy r))

private theorem slot_sum {M : Type} [AddCommMonoid M] (r : ℕ) (f : ℝ→M) :
    ((slots r).map (fun i=>f (pairedTheta r i))).sum =
       (∑d∈heavy r, f (lineCap d)) + (∑d∈heavy r, f (axisCap d)) + ∑d∈heavy r, f (axisCap d) := by
  have rows (ls : List (Role r)) :
      ((ls.flatMap (fun i=>List.replicate (multiplicity i) i)).map (fun i=>f (pairedTheta r i))).sum=
      (ls.map (fun i=>multiplicity i • f (pairedTheta r i))).sum := by
    induction ls with
    | nil => simp
    | cons j ls ih => simp [ih]
  rw [slots,rows,←List.ofFn_eq_map,List.sum_ofFn]
  rw [←(finProdFinEquiv : Fin 2 × Dir r ≃ Role r).sum_comp (fun i=>multiplicity i • f (pairedTheta r i)),
    Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [multiplicity,pairedTheta,two_nsmul,Finset.sum_add_distrib,add_assoc]
  rw [sum_dirs r (fun d=>f (lineCap d)),sum_dirs r (fun d=>f (axisCap d))]

open scoped Classical in
theorem budget (r : ℕ) :
    ((slots r).filter (fun i=> !decide (2*pairedTheta r i≤1))).length≤336 ∧
    (((slots r).filter (fun i=>decide (2*pairedTheta r i≤1))).map (pairedTheta r)).sum≤80*r := by
  have size (ls : List (Role r)) :
      (ls.filter (fun i=> !decide (2*pairedTheta r i≤1))).length=
      (ls.map (fun i=>if 2*pairedTheta r i≤1 then 0 else 1)).sum := by
    induction ls with
    | nil => rfl
    | cons i ls ih => by_cases h:2*pairedTheta r i≤1 <;> simp [h,ih,Nat.add_comm]
  have mass (ls : List (Role r)) :
      ((ls.filter (fun i=>decide (2*pairedTheta r i≤1))).map (pairedTheta r)).sum=
      (ls.map (fun i=>if 2*pairedTheta r i≤1 then pairedTheta r i else 0)).sum := by
    induction ls with
    | nil => rfl
    | cons i ls ih => by_cases h:2*pairedTheta r i≤1 <;> simp [h,ih]
  constructor
  · rw [size,slot_sum r (fun x=>if 2*x≤1 then 0 else (1:ℕ))]
    simp_rw [show ∀(x:ℝ),(if 2*x≤1 then 0 else (1:ℕ))=(if ¬2*x≤1 then 1 else 0) by intro x;split <;> simp_all,Finset.sum_boole]
    have h:=strong_lines_225 r
    have k:=strong_axes r
    convert (Nat.add_le_add (Nat.add_le_add h k) k).trans (by decide : 225+49+49≤336) using 1
  · rw [mass,slot_sum r (fun x=>if 2*x≤1 then x else 0)]
    have l : (∑ d∈heavy r,if 2*lineCap d≤1 then lineCap d else 0)≤32*r := by
      apply le_trans _ (mass_all r)
      apply Finset.sum_le_sum;intro d _
      split
      · exact le_rfl
      · dsimp [lineCap];positivity
    have a:=weak_axis_mass r
    rw [Finset.sum_filter] at a
    linarith [show (0:ℝ)≤r by positivity]

theorem rank (r : ℕ) (rp : 1≤r) : (slots r).length=3*(inventory r).length ∧
    0<(slots r).length ∧ (slots r).length≤100*r^2 := by
  have sum:=slot_sum r (fun _=>(1:ℕ))
  simp at sum
  have mass : (inventory r).length=(heavy r).card:=Finset.length_toList _
  have h:=Finset.card_le_card (Finset.filter_subset (fun d:ZPoint=>forward d ∧ Int.gcd d.1 d.2=1) (box r))
  change (heavy r).card≤(box r).card at h
  rw [count_box] at h
  have pos:=(second_rank r rp).1
  rw [mass] at pos ⊢
  constructor
  · omega
  · constructor
    · omega
    · nlinarith [Nat.mul_le_mul_left r rp]

end
end NoFourCircle.ThirdGraph
