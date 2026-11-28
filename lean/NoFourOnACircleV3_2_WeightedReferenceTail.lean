import NoFourOnACircleV3_2_SquareReferenceWeights
import NoFourOnACircleV3_2_AxisComparison

/-! # Normalized formal axis experiment at any ordinary order -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale FixedOrder
open FirstSource FirstDirections FirstLineGraph
open scoped BigOperators
noncomputable section
set_option exponentiation.threshold 12000

def retainedPartner {c n} (E : Construction c n) (d : Direction) (e : Chord) :=
  let m:=model E
  let ds:=m.dirs.filter (keepForced d)
  E.α*filteredReference m e.1 (.partner d false e.2) ds + E.β*filteredReference m e.1 (.partner d true e.2) ds

def remainingMasses {c n} (E : Construction c n) (d : Direction) (e f : Chord) :=
  ((remainingSlots e.1 (keepForced d) (model E).dirs++remainingSlots f.1 (keepForced d) (model E).dirs).map (referenceSlot E))

def axisFunctional {c n} (E : Construction c n) (d : Direction) (a : Axis) (fn : List ℚ→ℚ) :=
  let A:=reflectedPairs (grid n) (aligned d) a
  (∑e∈A,∑f∈A,(1-(model E).occupancy a)*retainedPartner E d e*retainedPartner E d f*fn (remainingMasses E d e f))/(n:ℚ)^4

theorem retained_partner_cap {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1)
    (β : 0≤E.β ∧ E.β≤1) (gates : ∀a,|1-(model E).occupancy a|≤1) (d : Direction) (e : Chord) (hp : e.1∈grid n) :
    |retainedPartner E d e|≤2*referenceCap E.H := by
  let m:=model E
  let ds:=m.dirs.filter (keepForced d)
  let V (l : Bool):=filteredReference m e.1 (.partner d l e.2) ds
  have cap (l) : |V l|≤referenceCap E.H:=filtered_reference_cap E α β gates e.1 hp _ ds List.filter_sublist
  change |E.α*V false+E.β*V true|≤_
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg α.1,abs_of_nonneg β.1,two_mul]
  exact add_le_add ((mul_le_mul α.2 (cap false) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    ((mul_le_mul β.2 (cap true) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- The sum includes both compulsory labels, the full response of every
retained line, the normalized denominator at each root and one shared gate. -/
theorem axis_functional_lipschitz {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1)
    (β : 0≤E.β ∧ E.β≤1) (gates : ∀a,|1-(model E).occupancy a|≤1)
    (d : Direction) (a : Axis) (F G : List ℚ→ℚ) (t : ℚ) (tp : 0≤t)
    (pointwise : ∀e∈reflectedPairs (grid n) (aligned d) a,∀f∈reflectedPairs (grid n) (aligned d) a,
      |F (remainingMasses E d e f)-G (remainingMasses E d e f)|≤t) :
    |axisFunctional E d a F-axisFunctional E d a G|≤(2*referenceCap E.H)^2*t := by
  let A:=reflectedPairs (grid n) (aligned d) a
  let C:=2*referenceCap E.H
  let h:=fun e f=>(1-(model E).occupancy a)*retainedPartner E d e*retainedPartner E d f
  have cp : 0≤C := by dsimp [C,referenceCap];positivity [E.width]
  have term (e) (he : e∈A) (f) (hf : f∈A) : |h e f|≤C^2 := by
    have ce:=retained_partner_cap E α β gates d e ((mem_pairs ..).mp he).1
    have cf:=retained_partner_cap E α β gates d f ((mem_pairs ..).mp hf).1
    dsimp only [h];rw [abs_mul,abs_mul,sq]
    exact mul_le_mul ((mul_le_mul (gates a) ce (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) cf (abs_nonneg _) cp
  have pos:=mul_nonneg (sq_nonneg C) tp
  have each (e) (he : e∈A) (f) (hf : f∈A) :
      |h e f*F (remainingMasses E d e f)-h e f*G (remainingMasses E d e f)|≤C^2*t := by
    rw [←mul_sub,abs_mul];exact mul_le_mul (term e he f hf) (pointwise e he f hf) (abs_nonneg _) (sq_nonneg C)
  have cap : (A.card:ℚ)≤(n:ℚ)^2 :=by exact_mod_cast (pair_count (grid n) (aligned d) a).trans (grid_card n)
  have v : (A.card:ℚ)^2*(C^2*t)≤(n:ℚ)^4*(C^2*t) := by simpa only [←pow_mul] using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2) pos
  change |(∑e∈A,∑f∈A,h e f*F (remainingMasses E d e f))/(n:ℚ)^4-(∑e∈A,∑f∈A,h e f*G (remainingMasses E d e f))/(n:ℚ)^4|≤C^2*t
  rw [←sub_div,abs_div,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0:ℚ)≤n) 4)]
  have nn : (0:ℚ)<n := by exact_mod_cast E.positive
  apply (div_le_iff₀ (pow_pos nn 4)).mpr
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have row (e) (he : e∈A) :
      |(∑f∈A,h e f*F (remainingMasses E d e f))-(∑f∈A,h e f*G (remainingMasses E d e f))| ≤∑_∈A,C^2*t := by
    rw [←Finset.sum_sub_distrib];exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (each e he))
  apply (Finset.sum_le_sum row).trans
  simpa only [Finset.sum_const,nsmul_eq_mul,←mul_assoc,←sq,mul_comm (C^2*t)] using v

private theorem factorial_eq (k : ℕ) : Bonferroni.factorial k=k.factorial := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Bonferroni.factorial,ih,Nat.factorial_succ,Nat.mul_comm]

theorem formal_tail {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gates : ∀a,|1-(model E).occupancy a|≤1) (d : Direction) (a : Axis) (k : ℕ) (F G : List ℚ→ℚ)
    (rem : ∀e∈reflectedPairs (grid n) (aligned d) a,∀f∈reflectedPairs (grid n) (aligned d) a,
      |F (remainingMasses E d e f)-G (remainingMasses E d e f)|≤Bonferroni.elementary (remainingMasses E d e f) k) :
    |axisFunctional E d a F-axisFunctional E d a G|≤(2*referenceCap E.H)^2*((256:ℚ)^k/k.factorial) := by
  apply axis_functional_lipschitz E α β gates d a F G _ (by positivity)
  intro e he f hf
  apply (rem e he f hf).trans
  have w:=square_ordinary_factorial E α β e.1 f.1 ((mem_pairs ..).mp he).1 ((mem_pairs ..).mp hf).1 d d k
  dsimp only at w
  rw [factorial_eq,mul_comm (k.factorial:ℚ)] at w
  exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mpr w

end
end NoFourCircle.ThirdLayer.SquareReference
