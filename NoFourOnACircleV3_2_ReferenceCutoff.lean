import NoFourOnACircleV3_2_WeightedReferenceTail
import NoFourOnACircleV3_2_ReferenceProduct

/-! # Integrating the two fully weighted reference roots, including their common trial -/
namespace NoFourCircle.ThirdLayer.SquareReference
open AxisVacancy TwoAxisRoots TwoColourPopulation PopulationTransfer PaperScale FixedOrder
open FirstSource FirstDirections FirstLineGraph
open scoped BigOperators
noncomputable section

private theorem weighted_product {c n} (E : Construction c n) (d : Direction) (e : Chord) (hp : e.1∈grid n) :
    referenceWeight (model E) d e=retainedPartner E d e*
      Bonferroni.survive ((remainingSlots e.1 (keepForced d) (model E).dirs).map (referenceSlot E)) := by
  unfold referenceWeight
  rw [reference_product E e.1 hp d (.partner d false e.2) rfl,
      reference_product E e.1 hp d (.partner d true e.2) rfl]
  unfold retainedReference retainedPartner
  change E.α*(_*_)+E.β*(_*_)=(E.α*_+E.β*_)*_
  ring

theorem reference_full {c n} (E : Construction c n) (d : Direction) (a : Axis) :
    formalMoment E d a=axisFunctional E d a Bonferroni.survive := by
  unfold formalMoment axisFunctional
  rw [reference_second (model E) n d a (grid n).nodup_toList (Finset.toList_toFinset _)]
  apply congrArg (fun t : ℚ=>t/(n:ℚ)^4)
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  rw [weighted_product E d e ((mem_pairs ..).mp he).1,weighted_product E d f ((mem_pairs ..).mp hf).1]
  simp only [remainingMasses,Bonferroni.survive,List.map_append,List.prod_append]
  ring

private theorem ranges {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (d : Direction) (e f : Chord) (pe : e.1∈grid n) (pf : f.1∈grid n) :
    ∀x∈remainingMasses E d e f,0≤x ∧ x≤1 := by
  intro x hx
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hx
  exact (List.mem_append.mp ht).elim (valid_slot E α β e.1 pe d t) (valid_slot E α β f.1 pf d t)

theorem reference_truncation {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gates : ∀a,|1-(model E).occupancy a|≤1) (d : Direction) (a : Axis) (k : ℕ) :
    |formalMoment E d a-axisFunctional E d a (fun x=>Bonferroni.alternate x k)|≤
      (2*referenceCap E.H)^2*((256:ℚ)^k/k.factorial) := by
  rw [reference_full]
  apply formal_tail E α β gates d a k
  intro e he f hf
  exact Bonferroni.independent_remainder _ (ranges E α β d e f ((mem_pairs ..).mp he).1 ((mem_pairs ..).mp hf).1) k

private theorem elem_pos (xs : List ℚ) (pos : ∀x∈xs,0≤x) (k : ℕ) : 0≤Bonferroni.elementary xs k := by
  induction xs generalizing k with
  | nil=>cases k <;> simp [Bonferroni.elementary]
  | cons x xs ih=>
    cases k with
    | zero=>exact zero_le_one
    | succ k=>
      have sub y (hy : y∈xs) :=pos y (List.mem_cons_of_mem _ hy)
      exact add_nonneg (ih sub _) (mul_nonneg (pos _ List.mem_cons_self) (ih sub _))

theorem reference_next {c n} (E : Construction c n) (α : 0≤E.α ∧ E.α≤1) (β : 0≤E.β ∧ E.β≤1)
    (gates : ∀a,|1-(model E).occupancy a|≤1) (d : Direction) (a : Axis) (k : ℕ) :
    |axisFunctional E d a (fun x=>Bonferroni.elementary x k)|≤(2*referenceCap E.H)^2*((256:ℚ)^k/k.factorial) := by
  have zero : axisFunctional E d a (fun _=>0)=0:=by simp [axisFunctional]
  rw [←sub_zero (axisFunctional ..),←zero]
  apply formal_tail E α β gates d a k
  intro e he f hf
  dsimp only
  rw [sub_zero,abs_of_nonneg (elem_pos _ (fun x hx=>(ranges E α β d e f ((mem_pairs ..).mp he).1 ((mem_pairs ..).mp hf).1 x hx).1) k)]

end
end NoFourCircle.ThirdLayer.SquareReference
