import NoFourOnACircleV3_2_AxisBudget
namespace NoFourCircle.FirstDirections
open scoped BigOperators
noncomputable section

abbrev Tags (r : ℕ) := Fin (2*(inventory r).length)
def pairedTheta (r : ℕ) (i : Tags r) : ℝ :=
  let z : Fin 2 × Fin (inventory r).length := finProdFinEquiv.symm i
  if z.1=0 then lineCap (direction r z.2) else axisCap (direction r z.2)

private theorem sum_dirs {M : Type} [AddCommMonoid M] (r : ℕ) (f : ZPoint→M) :
    (∑i, f (direction r i))=∑d∈heavy r,f d := by
  rw [←List.sum_ofFn]
  change (List.ofFn (f ∘ (inventory r).get)).sum=_
  rw [←List.map_ofFn,List.ofFn_get]
  symm
  simpa only [Finset.toList_toFinset] using List.sum_toFinset f (Finset.nodup_toList (heavy r))

private theorem split_types {M : Type} [AddCommMonoid M] (r : ℕ) (f : ℝ→M) :
    (∑i, f (pairedTheta r i)) =
       (∑d∈heavy r, f (lineCap d)) + ∑d∈heavy r, f (axisCap d) := by
  rw [←(finProdFinEquiv : Fin 2 × Fin (inventory r).length ≃ Tags r).sum_comp
    (fun i=> f (pairedTheta r i)),Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [pairedTheta]
  exact congrArg₂ _ (sum_dirs r (fun d=>f (lineCap d))) (sum_dirs r (fun d=>f (axisCap d)))

private theorem list_sum (m : ℕ) {M : Type} [AddCommMonoid M] (f : Fin m→M) :
    ((List.finRange m).map f).sum=∑i,f i := by
  rw [←List.ofFn_eq_map,List.sum_ofFn]

private theorem filtered_sum {α : Type} (ls : List α) (f : α→ℝ) (p : α→Bool) :
    ((ls.filter p).map f).sum=(ls.map (fun x=> if p x then f x else 0)).sum := by
  induction ls with
  | nil => simp
  | cons i ls ih => cases h : p i <;> simp [h,ih]

private theorem filtered_size {α : Type} (ls : List α) (p : α→Bool) :
    (ls.filter p).length=(ls.map (fun x=> if p x then 1 else 0)).sum := by
  induction ls with
  | nil => rfl
  | cons i ls ih => cases h : p i <;> simp [h,ih,Nat.add_comm]

theorem paired_budget (r : ℕ) :
    (((List.finRange (2*(inventory r).length)).filter (fun i=> !decide (2*pairedTheta r i≤1))).length≤336 ∧
    (((List.finRange (2*(inventory r).length)).filter (fun i=>decide (2*pairedTheta r i≤1))).map
        (pairedTheta r)).sum≤80*r) := by
  constructor
  · rw [filtered_size,list_sum]
    change (∑ i, (fun u : ℝ=> if !decide (2*u≤1) then (1:ℕ) else 0) (pairedTheta r i))≤_
    rw [split_types r (fun u : ℝ=>if !decide (2*u≤1) then (1:ℕ) else 0)]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,Finset.sum_boole]
    have a := strong_lines_225 r
    have b := strong_axes r
    exact (Nat.add_le_add a b).trans (by decide)
  · rw [filtered_sum,list_sum]
    change (∑ i, (fun u : ℝ=> if decide (2*u≤1) then u else 0) (pairedTheta r i))≤_
    rw [split_types r (fun u : ℝ=>if decide (2*u≤1) then u else 0)]
    simp only [decide_eq_true_eq]
    have l : (∑ d∈heavy r,if 2*lineCap d≤1 then lineCap d else 0)≤32*r := by
      apply le_trans _ (mass_all r)
      apply Finset.sum_le_sum; intro d _
      split
      · exact le_rfl
      · dsimp [lineCap]; positivity
    have a := weak_axis_mass r
    rw [Finset.sum_filter] at a
    linarith [show (0:ℝ)≤r by positivity]

end
end NoFourCircle.FirstDirections
