import NoFourOnACircleV3_3_HostRootLosses

/-! # Exact reference sums and omission bounds on arbitrary host carriers -/
namespace NoFourCircle.ThirdLayer.HostPairLoss
open AxisVacancy TwoAxisRoots
noncomputable section
attribute [local instance] Classical.propDecidable

theorem reference_sum (m : Model) (d : Direction) (a : Axis)
    (nd : m.grid.Nodup) :
    m.axisReference d a =
      (∑e∈reflectedPairs (m.grid.toFinset) (aligned d) a,referenceWeight m d e)/(m.n:ℚ)^2 := by
  classical
  unfold Model.axisReference FractionalClipping.total
  congr 1
  rw [←List.sum_toFinset _ nd ]
  unfold reflectedPairs
  rw [Finset.sum_filter]
  rw [show (m.grid.toFinset).product (m.grid.toFinset) = (m.grid.toFinset) ×ˢ (m.grid.toFinset) from rfl,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p _
  unfold FractionalClipping.total
  rw [←List.sum_toFinset _ nd ]
  apply Finset.sum_congr rfl
  intro u _
  simp only [referenceWeight]
  by_cases h : u=p
  · simp [h]
  · simp [h,Ne.symm h]

theorem reference_second (m : Model) (d : Direction) (a : Axis)
    (nd : m.grid.Nodup) :
    let A := reflectedPairs (m.grid.toFinset) (aligned d) a
    (1-m.occupancy a)*(m.axisReference d a)^2 =
      (∑e∈A,∑f∈A,(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f)/(m.n:ℚ)^4 := by
  rw [reference_sum m d a nd]
  dsimp only
  rw [div_pow, ←pow_mul, ←mul_div_assoc]
  congr 1
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  ring

theorem reference_losses (m : Model) (d : Direction) (a : Axis) (dirs : Finset Direction)
    (nz : ∀e∈dirs,e≠(0,0)) (n : ℕ) (np : 0<n) (A : Finset Chord) (included : A⊆reflectedPairs (grid n) (aligned d) a) (U : ℚ) (du : 1+(dirs.card:ℚ)≤U)
    (vac : |1-m.occupancy a|≤1)
    (wcap : ∀e∈A, |referenceWeight m d e|≤U) :
    let term := fun e f => |(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f|
    ((∑e∈A,term e e) + ∑e∈A,∑f∈A.filter (fun f=>f≠e ∧ Exceptional dirs e f),term e f)/(n:ℚ)^4 ≤
      5*U^3/n := by
  let term := fun e f => |(1-m.occupancy a)*referenceWeight m d e*referenceWeight m d f|
  let C := fun e=>A.filter (fun f=>f≠e ∧ Exceptional dirs e f)
  have nr : (0:ℚ)<n := by exact_mod_cast np
  have n1 : (1:ℚ)≤n := by exact_mod_cast np
  have d0 : (0:ℚ)≤dirs.card := by positivity
  have u1 : 1≤U := by linarith only [du,d0]
  have u0 : 0≤U := (by norm_num : (0:ℚ)≤1).trans u1
  have sz : (A.card:ℚ)≤(n:ℚ)^2 := by exact_mod_cast (Finset.card_le_card included).trans ((pair_count (grid n) (aligned d) a).trans (grid_card n))
  have cap (e) (he : e∈A) (f) (hf : f∈A) : term e f≤U^2 := by
    dsimp [term]
    rw [abs_mul,abs_mul,sq]
    exact mul_le_mul ((mul_le_mul vac (wcap e he) (abs_nonneg _) (by norm_num)).trans_eq (one_mul U))
      (wcap f hf) (abs_nonneg _) u0
  have small (e) : ((C e).card:ℚ)≤4*U*n := by
    have sub : C e ⊆ (reflectedPairs (grid n) (aligned d) a).filter (fun f=>Exceptional dirs e f) := fun f hf=>
      Finset.mem_filter.mpr ⟨included (Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2.2⟩
    have g : ((C e).card:ℚ)≤4*(1+(dirs.card:ℚ)*n) := by
      exact_mod_cast (Finset.card_le_card sub).trans (exceptional_per_root n dirs nz (aligned d) a e)
    linarith only [g,n1,mul_le_mul_of_nonneg_right du nr.le]
  have diag := Finset.sum_le_sum (s:=A) (fun e he=>cap e he e he)
  rw [Finset.sum_const,nsmul_eq_mul] at diag
  have diag' := diag.trans (mul_le_mul_of_nonneg_right sz (sq_nonneg U))
  have node (e) (he : e∈A) : (∑f∈C e,term e f)≤4*U*n*U^2 := by
    have z := Finset.sum_le_sum (s:=C e) (fun f hf=>cap e he f (Finset.mem_filter.mp hf).1)
    rw [Finset.sum_const,nsmul_eq_mul] at z
    exact z.trans (mul_le_mul_of_nonneg_right (small e) (sq_nonneg U))
  have exc := Finset.sum_le_sum node
  rw [Finset.sum_const,nsmul_eq_mul] at exc
  have cash := add_le_add diag' (exc.trans (mul_le_mul_of_nonneg_right sz (by positivity)))
  apply (div_le_div_iff₀ (pow_pos nr _) nr).2
  have mon := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le u1 n1) (by positivity : 0≤(n:ℚ)^3*U^2)
  nlinarith only [mul_le_mul_of_nonneg_right cash nr.le,mon]

end
end NoFourCircle.ThirdLayer.HostPairLoss
