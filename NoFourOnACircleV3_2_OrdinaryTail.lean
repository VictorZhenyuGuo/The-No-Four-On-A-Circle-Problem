import NoFourOnACircleV3_2_Directions

/-! # Absolute factorial tail constant for ordinary slots at two roots -/
namespace NoFourCircle.ThirdLayer.OrdinaryTail
open FirstDirections FirstLineGraph
open scoped BigOperators
noncomputable section

def slot (n h : ℕ) : ℚ := (1/(h:ℚ)+1/(n:ℚ))*(2/(h:ℚ)^2+1/(n:ℚ))

private theorem per_shell (n h : ℕ) (one : 1≤h) (lim : h≤n) :
    (h:ℚ)*slot n h ≤ 4*(1/(h:ℚ)-1/((h:ℚ)+1))+4/(n:ℚ) := by
  let a : ℚ := h
  let b : ℚ := n
  have a1 : 1≤a := by dsimp [a];exact_mod_cast one
  have ab : a≤b := by dsimp [a,b];exact_mod_cast lim
  have ap : 0<a := lt_of_lt_of_le zero_lt_one a1
  have bp : 0<b := ap.trans_le ab
  have id : (h:ℚ)*slot n h=2/a^2+1/b+2/(b*a)+a/b^2 := by
    change a*((1/a+1/b)*(2/a^2+1/b))=_
    field_simp;ring
  have l1 : 2/(b*a)≤2/b :=
    div_le_div_of_nonneg_left (by norm_num) bp (by nlinarith only [mul_le_mul_of_nonneg_left a1 bp.le])
  have l2 : a/b^2≤1/b := by rw [div_le_div_iff₀ (sq_pos_of_pos bp) bp];nlinarith only [mul_le_mul_of_nonneg_right ab bp.le]
  have l3 : 2/a^2≤4*(1/a-1/(a+1)) := by
    have p : 0<a+1 := by linarith only [ap]
    field_simp
    nlinarith only [a1]
  rw [id]
  change _≤4*(1/a-1/(a+1))+4/b
  simp only [div_eq_mul_inv] at l1 l2 l3 ⊢
  linarith only [l1,l2,l3]

private theorem reciprocal_sum (r : ℕ) :
    (∑h∈Finset.Icc 1 r,(1/(h:ℚ)-1/((h:ℚ)+1)))=1-1/((r:ℚ)+1) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih]
    push_cast;ring

theorem sum_slots {n r : ℕ} (pos : 0<n) (bound : r≤n) :
    (∑d∈heavy r,slot n (height d))≤64 := by
  have into : ∀d∈heavy r,height d∈Finset.Icc 1 r := by
    intro d hd
    have geo := (mem_box ..).mp (Finset.mem_filter.mp hd).1
    have orient := (Finset.mem_filter.mp hd).2.1
    have non : 0<height d := by
      by_contra! z
      have x : d.1=0 := Int.natAbs_eq_zero.mp (by dsimp [height] at z;omega)
      have y : d.2=0 := Int.natAbs_eq_zero.mp (by dsimp [height] at z;omega)
      simp [forward,x,y] at orient
    exact Finset.mem_Icc.mpr ⟨non,geo⟩
  rw [←Finset.sum_fiberwise_of_maps_to into (fun d=>slot n (height d))]
  calc
    _ ≤ ∑h∈Finset.Icc 1 r, 8*(4*(1/(h:ℚ)-1/((h:ℚ)+1))+4/(n:ℚ)) := by
      apply Finset.sum_le_sum;intro h hh
      obtain ⟨h1,hr⟩:=Finset.mem_Icc.mp hh
      have exactHeight : (∑d∈(heavy r).filter (fun d=>height d=h),slot n (height d)) =
          ((heavy r).filter (fun d=>height d=h)).card*slot n h := by
        calc
          _ = ∑ _d∈(heavy r).filter (fun d=>height d=h),slot n h := by
            apply Finset.sum_congr rfl;intro d hd;rw [(Finset.mem_filter.mp hd).2]
          _ = _ := by simp
      rw [exactHeight]
      have z := mul_le_mul_of_nonneg_right (show (((heavy r).filter (fun d=>height d=h)).card:ℚ)≤8*(h:ℚ)
        by exact_mod_cast count_shell r h h1) (show 0≤slot n h by unfold slot;positivity)
      exact z.trans ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left (per_shell n h h1 (hr.trans bound)) (by norm_num)))
    _ ≤ 64 := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,reciprocal_sum]
      simp only [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_one_sub_one]
      have raw : (r:ℚ)≤n := by exact_mod_cast bound
      have p : (0:ℚ)<n := by exact_mod_cast pos
      have z:=mul_le_mul_of_nonneg_right raw (show 0≤4/(n:ℚ) by positivity)
      have one : (n:ℚ)*(4/(n:ℚ))=4 := by field_simp
      rw [one] at z
      linarith only [z,show 0≤1/((r:ℚ)+1) by positivity]

/-- Two roots and two possible labels give four slots per direction. -/
theorem four_slot_sum {n r : ℕ} (pos : 0<n) (bound : r≤n) :
    4*(∑d∈heavy r,slot n (height d))≤256 := by linarith only [sum_slots pos bound]

end
end NoFourCircle.ThirdLayer.OrdinaryTail
