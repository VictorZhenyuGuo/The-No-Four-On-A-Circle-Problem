import NoFourOnACircleV3_2_FirstMatching
namespace NoFourCircle.FirstDirections
open FirstLineGraph NibbleSchedule
open scoped BigOperators
noncomputable section

def axisCap (d : ZPoint) : ℝ := min 1 (8/(height d:ℝ)^2)

/-- The height-three box contains all strong axis types. -/
theorem strong_axes (r : ℕ) :
    ((heavy r).filter (fun d=>¬2*axisCap d≤1)).card≤49 := by
  have sub : (heavy r).filter (fun d=>¬2*axisCap d≤1)⊆box 3 := by
    intro d hd
    rw [mem_box]
    obtain ⟨_,big⟩ := Finset.mem_filter.mp hd
    by_contra! bad
    have h : (4:ℝ)≤height d := by exact_mod_cast (show 4≤height d by omega)
    have pos : (0:ℝ)<height d := by linarith
    have a := min_le_right (1:ℝ) (8/(height d:ℝ)^2)
    have b : 8/(height d:ℝ)^2≤1/2 := (div_le_iff₀ (sq_pos_of_pos pos)).2 (by nlinarith)
    change ¬2*min 1 (8/(height d:ℝ)^2)≤1 at big
    linarith
  exact (Finset.card_le_card sub).trans (by rw [count_box]; decide)

/-- Using the square boundary count 8h already suffices for both layers. -/
theorem weak_axis_mass (r : ℕ) :
    ∑d∈(heavy r).filter (fun d=>2*axisCap d≤1),axisCap d≤16*r := by
  let D := (heavy r).filter (fun d=>2*axisCap d≤1)
  have sizes {d : ZPoint} (hd : d∈D) : 4≤height d ∧ height d≤r := by
    obtain ⟨h,weak⟩ := Finset.mem_filter.mp hd
    have pos := (Finset.mem_filter.mp h).2.1
    have h0 : 0<height d := by
      by_contra! hz
      have a : d.1=0 := Int.natAbs_eq_zero.mp (by dsimp [height] at hz; omega)
      have b : d.2=0 := Int.natAbs_eq_zero.mp (by dsimp [height] at hz; omega)
      simp [forward,a,b] at pos
    refine ⟨?_,(mem_box _ d).mp (Finset.mem_filter.mp h).1⟩
    by_contra! bad
    have hlo : (1:ℝ)≤height d := by exact_mod_cast h0
    have hup : (height d:ℝ)≤3 := by exact_mod_cast (show height d≤3 by omega)
    change 2*min 1 (8/(height d:ℝ)^2)≤1 at weak
    have v : (1/2:ℝ)<8/(height d:ℝ)^2 := (lt_div_iff₀ (by positivity)).2 (by nlinarith)
    have z := lt_min (show (1/2:ℝ)<1 by norm_num) v
    linarith
  have into : ∀d∈D,height d∈Finset.Icc 1 r := by
    intro d h; exact Finset.mem_Icc.mpr ⟨(by have := (sizes h).1; omega),(sizes h).2⟩
  change ∑d∈D,axisCap d≤_
  rw [←Finset.sum_fiberwise_of_maps_to into axisCap]
  calc
    _ ≤ ∑h∈Finset.Icc 1 r,(16:ℝ) := by
      apply Finset.sum_le_sum; intro h hh
      let F := D.filter (fun d=>height d=h)
      change ∑d∈F,axisCap d≤16
      by_cases ne : F.Nonempty
      · obtain ⟨x,hx⟩ := ne
        have h4 : 4≤h := by obtain ⟨i,e⟩ := Finset.mem_filter.mp hx; exact e ▸ (sizes i).1
        have z : (4:ℝ)≤h := by exact_mod_cast h4
        have p : (0:ℝ)<h := by linarith
        have ct : F.card≤8*h := (Finset.card_le_card (show F⊆(heavy r).filter (fun d=>height d=h) by
          intro d hd; obtain ⟨a,b⟩ := Finset.mem_filter.mp hd; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1,b⟩)).trans (count_shell r h (by omega))
        calc
          _ ≤ ∑_d∈F,8/(h:ℝ)^2 := by
            apply Finset.sum_le_sum; intro d hd
            simp only [axisCap,(Finset.mem_filter.mp hd).2,min_le_right]
          _ = (F.card:ℝ)*(8/(h:ℝ)^2) := by simp
          _ ≤ (8*(h:ℝ))*(8/(h:ℝ)^2) := by gcongr; exact_mod_cast ct
          _ ≤ 16 := by rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne]; simp
    _ = _ := by simp [Nat.card_Icc,mul_comm]

theorem strong_lines_225 (r : ℕ) :
    ((heavy r).filter (fun d=>¬2*lineCap d≤1)).card≤225 := by
  have sub : (heavy r).filter (fun d=>¬2*lineCap d≤1)⊆box 7 := by
    intro d hd; rw [mem_box]
    have big := (Finset.mem_filter.mp hd).2
    by_contra! bad
    have h : (8:ℝ)≤height d := by exact_mod_cast (show 8≤height d by omega)
    have a := min_le_right (1:ℝ) (4/(height d:ℝ))
    have z : 4/(height d:ℝ)≤1/2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    change ¬2*min 1 (4/(height d:ℝ))≤1 at big
    linarith
  exact (Finset.card_le_card sub).trans (by rw [count_box]; decide)

end
end NoFourCircle.FirstDirections
