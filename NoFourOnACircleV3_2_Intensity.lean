import NoFourOnACircleV3_2_Timetable
namespace NoFourCircle.ScheduleIntensity
open NibbleSchedule NibbleScale

/-- The deterministic number used for every graph with these multiplicities.
Only the list of type slots enters this definition. -/
def common {I : Type} (slots : List I) (θ : I → ℚ) (D : ℚ) (B : ℕ) : ℚ :=
  let b := 1/(B:ℚ)
  intensity slots θ (b^4) (b^5000) D (numberOfRounds B)

section
variable {G : FiniteTypedHypergraph} {k : G.VertexType → ℕ} {θ : G.VertexType → ℚ}
  {D : ℚ} {B R C : ℕ}

private theorem coefficients (inp : Input G k θ D B R C) :
    let b := 1/(B:ℚ)
    let slots := canonicalSlots G k
    let h := b^4
    let η := b^5000
    ∀ t<numberOfRounds B, D*P slots θ h η t≠0 ∧
      (∀ i, z (θ i) h η t≠0) ∧
      0≤probability slots θ h η D t ∧ 0≤slotProduct slots (q slots θ h η D t) := by
  dsimp only
  intro t ht
  let s := canonicalSlots G k
  let b := 1/(B:ℚ)
  have en := schedule_envelope s θ B R t D inp.base ht.le inp.logScale inp.rankCap
    inp.lowerD inp.upperD inp.typeRange inp.weakMass inp.strongCount
  dsimp only at en
  have bp : (0:ℚ)<B := by exact_mod_cast (show 0<B by have := inp.base; omega)
  have pp : 0<scale B (-100006) := zpow_pos bp _
  have cp : 0<scale B 97343 := zpow_pos bp _
  refine ⟨?_,?_,en.2.1.1,by linarith [en.2.2.2.2.1.1]⟩
  · intro d
    have lower := en.1.1
    change scale B (-100006) ≤ _ / (D*P s θ _ _ t) at lower
    rw [d,div_zero] at lower
    linarith
  · intro i zi
    have lower := (en.2.2.1 i).1
    unfold capacity at lower
    rw [zi,div_zero] at lower
    linarith

theorem sum_words (inp : Input G k θ D B R C) :
    let b := 1/(B:ℚ)
    let slots := canonicalSlots G k
    let p := probability slots θ (b^4) (b^5000) D
    let qₜ := fun t=>slotProduct slots (q slots θ (b^4) (b^5000) D t)
    ((List.range (numberOfRounds B)).map (fun t=>p t*Nibble.cumulative qₜ (t+1))).sum =
       common slots θ D B := by
  dsimp only
  unfold common intensity
  congr 1
  apply List.map_congr_left
  intro t ht
  congr 1
  exact cumulative_eq_P _ _ _ _ D _ (fun j hj=>(coefficients inp j (by have := List.mem_range.mp ht; omega)).1)
    (fun j hj i _=>(coefficients inp j (by have := List.mem_range.mp ht; omega)).2.1 i)

theorem word_nonnegative (inp : Input G k θ D B R C) (t : ℕ) (ht : t<numberOfRounds B) :
    let b := 1/(B:ℚ)
    let slots := canonicalSlots G k
    let qₜ := fun u=>slotProduct slots (q slots θ (b^4) (b^5000) D u)
    0≤probability slots θ (b^4) (b^5000) D t*Nibble.cumulative qₜ (t+1) := by
  dsimp only
  apply mul_nonneg (coefficients inp t ht).2.2.1
  unfold Nibble.cumulative
  generalize hl : List.range (t+1)=xs
  have bounded : ∀ u∈xs, u<numberOfRounds B := by
    rw [←hl]; intro u hu; have := List.mem_range.mp hu; omega
  clear hl
  induction xs with
  | nil => exact zero_le_one
  | cons u xs ih =>
    exact mul_nonneg ((coefficients inp u (bounded _ (by simp))).2.2.2)
      (ih (fun i hi=>bounded i (List.mem_cons_of_mem _ hi)))

theorem common_bounds (inp : Input G k θ D B R C) :
    1-3*(1/(B:ℚ)) ≤ D*common (canonicalSlots G k) θ D B ∧
    D*common (canonicalSlots G k) θ D B ≤ 1-2*(1/(B:ℚ)) := by
  have bp : (0:ℚ)<B := by exact_mod_cast (show 0<B by have := inp.base; omega)
  exact rational_intensity_bound _ _ _ _ inp.base inp.rankCap (lt_of_lt_of_le (zpow_pos bp _) inp.lowerD)
    (fun i=> ⟨le_trans (zpow_nonneg bp.le _) (inp.typeRange i).1,(inp.typeRange i).2⟩)

end
end NoFourCircle.ScheduleIntensity
