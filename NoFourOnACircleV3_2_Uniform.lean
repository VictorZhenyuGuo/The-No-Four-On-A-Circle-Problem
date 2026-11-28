import NoFourOnACircleV3_2_JointPath
import NoFourOnACircleV3_2_Intensity
namespace NoFourCircle.UniformNibble
open NibbleScale NibbleProcess NibbleSchedule CheckedRound

private theorem first_cap {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ}
    {θ : G.VertexType→ℚ} {D : ℚ} {B : ℕ} (caps : G.DegreeCaps D θ) :
    Cap k θ D B 0 (initial G) := by
  intro v
  change (G.degree v:ℚ) ≤ _
  have prodOne (l : List G.VertexType) : P l θ ((b B)^4) ((b B)^5000) 0=1 := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      change z (θ x) _ _ 0 * P xs θ _ _ 0=1
      rw [ih]
      simp only [z,geometricTime,mul_zero,sub_zero,mul_one]
  unfold capacity
  rw [prodOne]
  simpa only [pow_zero,mul_one,z,geometricTime,mul_zero,sub_zero,div_one] using caps v

/-- The full simultaneous inclusion law of the sampled matching. The
intensity is common to all graphs with these slots and parameters. -/
theorem dyadic_uniform {G : FiniteTypedHypergraph} {k : G.VertexType→ℕ}
    {θ : G.VertexType→ℚ} {D : ℚ} {B R C : ℕ} (inp : Input G k θ D B R C)
    (verts : G.vertexCount≤B^300003) (caps : G.DegreeCaps D θ) :
    G.UniformMatchingLaw (matchingLaw G (rounds inp))
      (ScheduleIntensity.common (canonicalSlots G k) θ D B) (scale B (-51000)) (B^10001) := by
  let rs := rounds inp
  let T := numberOfRounds B
  let wordWeight := fun t=> p G k θ D B t * Nibble.cumulative (Q G k θ D B) (t+1)
  have len : rs.length=T := tailRounds_length _ _ _ _
  have total : ((List.range rs.length).map wordWeight).sum=ScheduleIntensity.common (canonicalSlots G k) θ D B := by
    rw [len]
    exact ScheduleIntensity.sum_words inp
  have ep : 0≤scale B (-51000) := zpow_nonneg (Nat.cast_nonneg _) _
  rw [←total]
  apply uniform_matching_of_timetables G rs wordWeight _ _ ep
  · apply List.sum_nonneg
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rw [len] at ha
    exact ScheduleIntensity.word_nonnegative inp a (List.mem_range.mp ha)
  · intro es hm small _ word valid
    have V := (Timetable.assignment_spec word rs.length es.length).mp valid
    have inside : ∀t∈word,t<T := by simpa [len] using V.2
    have h := path_from_initial inp verts (first_cap caps) word es V.1 inside hm small
    have time : T≤B^4 := by
      change B^3*(B-2)≤B^4
      rw [show B^4=B^3*B from pow_succ _ _]
      exact Nat.mul_le_mul_left (B^3) (Nat.sub_le B 2)
    have f := Timetable.accumulated B T inp.base time
    let W := Timetable.baseline word (p G k θ D B) (Q G k θ D B) 0 T
    have form : W=Nibble.product (word.map wordWeight) := Timetable.full_weight _ _ _ _ inside
    rw [time_event_is_path _ _ _ _ valid,len,←form]
    exact ⟨(mul_le_mul_of_nonneg_right f.1 h.1).trans h.2.1,
      h.2.2.trans (mul_le_mul_of_nonneg_right f.2 h.1)⟩

end NoFourCircle.UniformNibble
