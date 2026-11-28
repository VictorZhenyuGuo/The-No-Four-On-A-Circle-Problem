import NoFourOnACircleV3_3_HostGenericPhysicalMoments

/-! # Enlarging the error to the prescribed real bandwidth -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
noncomputable section

theorem momentError_mono_bandwidth (n k : ℕ) {H G : ℝ} (hp : 0≤H) (le : H≤G) :
    momentError n H k≤momentError n G k := by
  unfold momentError
  gcongr

theorem PhysicalMoments.mono {c n host} {E : HostPopulation.Construction c n host}
    {ε δ : ℝ} (h : PhysicalMoments E ε) (le : ε≤δ) : PhysicalMoments E δ := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp;exact (h.point p hp).trans le
  · intro b hb x F sup valid
    exact (h.lineZero b hb x F sup valid).trans (div_le_div_of_nonneg_right le (by positivity))
  · intro b hb x F sup valid
    exact (h.lineFirst b hb x F sup valid).trans (div_le_div_of_nonneg_right le (by positivity))
  · intro b hb x F sup valid
    exact (h.lineSecond b hb x F sup valid).trans (div_le_div_of_nonneg_right le (by positivity))
  · intro a;exact (h.axisVacancy a).trans le
  · intro b hb p u along ne;exact (h.axisFirst b hb p u along ne).trans le
  · intro b hb p u along ne;exact (h.axisSecond b hb p u along ne).trans le

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
