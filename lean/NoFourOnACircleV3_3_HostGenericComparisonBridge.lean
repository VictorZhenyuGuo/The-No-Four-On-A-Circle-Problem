import NoFourOnACircleV3_3_HostGenericPhysicalMoments
import NoFourOnACircleV3_3_HostModelComparison

/-! The all-order physical moment interface implies the comparison consumed
by the actual third-layer sampler whenever its explicit error is small enough.
No particular truncation order or exponential bandwidth is imposed here. -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale
open HostFrozenLine SquareReference TwoAxisRoots AxisVacancy PopulationTransfer FixedOrder
open BandwidthImplementation JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

private theorem within_real {x y e : ℚ} (h : |(x:ℝ)-(y:ℝ)|≤(e:ℝ)) : within x y e := by
  have z : |x-y|≤e := by exact_mod_cast h
  exact abs_le.mp z

theorem PhysicalMoments.comparison {c n host ε} {E : HostPopulation.Construction c n host}
    (h : PhysicalMoments E ε) (small : ε≤(HostThird.momentTolerance E:ℝ)) :
    HostThird.physicalComparison E := by
  let m:=(HostTransfer.modelData E).model
  let e:=HostThird.momentTolerance E
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    dsimp only
    rw [total_atoms]
    exact within_real ((h.point p hp).trans small)
  · intro d hd p _ F H j hj
    let D:=m.lineReference d p F
    let mass:=m.recordDensity d p F/(n:ℚ)^recordSize F
    let price:=e/(n:ℚ)^recordSize F
    have lim : ε/(n:ℝ)^recordSize F≤(price:ℝ) := by
      rw [show (price:ℝ)=(e:ℝ)/(n:ℝ)^recordSize F by dsimp only [price];push_cast;rfl]
      exact div_le_div_of_nonneg_right small (by positivity)
    let obs (j : ℕ) : ℚ := ∑o∈HostTransfer.atoms E,E.population.mass o*
      (if actualRecord d p (HostTransfer.first E o) (HostTransfer.second E o)=F then
        (FractionalClipping.total (m.line d p) (m.actual (HostTransfer.first E o) (HostTransfer.second E o))/(n:ℚ))^j else 0)
    have step : within (obs j) (mass*D^j) price := by
      interval_cases j
      · have z : within (HostMergedRootLines.lineZero E d p F) mass price :=
          within_real ((h.lineZero d hd p F H.1 H.2).trans lim)
        simpa only [obs,pow_zero,mul_one] using z
      · have a : within (lineFirstMoment E d p F) (mass*D) price :=
          within_real ((h.lineFirst d hd p F H.1 H.2).trans lim)
        simpa only [obs,pow_one] using a
      · exact within_real ((h.lineSecond d hd p F H.1 H.2).trans lim)
    dsimp only
    rw [total_atoms]
    change within (obs j) ((1/(n:ℚ))^(recordMarks F).length*m.recordDensity d p F*D^j)
      ((1/(n:ℚ))^(recordMarks F).length*e)
    rw [mark_scale]
    simpa only [mass,price,one_div,div_eq_mul_inv,one_mul,mul_comm,mul_left_comm] using step
  · intro d _ p u _ _
    dsimp only
    rw [total_atoms]
    let a:=ProbeGraph.axisOf p u
    have eq : (∑j∈HostTransfer.atoms E,E.population.mass j*ThirdLayer.vacancy m.heavy
      (HostTransfer.first E j) (HostTransfer.second E j) a)=vacancyMoment E a := rfl
    rw [eq]
    apply within_real
    simpa only [Rat.cast_sub,Rat.cast_one] using (h.axisVacancy a).trans small
  · intro d hd p u align ne j lo hi
    dsimp only
    rw [total_atoms]
    interval_cases j
    · simp only [pow_one]
      exact within_real ((h.axisFirst d hd p u align ne).trans small)
    · exact within_real ((h.axisSecond d hd p u align ne).trans small)

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
