import NoFourOnACircleV3_3_HostRecordNormalization
import NoFourOnACircleV3_3_HostZeroReadouts
import NoFourOnACircleV3_3_HostFrozenLineSecond
import NoFourOnACircleV3_3_HostPaperFirstMoments
import NoFourOnACircleV3_3_HostOldMass

/-! # All moments of the original finite third-layer model on a common physical law -/
namespace NoFourCircle.ThirdLayer.HostMergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation JointPattern.Grid
noncomputable section
attribute [local instance] Classical.propDecidable

theorem tolerance_bound {c n host} (E : HostPopulation.Construction c n host) : (realWidth c n)^(-20:ℝ)≤(HostThird.momentTolerance E:ℝ):=by
  have hh : 0<(E.H:ℝ):=by exact_mod_cast (by linarith only [E.width] : (0:ℚ)<E.H)
  have gp : 0<realWidth c n:=Real.exp_pos _
  rw [show (-20:ℝ)=-(20:ℕ) by norm_num,Real.rpow_neg gp.le,Real.rpow_natCast]
  simp only [HostThird.momentTolerance,one_div,Rat.cast_inv,Rat.cast_pow]
  exact inv_anti₀ (pow_pos hh _) (pow_le_pow_left₀ hh.le E.bandwidth.2 _)

private theorem within_real {x y e : ℚ} (h : |(x:ℝ)-(y:ℝ)|≤(e:ℝ)) : within x y e := by
  have z : |x-y|≤e:=by exact_mod_cast h
  exact abs_le.mp z

export MergedRootLines (total_atoms)

set_option maxHeartbeats 1600000 in
theorem model_comparison_at {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (w : MomentPaperWindow E) (load : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*truncationOrder n≤R n) (omissions : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (vac : vacancyComparison E) (rec : recordComparison E) :
    HostThird.physicalComparison E := by
  let m:=(HostTransfer.modelData E).model;let ε:=HostThird.momentTolerance E
  have leε:=tolerance_bound E
  have f:=paper_first_at E law w load rank omissions
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    dsimp only
    rw [total_atoms]
    exact within_real ((f.point p hp).trans leε)
  · intro d hd p _ F H j hj
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hd
    change direction (R n) i=d at hi
    subst d
    let d:=direction (R n) i
    let D:=m.lineReference d p F
    let mass:=m.recordDensity d p F/(n:ℚ)^recordSize F
    let price:=ε/(n:ℚ)^recordSize F
    have Z:=line_zero_at E rec i p F H.1 H.2
    have A:=f.line d hd p F H.1 H.2
    have C:=frozen_second_at E law w load rank omissions d hd p F H.1 H.2
    have lim : (realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F≤(price:ℝ):=by
      rw [show (price:ℝ)=(ε:ℝ)/(n:ℝ)^recordSize F by dsimp only [price];push_cast;rfl]
      exact div_le_div_of_nonneg_right leε (by positivity)
    let obs (j : ℕ) : ℚ := ∑o∈HostTransfer.atoms E,E.population.mass o*(if actualRecord d p (HostTransfer.first E o) (HostTransfer.second E o)=F then
      (FractionalClipping.total (m.line d p) (m.actual (HostTransfer.first E o) (HostTransfer.second E o))/(n:ℚ))^j else 0)
    have step : within (obs j) (mass*D^j) price:=by
      interval_cases j
      · have z : within (lineZero E d p F) mass price:=within_real (by simpa only [Rat.cast_abs,Rat.cast_sub] using Z.trans lim)
        simpa only [obs,pow_zero,mul_one] using z
      · have a : within (lineFirstMoment E d p F) (mass*D) price:=within_real (A.trans lim)
        simpa only [obs,pow_one] using a
      · exact within_real (C.trans lim)
    dsimp only
    rw [total_atoms]
    change within (obs j) ((1/(n:ℚ))^(recordMarks F).length*m.recordDensity d p F*D^j)
      ((1/(n:ℚ))^(recordMarks F).length*ε)
    rw [mark_scale]
    simpa only [mass,price,one_div,div_eq_mul_inv,one_mul,mul_comm,mul_left_comm] using step
  · intro d _ p u _ _
    dsimp only
    rw [total_atoms]
    let a:=ProbeGraph.axisOf p u
    have z:=all_axis_vacancy E vac a
    have eq : (∑j∈HostTransfer.atoms E,E.population.mass j*ThirdLayer.vacancy m.heavy (HostTransfer.first E j) (HostTransfer.second E j) a)=vacancyMoment E a:=rfl
    rw [eq]
    apply within_real
    simpa only [Rat.cast_sub,Rat.cast_one] using z.trans leε
  · intro d hd p u align ne j lo hi
    let a:=ProbeGraph.axisOf p u
    dsimp only
    rw [total_atoms]
    interval_cases j
    · simp only [pow_one];exact within_real ((f.axis d hd p u align ne).trans leε)
    · exact within_real ((full_axis_second E law w load rank omissions d hd p u align ne).trans leε)


/-- The complete moment comparison and old mass hold on the same actual source
for every nonempty host contained in the square. -/
theorem paper_host_model_moments : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    ∀host : Finset GridPoint,(∀p∈host,p∈squarePoints n) →
    0<(HostAxisMass.allowed n host).length → ∃E : HostPopulation.Construction c n host,
      HostThird.NearUnit E ∧ MomentPaperWindow E ∧ HostPopulation.PatternLaw E ∧ 0<E.μ ∧
      68+4*truncationOrder n≤R n ∧ HostThird.LoadWindow (HostTransfer.modelData E) ∧
      HostThird.physicalComparison E ∧
      2*(HostTransfer.modelData E).density*(n:ℚ)-30*(n:ℚ)/E.H≤
        E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)) := by
  obtain ⟨c,cp,common⟩:=paper_host_moment_source
  refine ⟨c,cp,?_⟩
  filter_upwards [common,eventual_old_mass cp] with n source old
  intro host inside positive
  obtain ⟨E,near,w,law,mu,rank,load,vac,rec,omissions⟩:=source host positive
  exact ⟨E,near,w,law,mu,rank,load,model_comparison_at E law w load rank omissions vac rec,
    old host E law near w inside (by omega)⟩

end
end NoFourCircle.ThirdLayer.HostMergedRootLines
