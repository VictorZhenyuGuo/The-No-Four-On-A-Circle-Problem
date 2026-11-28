import NoFourOnACircleV3_2_RecordNormalization
import NoFourOnACircleV3_2_ZeroReadouts
import NoFourOnACircleV3_2_FrozenLineSecond
import NoFourOnACircleV3_2_PaperFirstMoments
import NoFourOnACircleV3_2_OldExpectedSize

/-! # All moments of the original finite third-layer model on a common physical law -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def feasibleLine (n : ℕ) (b x : Site) (F : LineRecords.Record Site) : Prop :=
  supportedRecord ((grid n).filter (fun z=>aligned b x z=true)) F ∧ distinctRecord F

def tolerance {c n} (E : Construction c n) : ℚ := 1/E.H^20

theorem tolerance_bound {c n} (E : Construction c n) : (realWidth c n)^(-20:ℝ)≤(tolerance E:ℝ):=by
  have hh : 0<(E.H:ℝ):=by exact_mod_cast (by linarith only [E.width] : (0:ℚ)<E.H)
  have gp : 0<realWidth c n:=Real.exp_pos _
  rw [show (-20:ℝ)=-(20:ℕ) by norm_num,Real.rpow_neg gp.le,Real.rpow_natCast]
  simp only [tolerance,one_div,Rat.cast_inv,Rat.cast_pow]
  exact inv_anti₀ (pow_pos hh _) (pow_le_pow_left₀ hh.le E.bandwidth.2 _)

private theorem within_real {x y e : ℚ} (h : |(x:ℝ)-(y:ℝ)|≤(e:ℝ)) : within x y e := by
  have z : |x-y|≤e:=by exact_mod_cast h
  exact abs_le.mp z

theorem total_atoms {ι : Type} (A : Finset ι) (f : ι→ℚ) :
    FractionalClipping.total A.toList f=∑x∈A,f x:=by
  rw [FractionalClipping.total,←List.sum_toFinset f A.nodup_toList,Finset.toList_toFinset]

set_option maxHeartbeats 1600000 in
theorem model_comparison_at {c n} (E : Construction c n) (law : PatternLaw E) (w : MomentPaperWindow E)
    (rank : 68+4*truncationOrder n≤R n) (omissions : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (vac : vacancyComparison E) (rec : recordComparison E) :
    let X:=asExperiment E
    (model E).MomentComparison X.atoms.toList X.law.mass X.first X.second (tolerance E) (feasibleLine n):=by
  intro X
  let m:=model E;let ε:=tolerance E
  have leε:=tolerance_bound E
  have f:=paper_first_at E law w rank omissions
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    dsimp only
    rw [total_atoms]
    exact within_real ((f.point p (Finset.mem_toList.mp hp)).trans leε)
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
    have C:=frozen_second_at E law w rank omissions d hd p F H.1 H.2
    have lim : (realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F≤(price:ℝ):=by
      rw [show (price:ℝ)=(ε:ℝ)/(n:ℝ)^recordSize F by dsimp only [price];push_cast;rfl]
      exact div_le_div_of_nonneg_right leε (by positivity)
    let obs (j : ℕ) : ℚ := ∑o∈X.atoms,X.law.mass o*(if actualRecord d p (X.first o) (X.second o)=F then
      (FractionalClipping.total (m.line d p) (m.actual (X.first o) (X.second o))/(n:ℚ))^j else 0)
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
    have eq : (∑j∈X.atoms,X.law.mass j*ThirdLayer.vacancy m.heavy (X.first j) (X.second j) a)=vacancyMoment E a:=
      atom_sum E _
    rw [eq]
    apply within_real
    simpa only [Rat.cast_sub,Rat.cast_one] using z.trans leε
  · intro d hd p u align ne j lo hi
    let a:=ProbeGraph.axisOf p u
    dsimp only
    rw [total_atoms]
    interval_cases j
    · simp only [pow_one];exact within_real ((f.axis d hd p u align ne).trans leε)
    · exact within_real ((full_axis_second E law w rank omissions d hd p u align ne).trans leε)

/-- Section 5 at the prescribed growing order and bandwidth. All listed moments and both
intensities hold in one experiment. -/
theorem paper_model_moments : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃E : Construction c n,
    NearUnit E ∧ PatternLaw E ∧ MomentPaperWindow E ∧ 68+4*truncationOrder n≤R n ∧
    (let X:=asExperiment E
     (model E).MomentComparison X.atoms.toList X.law.mass X.first X.second (tolerance E) (feasibleLine n)) ∧
    (n:ℝ)*(2-28*(n:ℝ)^(-(1/100000):ℝ))-(n:ℝ)*(realWidth c n)^(-20:ℝ) ≤
      (E.population.average (fun S=>((S.1.toFinset∪S.2.toFinset).card:ℚ)):ℝ):=by
  obtain ⟨c,cp,h⟩:=paper_moment_window_near_unit
  refine ⟨c,cp,?_⟩
  filter_upwards [h,eventual_omissions cp,real_zero_rate cp] with n data small zero
  obtain ⟨E,near,w,law,rank,vac,rec,_⟩:=data
  obtain ⟨δ,non,env,_,err⟩:=zero E w.width
  exact ⟨E,near,law,w,rank,model_comparison_at E law w rank (small E w.width) vac rec,
    old_size_bound E law near (by omega) δ env err non⟩

end
end NoFourCircle.ThirdLayer.MergedRootLines
