import NoFourOnACircleV3_2_AllReflectionAxes
import NoFourOnACircleV3_2_FirstReadoutLaw
import NoFourOnACircleV3_2_SinglePartnerLaw
import NoFourOnACircleV3_2_SingleEntryLaw

/-! # All three physical first moments at the manuscript bandwidth -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open Filter FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section

theorem SingleEntryLaw.mono {c n} {E : Construction c n} {p b v C D}
    (h : SingleEntryLaw E p b v C) (le : C≤D) : SingleEntryLaw E p b v D:=by
  intro T sub ord
  have G0 : 0≤(realWidth c n)^(-21:ℝ):=Real.rpow_nonneg (Real.exp_pos _).le _
  exact (h T sub ord).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le G0) (pow_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) _))

structure FirstMoments {c n} (E : Construction c n) : Prop where
  point : ∀p∈grid n,|(pointMoment E p:ℝ)-((model E).reference p .free:ℝ)|≤(realWidth c n)^(-20:ℝ)
  line : ∀b∈(model E).dirs,∀x (F : LineRecords.Record Site),
    supportedRecord ((grid n).filter (fun y=>aligned b x y=true)) F → distinctRecord F →
    |(lineFirstMoment E b x F:ℝ)-(((model E).recordDensity b x F/(n:ℚ)^recordSize F*(model E).lineReference b x F:ℚ):ℝ)|≤
      (realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F
  axis : ∀b∈(model E).dirs,∀p u : Site,aligned b p u=true→u≠p→
    let a:=ProbeGraph.axisOf p u
    |(axisFirstMoment E a:ℝ)-((((1-(model E).occupancy a)*(model E).axisReference b a):ℚ):ℝ)|≤(realWidth c n)^(-20:ℝ)

theorem paper_first_at {c n} (E : Construction c n) (law : PatternLaw E) (w : MomentPaperWindow E)
    (rank : 68+4*truncationOrder n≤R n) (omissions : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ)) :
    FirstMoments E:=by
  constructor
  · intro p hp
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp (horizontal_root_mem E)
    exact point_first_law E w p hp i ((free_entry_law E law w rank p hp i).mono (by norm_num))
  · intro b hb x F sup valid
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hb
    change direction (R n) i=b at hi
    subst b
    apply frozen_first_law E w i x F sup omissions
    intro p on away
    have m:=Finset.mem_filter.mp on
    exact (record_entry_law E law w rank x p m.1 i m.2 F valid sup away).mono (by norm_num)
  · intro b hb p u al ne a
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hb
    change direction (R n) i=b at hi
    subst b
    dsimp only [a];rw [lattice_axis_eq i p u ne al]
    apply axis_first_law E w i _
    intro e he
    have m:=(mem_pairs ..).mp he
    unfold reflectedSupport at he
    rw [heavy_eq (model E) rfl] at he
    exact old_entry_law E law w rank e.1 e.2 m.1 m.2.1 m.2.2.1.symm i (reflecting_alignment i _ e he).2

theorem paper_first_moments : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃E : Construction c n,
    NearUnit E ∧ MomentPaperWindow E ∧ PatternLaw E ∧ 68+4*truncationOrder n≤R n ∧
    vacancyComparison E ∧ recordComparison E ∧ FirstMoments E ∧
    ∀b∈(model E).dirs,∀p u : Site,aligned b p u=true→u≠p→
      let a:=ProbeGraph.axisOf p u
      |(axisMoment E a:ℝ)-(formalMoment E b a:ℝ)|≤(realWidth c n)^(-20:ℝ):=by
  obtain ⟨c,cp,window⟩:=paper_moment_window_near_unit
  refine ⟨c,cp,?_⟩
  filter_upwards [window,eventual_omissions cp] with n witness cheap
  obtain ⟨E,unit,w,law,rank,vac,rec,_⟩:=witness
  exact ⟨E,unit,w,law,rank,vac,rec,paper_first_at E law w rank (cheap E w.width),full_axis_second E law w rank (cheap E w.width)⟩

end
end NoFourCircle.ThirdLayer.MergedRootLines
