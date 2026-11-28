import NoFourOnACircleV3_3_HostAllReflectionAxes
import NoFourOnACircleV3_3_HostGenericZeroBudget
import NoFourOnACircleV3_3_HostGenericFirstReadoutLaw
import NoFourOnACircleV3_3_HostGenericSinglePartnerLaw
import NoFourOnACircleV3_3_HostGenericSingleEntryLaw

/-! # All three physical first moments at the manuscript bandwidth -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

theorem SingleEntryLaw.mono {c n host} {E : HostPopulation.Construction c n host} {k p b v C D}
    (h : SingleEntryLaw E k p b v C) (le : C≤D) : SingleEntryLaw E k p b v D:=by
  intro T sub ord
  have G0 := source_nonnegative n E.H k
  exact (h T sub ord).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right le G0) (pow_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) _))

structure FirstMoments {c n host} (E : HostPopulation.Construction c n host) (k : ℕ) : Prop where
  point : ∀p∈(HostTransfer.modelData E).sites,|(pointMoment E p:ℝ)-((HostTransfer.modelData E).model.reference p .free:ℝ)|≤firstError n E.H k
  line : ∀b∈(HostTransfer.modelData E).model.dirs,∀x (F : LineRecords.Record Site),
    supportedRecord ((HostTransfer.modelData E).sites.toFinset.filter (fun y=>aligned b x y=true)) F → distinctRecord F →
    |(lineFirstMoment E b x F:ℝ)-(((HostTransfer.modelData E).model.recordDensity b x F/(n:ℚ)^recordSize F*(HostTransfer.modelData E).model.lineReference b x F:ℚ):ℝ)|≤
      (firstError n E.H k+2*(E.H:ℝ)^2600/(n:ℝ))/(n:ℝ)^recordSize F
  axis : ∀b∈(HostTransfer.modelData E).model.dirs,∀p u : Site,aligned b p u=true→u≠p→
    let a:=ProbeGraph.axisOf p u
    |(axisFirstMoment E a:ℝ)-((((1-(HostTransfer.modelData E).model.occupancy a)*(HostTransfer.modelData E).model.axisReference b a):ℚ):ℝ)|≤firstError n E.H k

theorem paper_first_at {c n host} (E : HostPopulation.Construction c n host) (law : HostPopulation.PatternLaw E) (k : ℕ) (w : Window E) (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*k≤R n) :
    FirstMoments E k:=by
  constructor
  · intro p hp
    have horizontal : horizontalRoot∈(HostTransfer.modelData E).model.dirs := by
      apply Finset.mem_toList.mpr
      apply Finset.mem_filter.mpr
      exact ⟨(FirstDirections.mem_box _ _).mpr E.window.positiveR,by decide⟩
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp horizontal
    exact point_first_law E k w lw p hp i ((free_entry_law E law k w lw rank p (HostThird.site_grid (HostTransfer.modelData E) hp) ((HostThird.mem_sites (HostTransfer.modelData E) _).mp hp).2 i).mono (by norm_num))
  · intro b hb x F sup valid
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hb
    change direction (R n) i=b at hi
    subst b
    apply frozen_first_law E k w lw i x F sup
    intro p on away
    have m:=Finset.mem_filter.mp on
    have full : supportedRecord ((grid n).filter (fun y=>aligned (direction (R n) i) x y=true)) F :=
      ⟨fun z hz=>Finset.mem_filter.mpr ⟨HostThird.site_grid (HostTransfer.modelData E) (List.mem_toFinset.mp (Finset.mem_filter.mp (sup.1 z hz)).1),(Finset.mem_filter.mp (sup.1 z hz)).2⟩,
       fun z hz=>Finset.mem_filter.mpr ⟨HostThird.site_grid (HostTransfer.modelData E) (List.mem_toFinset.mp (Finset.mem_filter.mp (sup.2 z hz)).1),(Finset.mem_filter.mp (sup.2 z hz)).2⟩⟩
    have allowed : ∀z∈frozenMarks F,point z∈host := by
      intro z hz
      rcases Finset.mem_union.mp hz with a|a
      · exact ((HostThird.mem_sites (HostTransfer.modelData E) _).mp (List.mem_toFinset.mp (Finset.mem_filter.mp (sup.1 z (Option.mem_toFinset.mp a))).1)).2
      · exact ((HostThird.mem_sites (HostTransfer.modelData E) _).mp (List.mem_toFinset.mp (Finset.mem_filter.mp (sup.2 z (Option.mem_toFinset.mp a))).1)).2
    exact (record_entry_law E law k w lw rank x p (HostThird.site_grid (HostTransfer.modelData E) (List.mem_toFinset.mp m.1)) ((HostThird.mem_sites (HostTransfer.modelData E) _).mp (List.mem_toFinset.mp m.1)).2 i m.2 F valid full allowed away).mono (by norm_num)
  · intro b hb p u al ne a
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hb
    change direction (R n) i=b at hi
    subst b
    dsimp only [a];rw [lattice_axis_eq i p u ne al]
    apply axis_first_law E k w lw i _
    intro e he
    have m:=(mem_pairs ..).mp he
    unfold HostMergedRootLines.reflectedSupport at he
    rw [heavy_eq (HostTransfer.modelData E).model rfl] at he
    exact old_entry_law E law k w lw rank e.1 e.2 (HostThird.site_grid (HostTransfer.modelData E) (List.mem_toFinset.mp m.1)) ((HostThird.mem_sites (HostTransfer.modelData E) _).mp (List.mem_toFinset.mp m.1)).2 (HostThird.site_grid (HostTransfer.modelData E) (List.mem_toFinset.mp m.2.1)) ((HostThird.mem_sites (HostTransfer.modelData E) _).mp (List.mem_toFinset.mp m.2.1)).2 m.2.2.1.symm i (reflecting_alignment i _ e ((HostThird.reflected_subset _ _) he)).2

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
