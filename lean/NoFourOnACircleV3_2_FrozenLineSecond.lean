import NoFourOnACircleV3_2_FrozenRootSum
import NoFourOnACircleV3_2_FrozenRootCutoff
import NoFourOnACircleV3_2_FixedFrozenLaw

/-! # The complete frozen-line second moment on its original record scale -/
namespace NoFourCircle.ThirdLayer.MergedRootLines
open Filter FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale FrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable

theorem frozen_second_at {c n} (E : Construction c n) (law : PatternLaw E) (w : MomentPaperWindow E)
    (rank : 68+4*truncationOrder n≤R n) (omissions : 10*(E.H:ℝ)^2600/(n:ℝ)≤(realWidth c n)^(-21:ℝ))
    (b : Direction) (hb : b∈(model E).dirs) (x : Site) (F : LineRecords.Record Site)
    (support : supportedRecord ((grid n).filter (fun z=>aligned b x z=true)) F) (valid : distinctRecord F) :
    |(frozenMoment E b x F:ℝ)-(frozenPrediction E b x F:ℝ)|≤(realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F:=by
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hb
  change direction (R n) i=b at hi
  subst b
  apply frozen_second_from_regular E w omissions _ hb x F
  intro L p hp q hq reg
  apply frozen_regular_from_orders E w _ hb x p q F hp hq support
  intro J k T sub ord
  have pq:=(intercept_iff ..).mp (((intercept_iff ..).mpr (Finset.mem_filter.mp hp).2).symm.trans ((intercept_iff ..).mpr (Finset.mem_filter.mp hq).2))
  have fixed:=fixed_frozen_law E law w rank i x p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1
    (Finset.mem_filter.mp hp).2 pq F support valid reg T sub ord
  simpa only [frozenRootPart,mul_assoc] using fixed

/-- Both second moments with their actual deterministic main terms, one population, and both intensities. -/
theorem paper_both_second_moments : ∃c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,∃E : Construction c n,
    NearUnit E ∧ MomentPaperWindow E ∧ PatternLaw E ∧ 68+4*truncationOrder n≤R n ∧
    vacancyComparison E ∧ recordComparison E ∧
    (∀i z,let a:=commonAxis (n:=n) i z
      |(axisMoment E a:ℝ)-(formalMoment E (direction (R n) i) a:ℝ)|≤(realWidth c n)^(-20:ℝ)) ∧
    (∀b∈(model E).dirs,∀x F,supportedRecord ((grid n).filter (fun z=>aligned b x z=true)) F→distinctRecord F→
      |(frozenMoment E b x F:ℝ)-(frozenPrediction E b x F:ℝ)|≤(realWidth c n)^(-20:ℝ)/(n:ℝ)^recordSize F):=by
  obtain ⟨c,cp,h⟩:=paper_moment_window_near_unit
  refine ⟨c,cp,?_⟩
  filter_upwards [h,eventual_omissions cp] with n data small
  obtain ⟨E,near,w,law,rank,vac,rec,_⟩:=data
  exact ⟨E,near,w,law,rank,vac,rec,axis_second_at E law w rank (small E w.width),
    frozen_second_at E law w rank (small E w.width)⟩

end
end NoFourCircle.ThirdLayer.MergedRootLines
