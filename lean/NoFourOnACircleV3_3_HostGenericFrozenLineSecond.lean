import NoFourOnACircleV3_3_HostGenericFrozenRootSum
import NoFourOnACircleV3_3_HostGenericFrozenRootCutoff
import NoFourOnACircleV3_3_HostGenericFixedFrozenLaw
import NoFourOnACircleV3_3_HostGenericReferenceError

/-! # Full conditional second moment along an actual host line -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines Filter FirstDirections FirstSource RootTestGeometry TwoColourPopulation PaperScale HostFrozenLine SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation MomentVacancy
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem frozen_second_raw {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (k : ℕ) (w : Window E)
    (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (rank : 68+4*k≤R n)
    (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs) (x : Site) (F : LineRecords.Record Site)
    (support : supportedRecord (((HostTransfer.modelData E).sites.toFinset).filter (fun z=>aligned b x z=true)) F)
    (valid : distinctRecord F) :
    |(frozenMoment E b x F:ℝ)-(frozenPrediction E b x F:ℝ)|≤frozenError n E.H k/(n:ℝ)^recordSize F:=by
  have hostSupport : supportedRecord (frozenSites E b x) F := by
    have eq : frozenSites E b x=((HostTransfer.modelData E).sites.toFinset).filter (fun z=>aligned b x z=true) := by
      ext z
      simp only [mem_frozenSites,Finset.mem_filter,List.mem_toFinset]
    rw [eq]
    exact support
  have board (z : Site) (hz : z∈frozenSites E b x) : z∈(grid n).filter (fun y=>aligned b x y=true) := by
    obtain ⟨g,a⟩:=(mem_frozenSites E b x z).mp hz
    exact Finset.mem_filter.mpr ⟨HostThird.site_grid _ g,a⟩
  have supported : supportedRecord ((grid n).filter (fun z=>aligned b x z=true)) F :=
    ⟨fun z hz=>board z (hostSupport.1 z hz),fun z hz=>board z (hostSupport.2 z hz)⟩
  have allowed (z : Site) (hz : z∈frozenMarks F) : point z∈host := by
    have inHost : z∈frozenSites E b x := by
      rcases Finset.mem_union.mp hz with h|h
      · exact hostSupport.1 z (Option.mem_toFinset.mp h)
      · exact hostSupport.2 z (Option.mem_toFinset.mp h)
    exact ((HostThird.mem_sites _ _).mp ((mem_frozenSites E b x z).mp inHost).1).2
  obtain ⟨i,hi⟩:=List.mem_iff_get.mp hb
  change direction (R n) i=b at hi
  subst b
  apply frozen_second_from_regular E k w lw _ hb x F
  intro L p hp q hq reg
  refine (frozen_regular_from_orders E k w lw _ hb x p q F hp hq supported ?_).trans_eq ?_
  · intro J T sub ord
    have pm:=(mem_frozenSites E _ x p).mp hp
    have qm:=(mem_frozenSites E _ x q).mp hq
    have pq:=(intercept_iff ..).mp (((intercept_iff ..).mpr pm.2).symm.trans ((intercept_iff ..).mpr qm.2))
    have fixed:=fixed_frozen_law E lw law k w rank i x p q
      (HostThird.site_grid _ pm.1) (HostThird.site_grid _ qm.1)
      ((HostThird.mem_sites _ _).mp pm.1).2 ((HostThird.mem_sites _ _).mp qm.1).2
      pm.2 pq F supported allowed valid reg T sub ord
    simpa only [HostMergedRootLines.frozenRootPart,mul_assoc] using fixed

  · ring


theorem frozen_second_at {c n host} (E : HostPopulation.Construction c n host)
    (law : HostPopulation.PatternLaw E) (k : ℕ) (w : Window E)
    (lw : HostThird.LoadWindow (HostTransfer.modelData E)) (rank : 68+4*k≤R n)
    (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs) (x : Site) (F : LineRecords.Record Site)
    (support : supportedRecord (((HostTransfer.modelData E).sites.toFinset).filter (fun z=>aligned b x z=true)) F)
    (valid : distinctRecord F) :
    |(frozenMoment E b x F:ℝ)-(frozenPrediction E b x F:ℝ)|≤
      (3*sourceError n E.H k+20000*(E.H:ℝ)^(2000:ℝ)*256^k/(k.factorial:ℝ)+5*(E.H:ℝ)^2600/n)/(n:ℝ)^recordSize F := by
  have raw:=frozen_second_raw E law k w lw rank b hb x F support valid
  have tail:=frozen_ref_error E w.width k
  push_cast at tail
  apply raw.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold frozenError
  linarith only [tail]

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
