import NoFourOnACircleV3_3_HostFrozenRootSum
import NoFourOnACircleV3_3_HostGenericWindow

/-! # Arbitrary-order frozen moments with all omitted pairs restored -/
namespace NoFourCircle.ThirdLayer.HostGenericTransfer
open HostMergedRootLines FirstDirections FirstSource TwoColourPopulation PaperScale SquareReference TwoAxisRoots AxisVacancy
open PopulationTransfer FixedOrder BandwidthImplementation
noncomputable section
attribute [local instance] Classical.propDecidable

def frozenError (n : ℕ) (H : ℚ) (k : ℕ) : ℝ :=
  3*sourceError n H k+2*(H:ℝ)*(referenceCap H:ℝ)^2*((256:ℝ)^k/k.factorial)+5*(H:ℝ)^2600/n

theorem frozen_second_from_regular {c n host} (E : HostPopulation.Construction c n host)
    (k : ℕ) (w : Window E) (lw : HostThird.LoadWindow (HostTransfer.modelData E))
    (b : Direction) (hb : b∈(HostTransfer.modelData E).model.dirs) (x : Site) (F : LineRecords.Record Site)
    (onPairs : let L:=frozenSites E b x
      ∀p∈L,∀q∈L,¬TwoLineRoots.bad (frozenMarks F) p q→
      ((|rootTerm E b x F p q-formalRootTerm E b x F p q|:ℚ):ℝ)≤
        (3*sourceError n E.H k+2*(E.H:ℝ)*(referenceCap E.H:ℝ)^2*((256:ℝ)^k/k.factorial))/(n:ℝ)^recordSize F) :
    |(frozenMoment E b x F:ℝ)-(frozenPrediction E b x F:ℝ)|≤frozenError n E.H k/(n:ℝ)^recordSize F := by
  have between:=HostMergedRootLines.regular_line_bound E E.positive b x F
    (rootTerm E b x F) (formalRootTerm E b x F) _
    (by unfold sourceError;positivity [E.width]) (frozenSites_size E b hb x) onPairs
  have trial a : |1-(HostTransfer.modelData E).model.occupancy a|≤1 := by
    have h:=w.trial a
    change 0≤(HostTransfer.modelData E).model.occupancy a ∧ (HostTransfer.modelData E).model.occupancy a≤1 at h
    rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have ob:=(Rat.cast_le (K:=ℝ)).mpr
    (frozen_omitted_bound E lw w.first w.second trial (by exact_mod_cast w.width) b hb x F)
  rw [←HostMergedRootLines.frozen_physical_regular,←HostMergedRootLines.frozen_reference_regular] at ob
  push_cast at ob between
  let A:=(frozenMoment E b x F:ℝ)
  let B:=(frozenPrediction E b x F:ℝ)
  let C:=(regularLine E b x F (rootTerm E b x F):ℝ)
  let D:=(regularLine E b x F (formalRootTerm E b x F):ℝ)
  have tri:=abs_sub_le A C B
  have tri':=abs_sub_le C D B
  change |A-C|+|B-D|≤_ at ob
  change |C-D|≤_ at between
  rw [abs_sub_comm B D] at ob
  change |A-B|≤_
  have bound : |A-B|≤
      (3*sourceError n E.H k+2*(E.H:ℝ)*(referenceCap E.H:ℝ)^2*((256:ℝ)^k/k.factorial))/(n:ℝ)^recordSize F+
      (5*(E.H:ℝ)^2600/n)/(n:ℝ)^recordSize F := by
    linarith only [tri,tri',between,ob]
  exact bound.trans_eq (by unfold frozenError;ring)

end
end NoFourCircle.ThirdLayer.HostGenericTransfer
